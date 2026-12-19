# Community Showcase Draft (Lean Zulip `#lean4` / `#rss` & Technical Posts)

**Title:** The Mean Lean Ray Tracing Machine: 83 Mrays/sec & 435 FPS Real-Time Path Tracing in 100% Pure Lean 4 (Zero FFI, 1,000x faster than prior Lean ray tracers)

**Repository:** https://github.com/tommac/TheMeanLeanRayTracingMachine

---

Hi everyone! Sharing **The Mean Lean Ray Tracing Machine** — a 100% pure Lean 4 (`v4.37.1`) physically-based ray tracer and Monte Carlo MIS path tracer with **zero C/C++ FFI files** and **zero external dependencies** (even the PNG encoder, 24-bit TrueColor live terminal display, and SAH BVH compiler are pure `.lean`).

### Why build this?
Existing pure-Lean implementations of *Ray Tracing in One Weekend* (`500×333 @ 80 SPP, maxDepth=30`, ~485 spheres) take roughly **8m 10s (~490 s)** on 10 Apple Silicon threads vs. **~6.0 s** in hand-translated C—leading to the common wisdom that real-time or production-speed ray tracing in Lean 4 requires C/C++ or GPU FFI.

After auditing Lean 4's emitted C (`.lake/build/ir/*.c`), three compiler/runtime fixes closed that entire gap and pushed **pure Lean 4** past the C baseline:

1. **Defeating ANF Boolean CSE on `Float` literals (`FloatLit.lean`)**: Decimal literals (`1.0e-4`, `1.0e30`, `0.0`) desugar to `Float.ofScientific m (sign : Bool) e`. Inside branching functions, ANF CSE can unify `sign` with a local runtime branch `uint8_t`, preventing closed-term hoisting and calling GMP `mpz` exponentiation millions of times per frame. A 12-line `@[term_elab scientific]` elaborator converts decimal literals at compile time into `Float.ofBits <uint64>`, dropping runtime `l_Float_ofScientific` calls from `986` to `0` (~200× speedup).
2. **Eliminating multi-core atomic `m_rc` ping-ponging (`Renderer.lean`)**: Sharing a `SceneData` graph across `Task.spawn` marks reachable arrays `m_rc < 0` (atomic `LDADDAL` refcounting), capping 14-core scaling at `1.32×`. Combining `@&` borrowed annotations with a per-worker thread-local `SceneData` clone (`m_rc = 1`, zero cross-core shared cache lines) jumped parallel scaling to **`9.78×`**.
3. **Pointer-free flat-scalar records & 6-register BVH shift stack (`BVH.lean`, `FastArray.lean`)**: Flattening hot records (`HitInfo`, `TraceSample`, `Camera`) so they hold zero nested `lean_object*` pointers, packing a 24-deep BVH stack into six unboxed `UInt64` registers (`RegStack24`, `lean_alloc_ctor = 0`), and proving 12-float AABB loads safe behind one `USize` bound check (`usize_offset_in_bounds`) brought throughput to **66–83+ Mrays/sec**.

### Highlights
- **RTIOW `500×333 @ 80 SPP, depth 30` Head-to-Head**: **0.479 seconds** (including `0.89 ms` SAH BVH build) — **~1,022× faster** than existing Lean 4 ray tracers and **12.5× faster** than the hand-written C baseline.
- **430+ FPS Live Terminal Mode (`--live`)**: Streams real-time orbiting 24-bit TrueColor ray tracing with 2× AA and BVH shadows over 7,034 primitives directly in the terminal.
- **Advanced Optics**: Smooth-normal triangle meshes (torus knots, icosahedra), Trowbridge-Reitz GGX conductors, Veach MIS + Next-Event Estimation, Beer–Lambert volumetric glass, Cauchy spectral chromatic dispersion, Airy thin-film iridescence, and G-buffer À-Trous denoising.
- **Zero-`sorry` Lean 4 Kernel Proofs (`Proofs.lean`)**: Specular reflection unit-norm preservation, cross-product ONB orthogonality, inductive BVH traversal completeness (no false misses), Schlick Fresnel & Veach MIS energy conservation, `RegStack24` LIFO register-boundary correctness, and RFC 1950/1951 PNG/zlib invariants.

Full write-up and code: https://github.com/tommac/TheMeanLeanRayTracingMachine (see `docs/TECHNICAL_PAPER.md` and `paper/TheMeanLeanRayTracingMachine.pdf`).
