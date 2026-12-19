# Eliminating the Functional Ray-Tracing Gap: Hardware-Speed Monte Carlo Path Tracing and Formal Kernel Verification in Pure Lean 4

**Author:** Tom Maciejewski  
**Repository:** https://github.com/tommac/TheMeanLeanRayTracingMachine  
**Toolchain:** Lean `v4.37.1` (`arm64-apple-darwin` / `x86_64-unknown-linux-gnu`), zero FFI, zero external dependencies

---

## Abstract

Purely functional ray tracers written in interactive theorem provers have historically suffered two to three orders of magnitude slowdowns relative to native C/C++, leading practitioners to rely on Foreign Function Interfaces (FFI) for spatial acceleration and rendering loops. For example, on Peter Shirley's classic *Ray Tracing in One Weekend* (RTIOW) 485-sphere benchmark (`500 × 333` resolution, `80` samples per pixel, maximum bounce depth `30`), existing pure Lean 4 implementations require roughly `490` seconds (`8m 10s`) across 10 Apple Silicon threads, compared to `~6.0` seconds for a hand-translated C baseline.

We present **The Mean Lean Ray Tracing Machine**, a 100% pure Lean 4 physically-based Monte Carlo Multiple Importance Sampling (MIS) path tracer—including its own Surface Area Heuristic (SAH) Bounding Volume Hierarchy (BVH) compiler, RFC 2083 PNG encoder, and live 24-bit TrueColor terminal renderer—with zero C/C++ FFI files. By diagnosing and eliminating four Lean-to-C code generation and runtime reference-counting bottlenecks, our pure Lean 4 engine renders the exact `500 × 333 @ 80 SPP, depth 30` RTIOW benchmark in **0.479 seconds** (including a **0.89 ms** SAH BVH build) at **66.65 Mrays/sec** (peaking at **83.04 Mrays/sec** on 720p primary+shadow rays and **>430 FPS** in live terminal mode)—achieving a **1,022× speedup** over existing Lean 4 ray tracers and a **12.5× speedup** over the hand-translated C baseline. Alongside native performance, the engine embeds zero-`sorry` Lean 4 kernel proofs of specular reflection norm preservation, orthonormal basis orthogonality, inductive BVH traversal completeness, Schlick Fresnel and Veach MIS energy conservation, 6-register shift-stack LIFO invariants, and `USize` SIMD block-bounds safety.

---

## 1. Diagnosing the Four Lean 4 Codegen & Runtime Bottlenecks

Lean 4 compiles `.lean` source modules through an intermediate representation (ANF/IR) to C99, which `leanc` (Clang) compiles to native machine code. Inspecting the emitted C across `.lake/build/ir/` revealed four language-specific phenomena responsible for almost the entire performance gap between naive Lean 4 numerical code and hand-written C.

### 1.1 ANF Boolean CSE Defeating `Float.ofScientific` Hoisting

In Lean 4, floating-point decimal literals such as `0.0`, `2.0`, `1.0e-4`, or `1.0e30` desugar to `Float.ofScientific (m : Nat) (sign : Bool) (e : Nat)`, backed by the runtime C function `l_Float_ofScientific(lean_object*, uint8_t, lean_object*)`, which performs arbitrary-precision GMP integer exponentiation (`mpz`). Normally, Lean's closed-term extractor hoists constant expressions into module-level `lean_float_once` cells initialized once at startup.

However, whenever a function contains conditional branches (`if`), Lean's ANF Common Subexpression Elimination (CSE) pass frequently unifies the literal `Bool` sign argument (`uint8_t = 0` or `1`) of `Float.ofScientific` with a local runtime branch variable known to hold `0` or `1` along that branch:

```c
/* Unhoisted runtime GMP call emitted inside an `if` branch: */
v_m = lean_unsigned_to_nat(10u);
v_e = lean_unsigned_to_nat(29u);
v_f = l_Float_ofScientific(v_m, v_local_branch_bool, v_e);
```

Because `v_local_branch_bool` is a local runtime variable rather than a syntactic constant, closed-term extraction refuses to hoist the call. Across our initial seven hot modules, `986` floating-point literals remained unhoisted, causing tens of millions of multi-threaded GMP `malloc`/`free` allocations per frame and capping 14-core throughput at `0.03–0.05 Mrays/sec`.

**Solution (`FloatLit.lean`)**: We introduce a 12-line compile-time `@[term_elab scientific]` elaborator that evaluates `Float.ofScientific m sign e` inside the Lean elaborator at compile time and emits `Float.ofBits <uint64_literal>`:

```lean
@[term_elab scientific]
def elabFastScientific : Lean.Elab.Term.TermElab := fun stx _ => do
  let s : Lean.TSyntax `scientific := ⟨stx⟩
  let (m, sign, e) := s.getScientific
  let bits : UInt64 := (Float.ofScientific m sign e).toBits
  let numLit := Lean.Syntax.mkNumLit (toString bits.toNat)
  Lean.Elab.Term.elabTerm (← `(Float.ofBits ($numLit : UInt64))) (some (Lean.mkConst ``Float))
```

Because `Float.ofBits` takes a single `UInt64` bit pattern with no `Bool` argument, 100% of literals hoist cleanly (`0` runtime `l_Float_ofScientific` calls across the entire engine), yielding an immediate **~200× throughput jump**.

### 1.2 Multi-Core Atomic `m_rc` Cache-Line Ping-Ponging

When a read-only scene structure (`SceneData`) is captured by `Task.spawn` closures across $N$ worker threads, Lean's runtime invokes `lean_mark_mt`, setting the reference count field `m_rc < 0` on `SceneData` and all reachable `FloatArray` and `Array UInt32` buffers. Once `m_rc < 0`, any non-borrowed reference pass executes atomic `fetch_add` / `fetch_sub` (`LDADDAL` on ARM64). With 14 cores executing several atomic operations per ray on the *same* `bvhBounds->m_rc` cache line, hardware cache-coherency invalidations capped 14-core speedup at just `1.32×` over single-core (`5.84` vs `4.44 Mrays/sec`).

**Solution (`Renderer.lean` + `@&` Borrowing)**:
1. Every hot-path reader (`bvhClosestHit`, `bvhAnyHit`, `bvhClosestLoop`, `bvhAnyLoop`, `pathBounceLoop`, `fget`, `u32get`) marks read-only arrays and `SceneData` as borrowed (`@&`), suppressing reference-count instructions in emitted C.
2. At worker entry—*after* `Task.spawn` crosses the thread boundary—each worker allocates a private deep copy (`cloneSceneThreadLocal`, ~150 KB, taking `<0.15 ms` once per thread). Newly allocated thread-local objects have positive `m_rc = 1` (single-threaded non-atomic) and reside in core-private L1/L2 caches with zero cross-core cache-line sharing, raising parallel scaling from `1.32×` to **`9.78×`** across heterogeneous 10P+4E silicon.

### 1.3 Nested Structure Pointer Boxing & `for`-Loop `MProd` Allocation

In Lean 4's object ABI, fields of primitive scalar types (`Float`, `UInt64`, `UInt32`, `Bool`) are stored unboxed inline inside a constructor's scalar payload area, whereas nested `structure` fields (such as `p : Vec3` inside `HitInfo`) are stored as boxed `lean_object*` heap pointers. Returning a `TraceSample` containing three `Vec3` fields therefore performs four separate heap allocations (`3 × Vec3 + 1 × TraceSample`). Similarly, imperative `for` loops in `Id.run do` mutating $k$ local variables thread state through nested heap-allocated `MProd` pairs on every pixel.

**Solution**: Flattening `Camera`, `CameraRay`, `HitInfo`, `LightSample`, `TraceSample`, and `BounceStep` to pure scalar fields (with `@[always_inline]` `Vec3` projections) and replacing imperative pixel loops with tail-recursive scalar accumulators boosted 720p primary+shadow throughput by **7×** (from `10.5` to **`83.04 Mrays/sec`**).

### 1.4 Zero-Allocation 6-Register BVH Shift-Stack & Proved Block Loads

Standard BVH traversal maintains a per-ray node stack in memory. Because our 12-bin 3-axis SAH builder caps tree depth at `23` and packs leaves inline into 32-bit child metadata words (Aila-Laine Dual-AABB layout, storing both left and right child AABBs contiguously as 12 `Float`s per interior node), only interior node indices (`< 65,535`, 16 bits) ever require stacking.

We pack a 24-slot × 16-bit LIFO stack directly into **six unboxed `UInt64` CPU general-purpose registers** (`RegStack24 : s0..s5`):

```lean
@[always_inline] def push (st : RegStack24) (nodeId : UInt64) : RegStack24 :=
  let v := nodeId &&& 0xFFFF
  { s5 := (st.s5 <<< 16) ||| (st.s4 >>> 48)
    s4 := (st.s4 <<< 16) ||| (st.s3 >>> 48)
    s3 := (st.s3 <<< 16) ||| (st.s2 >>> 48)
    s2 := (st.s2 <<< 16) ||| (st.s1 >>> 48)
    s1 := (st.s1 <<< 16) ||| (st.s0 >>> 48)
    s0 := (st.s0 <<< 16) ||| v }
```

On ARM64, `(a <<< 16) ||| (b >>> 48)` compiles to a single-cycle `EXTR` instruction with zero stack memory reads or writes. Paired with `usize_offset_in_bounds`—which proves all 12 `FloatArray.uget` loads of a Dual-AABB node in-bounds behind a single `(12 ≤ sz ∧ base ≤ sz - 12)` check—`bvhClosestLoop` and `bvhAnyLoop` execute with **`lean_alloc_ctor = 0`**, **`lean_inc = 0`**, and **`lean_dec = 0`**.

---

## 2. Physically-Based Light Transport & Optical Models

Beyond geometric speed, the integrator implements production rendering algorithms rarely found in functional ray tracers:

- **Next-Event Estimation (NEE) with Veach MIS**: Analytic solid-angle cone sampling for spherical luminaires and barycentric area sampling for triangular softboxes, combined with BSDF continuation via Veach's balanced Power Heuristic ($\beta = 2$).
- **Trowbridge-Reitz GGX Conductors**: Microfacet half-vector importance sampling with exact `D(h)` throughput cancellation and separable Smith $G_1$ masking-shadowing.
- **Beer–Lambert Volumetric Dielectrics & Cauchy Chromatic Dispersion**: Exact exponential absorption $\exp(-\boldsymbol{\sigma}_a t)$ along interior glass segments, plus unbiased 3-band Hero-Wavelength spectral splitting ($650\text{ nm}, 532\text{ nm}, 450\text{ nm}$) modeling wavelength-dependent refractive indices $n(\lambda)$ with zero extra ray branching.
- **Airy Thin-Film Optical Interference**: Analytical optical path-difference phase interference $\Delta = 2 n_{\text{film}} d \cos\theta_t$ producing angle- and thickness-dependent dichroic iridescence.
- **G-Buffer-Guided À-Trous Wavelet Denoiser & ACES Tone Mapping**: Multi-scale (`step = 1, 2, 4`) edge-stopping B3-spline filter weighted by surface normal ($\max(0, \mathbf{n}_p\cdot\mathbf{n}_q)^{24}$), first-hit albedo, and luminance similarity.

---

## 3. Machine-Checked Formal Verification (`Proofs.lean`)

All proofs reside alongside the engine and check directly in the Lean 4 kernel with **zero `sorry`** and zero runtime cost (`Prop` erasure):

1. **Specular Reflection Norm Preservation & ONB Orthogonality**: `IVec3.reflect_preserves_norm_sq` proves $\|\mathbf{d} - 2(\mathbf{d}\cdot\mathbf{n})\mathbf{n}\|^2 = \|\mathbf{d}\|^2$ whenever $\|\mathbf{n}\|^2 = 1$, and `cross_orthogonal_{left,right}` proves $(\mathbf{a}\times\mathbf{b})\cdot\mathbf{a} = (\mathbf{a}\times\mathbf{b})\cdot\mathbf{b} = 0$.
2. **Inductive BVH Traversal Completeness**: `bvh_traversal_never_misses_enclosed_primitive` proves by structural induction over `FormalBVH` hierarchies that AABB slab pruning never discards a leaf containing a true geometric intersection.
3. **BSDF, MIS & Spectral Conservation**: `schlick_fresnel_energy_conservation` ($R_0 \le F(\theta) \le 1$, $F + T = 1$), `veach_mis_power_partition_of_unity` ($w_{\text{light}} + w_{\text{bsdf}} = 1$), and `hero_wavelength_dispersion_unbiased`.
4. **Register-Stack & Encoding Proofs**: `regStack_lifo_across_register_boundary` (`bv_decide` bit-blasted verification across 64-bit register boundaries), `leaf_meta_roundtrip_count`, `tri_prim_decode_roundtrip`, `usize_offset_in_bounds`, and RFC 1950/1951 PNG/zlib stream invariants.

---

## 4. Empirical Evaluation

All benchmarks were executed on an Apple M4 Pro (14 cores: 10 performance + 4 efficiency) compiled with Lean `v4.37.1` (`-O3 -mcpu=native -fno-math-errno -fno-trapping-math -funroll-loops`).

| Benchmark / Scene | Primitives | SAH Build | Primary+Shadow (720p) | Full Monte Carlo Path Tracing |
| :--- | ---: | ---: | ---: | ---: |
| `rtiow` (`500×333 @ 80 SPP, depth 30`) | 485 | **0.89 ms** | **83.04 Mrays/s** | **66.65 Mrays/s** (**0.479 s** total) |
| `cornell` (Cornell Box + Smooth Torus Knot) | 4,366 | **10.93 ms** | **72.69 Mrays/s** | **43.60 – 50.96 Mrays/s** |
| `crystal` (Dispersive Diamond + Thin-Film) | 4,860 | **11.77 ms** | **58.71 Mrays/s** | **36.62 – 46.51 Mrays/s** |
| `showcase` (Hero Scene + Hollow Ruby Glass) | 7,034 | **18.79 ms** | **44.05 Mrays/s** | **36.24 – 43.99 Mrays/s** |
| `galaxy` (Spiral Crystal Vortex) | 15,532 | **41.05 ms** | **52.01 Mrays/s** | **30.52 – 33.61 Mrays/s** |

On the standard `500 × 333 @ 80 SPP, maxDepth = 30` RTIOW benchmark, pure Lean 4 execution drops from `~490 s` (`kmill/lean4-raytracer`) to **`0.479 s`** (**1,022× speedup**), outperforming the `~6.0 s` hand-translated C baseline by **12.5×** while simultaneously guaranteeing memory safety and machine-checked geometric/optical invariants.

---

## References

1. P. Shirley, *Ray Tracing in One Weekend*, 2016–2020.
2. K. Miller, `kmill/lean4-raytracer`: Ray tracer in Lean 4 with C benchmark comparison, GitHub.
3. A. Kalinauskas, `AntanasKal/lean4-simple-rtx`: Simple ray tracer in Lean 4, GitHub.
4. T. Aila and S. Laine, "Understanding the Efficiency of Ray Traversal on GPUs," *Proc. High-Performance Graphics (HPG)*, 2009.
5. E. Veach, *Robust Monte Carlo Methods for Light Transport Simulation*, Ph.D. Thesis, Stanford University, 1997.
6. T. Duff et al., "Building an Orthonormal Basis, Revisited," *Journal of Computer Graphics Techniques (JCGT)*, 6(1), 2017.
7. B. Walter et al., "Microfacet Models for Refraction through Rough Surfaces," *EGSR*, 2007.
8. L. de Moura and S. Ullrich, "The Lean 4 Theorem Prover and Programming Language," *CADE-28*, 2021.
