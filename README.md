# The Mean Lean Ray Tracing Machine

[![Lean Action CI](https://github.com/tommac/TheMeanLeanRayTracingMachine/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tommac/TheMeanLeanRayTracingMachine/actions/workflows/lean_action_ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-v4.37.1-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Technical Paper](https://img.shields.io/badge/Paper-PDF%20%26%20Monograph-purple.svg)](docs/TECHNICAL_PAPER.md)

A 100% pure **Lean 4** (`v4.37.1`) physically-based ray tracing and Monte Carlo MIS path tracing engine compiled directly to native machine code (`-O3`) with **zero C/C++ FFI files** and **zero external dependencies**.

![Showcase Render — Smooth 24K Gold (2,3) Trefoil Torus Knot, Airy Thin-Film Iridescent Sphere, Cauchy-Dispersive Crystals, and Hollow Beer-Lambert Ruby Glass](renders/showcase.png)

| Crystal Cathedral (Cauchy Dispersion + Thin-Film) | Cornell Box (Global Illumination + Caustics) |
| :---: | :---: |
| ![Crystal Cathedral](renders/crystal.png) | ![Cornell Box](renders/cornell.png) |

| 15,532-Primitive Spiral Galaxy Vortex (SAH BVH) | RTIOW 485-Sphere Benchmark (0.479 s, 66.65 Mrays/s) |
| :---: | :---: |
| ![Spiral Galaxy](renders/galaxy.png) | ![RTIOW Benchmark](renders/rtiow.png) |

## Head-to-Head vs. Existing Lean 4 & Hand-Written C Ray Tracers

Measured on Peter Shirley's classic *Ray Tracing in One Weekend* 485-sphere cover scene (`--scene rtiow`) at **`500 × 333` pixels, `80` samples/pixel, `maxDepth = 30`**, raw Monte Carlo (no denoiser):

| Engine | Implementation | Time | Throughput | Speedup |
| :--- | :--- | ---: | ---: | ---: |
| `kmill/lean4-raytracer` | Pure Lean 4 (10 threads, Apple Silicon) | ~490.0 s (8m 10s) | ~0.07 Mrays/s | 1x |
| `kmill/lean4-raytracer` (C baseline) | Hand-translated optimized C | ~6.0 s | ~5.3 Mrays/s | ~82x |
| **The Mean Lean Ray Tracing Machine** | **100% Pure Lean 4 (Zero FFI)** | **0.479 s** (incl. 0.89 ms BVH build) | **66.65 Mrays/s** (peak **83.04 Mrays/s**) | **1,022x vs Lean / 12.5x vs C** |

## What Makes This Engine Unique in Lean 4

1. **Compile-Time IEEE-754 Bit-Literal Elaborator (`FloatLit.lean`)**: Eliminates all runtime GMP `Float.ofScientific` calls (which otherwise prevent closed-term hoisting when Lean's ANF CSE merges `Bool` signs across branches) by elaborating decimal literals directly to `Float.ofBits <uint64>` at compile time.
2. **Aila-Laine Dual-AABB 12-Bin SAH BVH + Unboxed 6-Register Shift Stack (`BVH.lean`)**:
   - Inline leaf packing eliminates 50% of BVH nodes and all leaf pointer indirections.
   - Entire 24-deep front-to-back traversal stack lives in six unboxed 64-bit CPU registers (`s0..s5 : UInt64`, `RegStack24`) with **zero heap allocations (`lean_alloc_ctor = 0`)** per ray.
   - Machine-checked `USize` block bounds proofs (`FastArray.usize_offset_in_bounds`) prove 4-, 9-, and 12-float contiguous `FloatArray.uget` blocks safe behind a single branch.
3. **Flat-Scalar Zero-Pointer-Box Structs & Thread-Local Cache Isolation (`Renderer.lean`)**:
   - `Camera`, `HitInfo`, `LightSample`, `TraceSample`, and bounce-step records contain **zero** nested `lean_object*` pointer fields.
   - Per-worker single-threaded (`m_rc = 1`) `SceneData` replicas + `@&` borrowed annotations eliminate cross-core atomic `LDADDAL` reference-count cache-line contention (`9.78x` parallel scaling across heterogeneous Apple Silicon P+E cores).
4. **Production Optical Physics (`Material.lean`, `Integrator.lean`)**:
   - **Next-Event Estimation (NEE) + Veach MIS Power Heuristic** (exact solid-angle spherical cone sampling + triangle area light sampling).
   - **Cauchy Hero-Wavelength Spectral Chromatic Dispersion** (unbiased 3-band spectral splitting with zero extra rays, producing rainbow prismatic fire in faceted crystals).
   - **Airy Thin-Film Optical Interference** (wavelength-dependent $2 n_{\text{film}} d \cos\theta_t$ phase interference for iridescent soap-bubble and dichroic oxide surfaces).
   - **Trowbridge-Reitz GGX Microfacet Conductors**, **Beer–Lambert Volumetric Absorption**, **Clearcoat Ceramics**, and **5-Octave 3D FBM Carrara Marble**.
   - **G-Buffer-Guided À-Trous Wavelet Denoiser** & **ACES Filmic Tone Mapping** (`PostProcess.lean`).
5. **100% Pure-Lean Output & Real-Time Live Terminal Cinema (`ImageIO.lean`, `Main.lean`)**:
   - RFC 2083 `.png` encoder (IEEE 802.3 CRC-32, RFC 1950 zlib, RFC 1951 DEFLATE, Adler-32), binary `.ppm` (`P6`), and **real-time `--live` orbiting 24-bit ANSI TrueColor terminal ray tracing** with zero FFI.
6. **Machine-Checked Lean 4 Kernel Proofs (`Proofs.lean`, Zero `sorry`)**:
   - Specular reflection norm preservation: $\|\mathbf{d} - 2(\mathbf{d}\cdot\mathbf{n})\mathbf{n}\|^2 = \|\mathbf{d}\|^2$ for unit $\|\mathbf{n}\|^2 = 1$, plus cross-product ONB orthogonality $(\mathbf{a}\times\mathbf{b})\cdot\mathbf{a} = 0$.
   - Inductive BVH tree traversal completeness: AABB slab pruning never misses an enclosed hit at any hierarchy depth (`bvh_traversal_never_misses_enclosed_primitive`).
   - Schlick Fresnel energy conservation ($0 \le F(\theta) \le 1$, $F + T = 1$), Veach MIS Power Heuristic partition of unity ($w_{\text{light}} + w_{\text{bsdf}} = 1$), and Hero-Wavelength dispersion unbiasedness.
   - 6-register `RegStack24` LIFO bit-shift correctness across 64-bit register boundaries, primitive/leaf bit-packing bijections, and RFC 1950/1951 PNG/zlib invariants.

## Quick Start

```bash
# Build native executable and run the flagship demo (self-tests + RTIOW comparison + 5 PNGs + TrueColor preview)
lake build
./.lake/build/bin/mean-lean-rt

# Stream REAL-TIME orbiting 24-bit TrueColor ray tracing directly in your terminal (zero FFI!)
./.lake/build/bin/mean-lean-rt --live 36 --scene showcase

# Run full hardware throughput, multi-core scaling & RTIOW head-to-head benchmark suite
./.lake/build/bin/mean-lean-rt --bench

# Render any of the 5 built-in scenes (`showcase`, `cornell`, `crystal`, `galaxy`, `rtiow`)
./.lake/build/bin/mean-lean-rt --scene crystal --width 1280 --height 720 --spp 64 --out renders/crystal_720p.png
```
