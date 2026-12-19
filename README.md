# The Mean Lean Ray Tracing Machine

[![Lean Action CI](https://github.com/tommac/TheMeanLeanRayTracingMachine/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tommac/TheMeanLeanRayTracingMachine/actions/workflows/lean_action_ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-v4.37.1-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Technical Paper](https://img.shields.io/badge/Paper-PDF%20%26%20Monograph-purple.svg)](docs/TECHNICAL_PAPER.md)

A 100% pure **Lean 4** (`v4.37.1`) physically-based ray tracing and Monte Carlo MIS path tracing engine compiled ahead-of-time via `leanc` (`-O3`) to native machine code with **zero hand-written C/C++ or `@[extern]` FFI** and **zero external dependencies**.

![Showcase Render — Smooth 24K Gold (2,3) Trefoil Torus Knot, Airy Thin-Film Iridescent Sphere, Cauchy-Dispersive Crystals, and Hollow Beer-Lambert Ruby Glass](renders/showcase.png)

| Pure-Lean Animated `GIF89a` Turntable (`--gif`) | Kinetic Instancing, Motion Blur & 2D-CDF HDRI (`motion`) |
| :---: | :---: |
| ![Animated Crystal Turntable](renders/turntable.gif) | ![Kinetic Motion Blur & Instancing](renders/motion.png) |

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
5. **Real-World 3D Asset Pipeline & Interactive Modes (`ObjLoader.lean`, `EnvMap.lean`, `GifIO.lean`, `Interactive.lean`)**:
   - **Pure-Lean Wavefront `.obj` + `.mtl` Mesh Loader & Exporter** with automatic area-weighted smooth vertex normal reconstruction and affine `Transform3D` instancing (`--obj assets/crystal_sculpture.obj`).
   - **Pure-Lean Radiance `.hdr` (RGBE Adaptive RLE) Environment Map Codec** with $O(\log W + \log H)$ **2D Marginal/Conditional CDF Veach MIS Importance Sampling** (`--hdr`).
   - **Swept-AABB Physical Shutter Motion Blur** (`t ∈ [0, 1]` continuous trajectory enclosure) & multi-instance colonnade scenes (`--scene motion`, 27,087 primitives).
   - **Interactive Real-Time WASD Flythrough + Progressive MIS Path-Tracing Viewer (`--interactive`)**: 300–450+ FPS while flying (`WASD`/`QE`/`IJKL`), automatically switching to progressive Monte Carlo MIS accumulation (`2 -> 4 -> 8 -> ... SPP`) when stationary.
   - **Pure-Lean Multi-Frame Animated `GIF89a` LZW Encoder** (`6×7×6` perceptual palette + `4×4` Bayer dithering + variable-width 9..12-bit LZW, `--gif renders/turntable.gif`), alongside RFC 2083 `.png`, `.ppm`, and 430+ FPS `--live` 24-bit ANSI TrueColor terminal output.
6. **Hardware FMA Slab Math & Shadow-Occluder Ray Caching (`BVH.lean`, `Integrator.lean`)**:
   - Fused Multiply-Add (`minX * invDx + negOxInvDx`) 12-float Dual-AABB tests paired with per-scanline last-hit shadow-occluder caching (`bvhAnyHitCached`, jumping `showcase` 720p throughput from `44.05` to **`57.63 Mrays/sec`**).
7. **Machine-Checked Lean 4 Kernel Proofs (`Proofs.lean`, Zero `sorry`)**:
   - **Full 24-Depth `RegStack24` Capacity Proof (`regStack_full_24_depth_lifo`)**: Bit-blasted (`bv_decide`) across all 384 bits of `s0..s5` (`6 × UInt64`).
   - **Specular Reflection & Snell Refraction Unit-Norm Preservation + Total Internal Reflection**: `reflect_preserves_norm_sq`, `snell_refract_preserves_norm_sq`, `snell_total_internal_reflection_condition`, and cross-product ONB orthogonality.
   - **Inductive BVH Completeness, Continuous Motion-Blur Swept-AABB Enclosure & Runtime Stride Safety**: `bvh_traversal_never_misses_enclosed_primitive`, `swept_motion_aabb_encloses_trajectory`, and `runtime_bvh_dual_aabb_layout_sound`.
   - **Optical Energy Conservation & Stream Specs**: Schlick Fresnel bounds ($0 \le F(\theta) \le 1$, $F + T = 1$), Veach MIS Power Heuristic partition of unity ($w_{\text{light}} + w_{\text{bsdf}} = 1$), Hero-Wavelength dispersion unbiasedness, and RFC 1950/1951 PNG/zlib invariants.

## Quick Start

```bash
# Build native executable and run the flagship demo
lake build
./.lake/build/bin/mean-lean-rt

# Launch interactive WASD flythrough + live progressive MIS path-tracing viewer!
./.lake/build/bin/mean-lean-rt --interactive --scene showcase

# Stream REAL-TIME orbiting 24-bit TrueColor ray tracing directly in your terminal (zero FFI!)
./.lake/build/bin/mean-lean-rt --live 36 --scene showcase

# Export a looping animated GIF89a turntable in 100% pure Lean 4
./.lake/build/bin/mean-lean-rt --scene crystal --frames 12 --gif renders/turntable.gif

# Load and render any Wavefront .obj (+ .mtl) 3D model
./.lake/build/bin/mean-lean-rt --obj assets/crystal_sculpture.obj --out renders/sculpture.png

# Run extended self-test & hardware throughput benchmark suite (6 scenes up to 27,087 prims)
./.lake/build/bin/mean-lean-rt --bench
```
