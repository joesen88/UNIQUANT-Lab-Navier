# UNIQUANT-Lab-Navier: Bit-Exact 128-Bit 3D Navier-Stokes & Chaotic ODE Solvers

- **Author:** J. C. Anders (2026)
- **Formal Lean 4 Verification:** `joesen88/UNIQUANT-Formal` (DOI: `10.5281/zenodo.24629562`)
- **Foundational Research:** `joesen88/Uniquant23` (DOI: `10.5281/zenodo.24570873`)
- **Core Architecture:** Exact rational time quantization ($q = 75/1012\,\mathrm{s}$), integer denominator `1512` D3Q27 lattice hydrodynamics, and 128-bit fixed-point arithmetic (`0 LSB` cross-platform drift).

## Overview

Conventional floating-point solvers (`float32` / `float64`) suffer from non-associative rounding drift, mass leakage over long time horizons, and hardware divergence between CPUs and GPUs. **UNIQUANT-Lab-Navier** implements the formally verified integer-first algorithms of the UNIQUANT framework in native **C++128**, **OpenMP**, and **NVIDIA CUDA**, achieving **bit-identical parity (`0 LSB` difference)** across CPU and GPU hardware while sustaining multi-billion-step throughput.

## 1. 3D Navier-Stokes / D3Q27 Lattice Benchmarks (NVIDIA RTX 5070)

Benchmarked on an **NVIDIA GeForce RTX 5070 (12 GB GDDR7)** using exact integer collision-and-streaming kernels (`denominator = 1512`, $\nu = 1/6$, `Steps 156–164` & `Step 171`) with exact telescopic remainder conservation:

| 3D Grid Resolution | Active Populations | Time Steps | Total Cell Updates | VRAM Used | Runtime | Throughput | Mass Drift |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **128³** (`2.10M` cells) | 56.6M | **100,000** | **209.7 Billion** | 0.91 GB | 228.07 s | **919.5 MLUPS** | **0 LSB** (Exact) |
| **280³** (`21.95M` cells) | **592.7M** | 2,000 | 43.9 Billion | **9.48 GB** | 47.47 s | **924.9–936.7 MLUPS** | **0 LSB** (Exact) |
| **280³** (`21.95M` cells) | **592.7M** | **10,000** | **219.5 Billion** | **9.48 GB** | **238.95 s** | **918.7 MLUPS** | **0 LSB** (Exact) |

## 2. Chaotic ODE & Cross-Hardware Parity Benchmarks (Lorenz System)

Evaluated against standard IEEE-754 solvers (`SciPy RK45`, `LSODA`, `DOP853`, and native hardware CUDA `float64`) on the rational quantum grid ($\Delta t = q/8$):

| Implementation / Backend | Workload / Horizon | Runtime | Throughput | Accuracy / Determinism |
| :--- | :--- | ---: | ---: | :--- |
| **SciPy `RK45` (`rtol=1e-6`)** | 1 traj, $t \approx 14.8\,\mathrm{s}$ | 13.10 ms | 0.12 MSteps/s | $\mathrm{RMSE} = 2.28 \times 10^{-2}$ |
| **SciPy `LSODA` (`rtol=1e-7`)** | 1 traj, $t \approx 14.8\,\mathrm{s}$ | 7.88 ms | 0.20 MSteps/s | $\mathrm{RMSE} = 3.81 \times 10^{-3}$ |
| **UNIQUANT C++128 (1 Core)** | 1 traj, $t \approx 14.8\,\mathrm{s}$ | **0.09 ms** | 17.8 MSteps/s | **$\mathrm{RMSE} = 3.86 \times 10^{-3}$** (**145× faster**) |
| **SciPy `RK45` (Long-Horizon)** | 1 traj, $t = 92{,}638\,\mathrm{s}$ | 87.63 s | 0.045 MSteps/s | $\langle z \rangle = 25.2596$ (7.3% float drift) |
| **UNIQUANT C++128 (1 Core)** | $10^8$ steps ($t = 926{,}383\,\mathrm{s}$) | **5.81 s** | **17.2 MSteps/s** | **$\langle z \rangle = 23.5498$** (Lit: `23.55`), $r_{\max}=52.53$ |
| **UNIQUANT C++128 (16-Core OMP)** | $10^4$ trajs $\times 10^4$ steps | **0.70 s** | **142.1 MSteps/s** | Synchronous rational lockstep |
| **Native CUDA `float64` (RTX 5070)** | $10^5$ trajs $\times 10^4$ steps ($10^9$) | 200.62 ms | 4.98 GSteps/s | **35.29** CPU–GPU self-divergence |
| **UNIQUANT CUDA128 (RTX 5070)** | **$1.65 \times 10^8$ trajs** ($7.92\,\mathrm{GB}$ VRAM) | **46.83 s** | **2.12 GSteps/s** | **0 LSB** CPU–GPU parity ($\langle z \rangle = 23.5569$) |

### Deterministic Chaos Prediction Horizon (Lyapunov Time)

Evaluated against a 150-digit arbitrary-precision `Decimal` ground truth ($\Delta t = q/16$, divergence threshold $\|\Delta \mathbf{x}\|_2 > 1.0$):
- **IEEE-754 `float32`:** `21.31 s`
- **IEEE-754 `float64`:** `41.38 s`
- **UNIQUANT 128-Bit (`SCALE = 10^18`):** **`44.68 s`**
- **UNIQUANT Unbounded / 256-Bit (`SCALE = 10^30`):** **`77.93 s`** (+88% longer deterministic predictability than `float64`)
