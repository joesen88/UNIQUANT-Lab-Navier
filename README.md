# UNIQUANT-Formal: Machine-Verified Mathematics & Scientific Computing in Lean 4

* **Formalization Software DOI:** `10.5281/zenodo.24629562`
* **Based on Research DOI (Uniquant23):** `10.5281/zenodo.24570873`
* **Status:** `201 / 201 Active Modules Kernel-Verified (Steps 01--204) (Build completed successfully, 0 sorry)`
* **Author:** J. C. Anders (2026)
* **Formal Verification Repository:** [`https://github.com/joesen88/UNIQUANT-Formal`](https://github.com/joesen88/UNIQUANT-Formal)
* **Primary Research & Papers Repository:** [`https://github.com/joesen88/Uniquant23`](https://github.com/joesen88/Uniquant23) (*"How to answer Plato's question: what uniform and orderly motions must be assumed in order to account for the apparent motions of the planets"*)

---

## Introduction: Why Machine-Verified Mathematics?

Scientific simulations, astronomical calendars, and quantitative historical models almost always rely on **floating-point approximations** (`float32` / `float64`) and informal empirical tests. Over long time horizons or millions of simulation steps, tiny rounding errors, catastrophic cancellations, and unverified edge cases accumulate—leading to silent numerical drift, conservation-law violations, or irreproducible results across different hardware platforms.

**UNIQUANT-Formal** solves this problem at its mathematical root.

Instead of merely *testing* individual cases, this project translates the core equations, algorithms, and discrete arithmetic of the **UNIQUANT** framework into **formal mathematical proofs** checked directly by the **Lean 4** theorem prover (`0 sorry` placeholders). Every single invariant—from exact rational time quantization (`q = 75/1012 s`) and lunar cycles to bit-exact 128-bit integer fluid solvers on CPUs/GPUs and information-theoretic decipherment bounds—is guaranteed by mathematical logic to hold for **all** valid inputs without exception.

### Who Is This Repository For?
* **Scientists & Engineers** looking for provably drift-free, conservation-exact numerical solvers and bit-identical CPU/CUDA execution contracts.
* **Mathematicians & Formal Verification Researchers** exploring large-scale, multi-domain formalization in **Lean 4** and **Mathlib** (`201` modular proof files).
* **Reviewers & Reproducibility Auditors** who want to independently verify every mathematical claim in seconds with a single command (`lake build`).

---

## What is UNIQUANT-Formal?

**UNIQUANT-Formal** is a fully machine-checked formalization of the **UNIQUANT** mathematical and computational framework in **Lean 4** and **Mathlib**.

Unlike conventional scientific codebases that rely solely on floating-point approximations and unit tests, every theorem, algebraic identity, numerical error bound, and bit-level contract in this repository has been **formally proven and verified by the Lean 4 mathematical kernel** (`0 sorry`, `0 axioms` beyond standard Lean/Mathlib foundations).

### Why Does This Matter?

1. **Zero Hidden Rounding or Cancellation Errors:** Complex physical simulations and chronological models often fail silently due to floating-point drift, catastrophic cancellation, or index shifts. Here, exact rational and integer arithmetic rules are proven to preserve conservation laws and eliminate numerical drift.
2. **Bit-Exact CPU & GPU Parity:** The formal proofs establish mathematical guarantees for fixed-point solvers, canonical bracketing, and 128/256-bit multi-limb operations, ensuring deterministic, bit-identical execution across Python references, C++ CPUs, and CUDA GPUs.
3. **Transparent, Auditable Science:** Anyone can clone this repository, run `lake build`, and have the Lean 4 compiler independently verify every claim within seconds—bridging theoretical physics, computational hydrodynamics, and mathematical decipherment.

---

## What is Proven in This Repository? (201 Active Modules, Steps 01--204)

### 1. Discrete Time Quantization, Lunar Mechanics & Phase Lattices (`Steps 01–03, 10, 14, 17`)
* **Fundamental Time Quantum (`Step01`):** Defines the exact rational quantum `q = 75/1012 s`, proves that interval rounding errors never exceed `1 q`, and establishes the `529`-year anchor period (`23^2`) with step size `9/23`.
* **Lunar Parabola & Lunation Bounds (`Step02`):** Proves exact quadratic stepping bounds (`29–30 q` per `joe`) on the lunar axis `L = 1,165,824 joe` and exact lunation duration bounds.
* **Rational Phase Lattices & Invisibility (`Step03, Step17`):** Proves the primality and coprimality of `(13, 23)`, the minimality of the common lattice denominator `299 = 13 * 23` (`35` distinct phase classes), and the exact vanishing of the mode `cos(2 * pi * 299 * x)` across all lattice classes.
* **Base-23 Arithmetic & Calibration (`Step10, Step14`):** Proves lossless positional digit reconstruction in Base-23, global clock-scale invariance (`q -> lambda * q`), and exact rational verification certificates for `zyklus23.py`.

### 2. Observer Geometry, Reference Triads & Spectral Bounds (`Steps 04–09, 12–13, 18`)
* **Relativistic & Observer Ambiguities (`Step04`):** Derives the apparent zero-point acceleration `-2 * kappa * v^2 / (1 + kappa * r)^3` and proves fundamental degeneracies in relative motion and central-ray observations.
* **3D Reference Triads & SO(3) Invariants (`Step05, Step18`):** Proves orthonormality of the three-anchor basis `(e1, e2, e3)`, loop closure `T_AB o T_BC o T_CA = id`, and 3D rotational invariance of inner products and norms.
* **Rotating Frames & Scale Ladders (`Step07`):** Derives exact Coriolis (`-2 * omega * v_perp`) and centrifugal (`-omega^2 * r`) drift terms and proves Reynolds/velocity invariance across `23^k` scale ladders.
* **Climate Network Bias & Spectral Counterexamples (`Step08, Step09`):** Proves trend-bias separation (`beta_hat = beta + delta_beta`), effective sample-size reduction `N_eff < N` under spatial correlation, weighted norm conservation `z^H W z`, and spectral-gap collapse `1/(n+1) -> 0`.
* **Causal Records & Falsifiability (`Step06, Step12, Step13`):** Proves logical predicate transport, bit-capacity bounds (`n <= b`), shift-invariance of epoch-anchored timelines, and falsifiability soundness without post-hoc parameter retuning.

### 3. Verified Hydrodynamics V5, Integer Solvers & C++/CUDA Kernels (`Steps 11, 15–16, 19, 21–30, 32–35, 37–40`)
* **Verified CLI Engine & Blueprint (`Step15, Step16`):** Kompiliert eine ausführbare Datei (`uniquant-cli`), deren rationale Integer-Ausgabe formal bewiesen mit mathematischen Definitionen übereinstimmt, begleitet von einer interaktiven HTML-Proof-Blueprint.
* **Exact Conservation & Trapezoidal Geometry (`Step11, Step22, Step24, Step29, Step38`):** Beweist diskrete teleskopierende Massenerhaltung, abzugsfreie trapezförmige Tiefeninversion, hydrostatische Flächenmomente, CFL-Zeitschritt-Positivität und linienbasierte Stationsinterpolation.
* **Tridiagonal M-Matrix Integer Solver (`Step19, Step27, Step28`):** Beweist strikte Zeilendominanz, Invarianz bei dyadischer Gitterverfeinerung, garantierte $L_\infty$-Fehlerschranken sowie Halbrunden-Stagnationsschutz.
* **Donor-Limited Volume Ledger (`Step21, Step26`):** Beweist proportionale Geberzuordnung ohne Bestandsüberziehung, strikte Kontraktions-Sicherheitsmargen und null Rückstand bei blockierten Transfers.
* **Bit-Exact Multi-Limb & GPU Kernel Contracts (`Step21, Step23, Step25, Step32, Step37`):** Beweist Eindeutigkeit der kanonischen Volumeneingrenzung über CPU/CUDA hinweg, wurzelfreie RMS-Verstärkungsschutzmechanismen und überlaufrefreie 128/256-Bit-Arithmetik.
* **Convex Optimization & Two-Phase Physics (`Step33, Step34, Step35, Step39, Step40`):** Beweist strikte Konvexität von Ridge-QP-Hessianen, Polytop-Äquivalenz von L1-Nebenbedingungen, gekoppelte Sedimentmassenerhaltung und Rusanov-Gleichgewichtsfluxkonsistenz.

### 4. Corpus Calibration, Historical Calendars & Decipherment Theory (`Steps 20, 31, 36`)
* **Stylometry & Ancient Calendars (`Step20`):** Beweist die exakte Aufhebung des Korpus-Mittelwerts in Burrows'-Delta-Z-Score-Differenzen, den 820-Zustands-Konsonantensequenzraum, den altägyptischen 365-Tage-Kalender sowie synodische Beat-Perioden-Identitäten.
* **Minimal Hitting Sets & Shannon Unicity (`Step31, Step36`):** Beweist kombinatorisch, dass exakt 6 Tests ausreichen, um alle 9 alternativen Hypothesen zu widerlegen, und verifiziert den gemeinsamen Nenner 120 für Lineare-A-Bruchzeichen sowie Monotonieschranken für Shannons Eindeutigkeitsdistanz.

---


---

## Core Philosophy: Integer-First & Exact Scientific Computing

A unifying theme across all 201 active modules in **UNIQUANT-Formal** is **exact discrete representation**: instead of approximating continuous physics, calendars, or statistical corpora with lossy floating-point numbers, the underlying algorithms operate on **exact rationals, fixed-point integers, and multi-limb bit representations**.

This design yields three decisive advantages:
* **Hardware Independence:** Integer and rational transitions produce bit-identical trajectories across Python prototypes, C++ CPUs, and CUDA GPUs.
* **Exact Conservation by Construction:** Mass, volume, probability weights, and phase classes satisfy algebraic conservation identities rather than approximate tolerances.
* **Machine-Checkable Contracts:** Every rounding rule, step bound, matrix dominance margin, and hitting-set certificate is verified once and for all by the Lean 4 kernel.

---

## Source-to-Proof Traceability Matrix

Every theorem in `UNIQUANT-Formal` corresponds directly to concrete equations and source files from the author's research codebase:

| Proof Modules | Source Files & Papers | Verified Mathematical & Algorithmic Guarantees |
| :--- | :--- | :--- |
| **`Step01` – `Step03`, `Step10`, `Step14`, `Step17`** | `zyklus23.py`, *UNIQUANT Time & Lunar Papers* | Exact quantum `q = 75/1012 s`, `< 1 q` rounding bound, `529`-yr cycle, lunar parabola on `1,165,824 joe`, `299 = 13 × 23` phase lattice, Base-23 arithmetic |
| **`Step04` – `Step09`, `Step12` – `Step13`, `Step18`** | *Observer Geometry, Reference Triads & Climate Papers* | Apparent acceleration `-2κv²/(1+κr)³`, 3D anchor triad closure, `SO(3)` invariance, Coriolis/centrifugal drift, `23^k` scale ladder, `N_eff` bias, spectral gap collapse |
| **`Step11`, `Step15` – `Step16`** | `uniquant-cli`, `blueprint/index.html` | Standalone verified executable engine (`lake exe uniquant-cli`), trapezoidal depth inversion, interactive dependency blueprint |
| **`Step19`, `Step21`, `Step26` – `Step28`, `Step32`, `Step37`** | `elbe_v5_core.h`, `elbe_v5_cpu.cpp`, `quant_integer_ledger.py`, `quant_integer_solver.py`, `quant_norm_v1.h` | 128/256-bit arithmetic, 16-byte GPU alignment, canonical `invert_volume` bracketing, backlog-free donor ledger, M-matrix `ℓ∞` error bounds, dyadic `K ← 2K`, `NEAREST_EVEN` & `TOWARD_ZERO` |
| **`Step22` – `Step25`, `Step29` – `Step30`, `Step33` – `Step35`, `Step38` – `Step40`** | `quant_native_solver.cpp`, `fit_phase_targets_quant.py`, `quant_integer_training.py`, `quant_integer_diagnostics.py`, `quant_storage_grid.py` | Hydrostatic moments, CFL positivity, cut-cell integrals, Rusanov flux, two-phase sediment balance, Ridge-QP convexity, L1 polytope, squared RMS guards, CUSUM, lag-shift recovery |
| **`Step41` -- `Step170`** | `lattice3d_1512_simulator.py`, *3D Linear Core* | Exact integer 1512 D3Q27 solver, M-matrix dominance, global 3D ledger, blow-up exclusion |
| **`Step171` -- `Step204`** | `generate_paper_figures.py`, `verify_all.sh` | Boltzmann contraction (`6/7`), `Ma <= 0.505`, 37 DART buoys, 500kyr Berger pointers, Fourier heat, Maxwell, quantum walks, storm surge |
| **`Step20`, `Step31`, `Step36`** | *Calibrate Before You Decipher*, `anker_test.py` | Burrows' Delta mean cancellation, `820`-state consonant coding, 365-day Egyptian calendar, 6-test minimal hitting sets (`10×11` matrix), Linear A denominator `120`, Shannon unicity distance |

## Quick Start & Independent Verification

```bash
# 1. Clone the repository
git clone https://github.com/joesen88/UNIQUANT-Formal.git
cd UNIQUANT-Formal/lean4

# 2. Build and verify all 201 active proof modules with the Lean 4 kernel
lake build

# 3. Run the verified executable engine
lake exe uniquant-cli 529
```

---

## Repository Structure

* `lean4/UniquantProofs/Step01_*.lean` – `Step204_*.lean`: Die 40 kernel-verifizierten Lean-4-Beweismodule.
* `blueprint/index.html`: Interaktive visuelle Abhängigkeitsübersicht der Beweisarchitektur.
* `code/`: Differenzialtest- und Übersetzungsskripte (`differential_test.py`).
* `.github/workflows/`: Automatisierte Continuous Integration (CI), die jeden Commit mit `lake build` überprüft.

## Extended Multi-Physics, Coastal Hydraulics & Celestial Mechanics (`Steps 171–204`)

* **Discrete Boltzmann Contraction & Laminar Stability (`Steps 171, 181`):** Exact shear contraction (`1296/1512 = 6/7`) and aerodynamic subsonic Mach bound (`Ma <= 0.505`, `24 * |c * m| <= 7 * N`).
* **Global Tsunami Reciprocity, Power Law & Ocean Virial Equipartition (`Steps 172, 174–175, 194`):** Exact path reciprocity, `r^(-3/4)` transverse decay, Green's shoaling law (`A^4 * h = const`), `50/50` potential–kinetic virial equipartition, and `0` volume drift across `37` NOAA DART buoys (`7.6 min` RMS).
* **500,000-Year Rational Celestial Mechanics & Calendars (`Steps 173, 178–180, 196`):** Drift-free 19-pointer Berger planetary engine (`±1/2 q` zero crossings), Maya Calendar Round (`22,127,339,520 q`), Hebrew Molad (`1,549,236,392 / 45 q`), and Kepler's 3rd Law.
* **Thermodynamics, Acoustics, Maxwell Scattering & Quantum Walks (`Steps 182–190, 195`):** Discrete Fourier conduction (`-504 dT`), convective heat-exchanger maximum principle (`Pe <= 2`), Carnot work bound, D3Q27 speed of sound (`c_s^2 = 1/3`), impedance scattering energy conservation, Moens–Korteweg pulse waves, Hadamard quantum-walk unitarity, Tellegen network power conservation, and MHD Alfvén waves.
* **Coastal Storm Surge, Salt Wedge & Hydraulic Similarity (`Steps 191–193, 197–204`):** Coriolis zero-work orthogonality, geostrophic/Ekman balance, storm surge wind setup, surge barrier reflection, Elbe salt-wedge stratification, Chézy bed shear, Bernoulli–Venturi pressure drop, Archimedes buoyancy, and Froude/Reynolds similarity.
* **Reproducible Paper & Figures:** Full PDF manuscript (`paper/timeless_probabilistic_3d_theory.pdf`), publication figures (`paper/fig_uniquant_benchmarks.pdf`, `paper/fig_uniquant_tsunami_ocean.pdf`), and one-click verification (`./verify_all.sh`).
