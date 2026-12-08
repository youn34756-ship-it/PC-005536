# PC-5536 manuscript — expanded working draft (2026-12-08)

**Universal Crossover and Optimal Bounds on Quantum Entanglement Rates**

English extended research manuscript for author and expert review. It retains the existing core proof and adds the full ground-state, thermal, and disordered long-range results. No journal submission or expert-reviewed publication is claimed.

- `main.tex`: extended REVTeX manuscript, including the joint uniform rate, exact crossover, and dynamical and ground-state applications.
- `supplement.tex`: previous detailed analytical proofs of the original joint-rate and crossover theorems.
- `dynamical_applications.tex`: product-state realization, ideal controlled Bell-pair preparation and crossover truncation envelope.
- `ground_state.tex`: joint-resource logarithmic generalized area law, explicit Schmidt-tail bound, proof by exact Gaussian filtering and spin-dressed fermion star saturation model.
- `verify_ground.py`: reproducible full-Fock-space sparse diagonalization and analytic plot; depends on NumPy, SciPy and Matplotlib.
- `ground_check.csv`: numerical check output (m=1,...,5; J=0.5, Delta0=1).
- `thermal_state.tex`: joint-resource reflected entropy and Schmidt-tail theorem, exact thermal model, random long-range Gaussian Ising fixed-cut thermal area law and polynomial fixed-time real-time MPS representation.
- `verify_thermal.py` and `thermal_check.csv`: numerical QBP derivative and thermal spectrum checks.
- `thermal_audit.md`: internal proof audit and precise scope.
- `submission-notes.md`: earlier editorial justification and checklist (not updated to reflect the new area law).

## Build

Run from this directory using TeX Live with REVTeX 4.2, amsmath, amssymb and hyperref:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error supplement.tex
python verify_ground.py
python verify_thermal.py
```

The main source includes the new analytical proof directly and uses an unrestricted preprint-length layout. The numerical script generates a PDF plot and CSV; neither is required to compile the manuscript. The original submission and Lean proof files are unchanged.

## Verification and scope

The official Lean target `PC005536.vonNeumann_crossover_sublogarithmic` was accepted by Physics Commons (issue [#261](https://github.com/OpenRSI-Foundation/physics-commons/issues/261), A/L4, score 1, Machine-verified; checked commit `d9a18cf167a6`). The full joint-rate theorem, crossover, ground-state and thermal theorems, random-chain corollaries and applications are analytical extensions and not independently Lean-verified or expert-reviewed. The logarithmic area law requires a gapped boundary-adiabatic path with uniformly controlled cross-cut operator norm, path derivatives and initial min-entropy. Its scaling in spectral-to-operator-norm ratio is attained by the explicit model at fixed gap and norm; optimal gap dependence is not claimed. The original PRX general linear area-law conjecture remains outside the proved scope. The thermal theorem requires no gap or geometric locality. For independent centered Gaussian long-range Ising couplings with eta>3/2, the fixed-cut thermal entropy bound is disorder averaged, and the full-chain real-time MPS guarantee holds at fixed time with high disorder probability. The full-chain thermal rank bound established here is quasipolynomial, not polynomial. The Schmidt-rank and MPS results concern existence of approximations, not an algorithmic runtime. The numerical checks are not proof of the general theorem. No experimental data are used.

The AI-use disclosure records substantive assistance; the contributor must independently check the expanded results and confirm author details and disclosures before journal submission.
