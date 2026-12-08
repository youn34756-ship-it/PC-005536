# Thermal extension: internal technical audit (2026-12-08)

## Checks completed
- Induced Schatten q norms of the interaction, arbitrary local ancillary extensions, and total transpose: rank-one decomposition and complex interpolation.
- Propagator estimate: local interaction picture, Gronwall, interpolation with the unitary Hilbert-space isometry. Independent of the exact crossover proof.
- QBP at inverse temperature beta/2, not beta; square-root Gibbs normalization via partition function derivative; positive kernel's exponential moment converges at selected s.
- Schmidt-tail inequality and von Neumann reflected-entropy monotonicity in the Renyi index.
- Exact Clifford thermal spectrum and logarithmic sharpness at fixed beta v; no claim of optimal beta dependence.
- Random Gaussian Ising shell count, Gaussian maximum, operator Schmidt rank and summability for eta>3/2.
- Gaussian Lipschitz moment bound and sum over cuts for real-time MPS existence. Fixed-cut thermal and full-chain thermal statements separated; full-chain thermal bound is quasipolynomial, not polynomial.
- Numerical checks: 32 QBP Frechet-derivative cases (maximum relative residual 7.822750701658482e-15) and 16 exact thermal spectra (maximum absolute entropy error 6.661338147750939e-16). See verify_thermal.py and thermal_check.csv.

## Scope and literature
The QBP identity is established in Hastings (2007) and Capel et al. (2025); canonical purification and reflected entropy are Dutta and Faulkner (2021). The thermal mutual information area law is known (Wolf et al. 2008). Kim et al., PRX 16, 041035 (2026), identify the imaginary-time difficulty and derive thermal MPS approximation by a different operator-approximation method. Rademaker and Abanin, PRL 125, 260405 (2020), supply model context, not the theorem claimed here. This is an internal audit, not an exhaustive novelty search or peer review. The random result assumes the stated independent zero-mean Gaussian couplings, fixed finite time or temperature, and open chain. No general necessary decay threshold, efficient construction algorithm, or journal acceptance is established.

Only the original registered special case has official Lean verification. These extensions are not formally verified.
