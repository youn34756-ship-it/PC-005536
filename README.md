# Joint spectral-strength and operator-norm bounds for Rényi entanglement rates

Research note addressing [Physics Commons PC-5536](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5536), including the full three-parameter question beyond its registered Lean milestone.

**Analytic result.** Write `w = min(g,v)` and `K = min(d,g/w)` for positive caps `g,v` and integer `d >= 2`. The supremum of the absolute instantaneous entanglement rate, over all admissible Hermitian interactions, pure states and finite local ancillas, has the following asymptotically matching dependence (fixed Rényi index):

| Index | Rate |
|---|---|
| 1/2 <= alpha < 1 | Theta_alpha(w K^(1/alpha-1)) |
| alpha = 1 | Theta(w (1+log K)) |
| 1 < alpha < infinity | Theta_alpha(w K^(1-1/alpha)) |
| alpha = infinity (additional endpoint) | Theta(w K) |

In the official crossover `g = log d, v = 1`, the von Neumann rate is Theta(log log d), rather than the previously available O(log d). All logarithms are natural.

See [PROOF.md](PROOF.md) for a complete analytic derivation, explicit matching lower-bound Hamiltonians, and the rank-deficient endpoint arguments. The constants in the finite-index statement are allowed to depend on the fixed Rényi index. We do not claim sharp numerical prefactors except where explicitly shown.

## Status and reproduction

**2026-12-06: registered theorem passes the actual sandboxed Lean comparator.** The earlier structural mismatch in `entropyAlongEvolution` was resolved by elaborating the unchanged official definitions before the auxiliary development. The [successful standard comparator run 47608427133](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608427133) and its [independent repeat 47608458782](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608458782) both returned `Lean default kernel accepts the solution` and `Your solution is okay!`. The original Physics Commons Python wrapper has not issued its JSON verdict in this environment.

- The analytic proof is supplied for review; it has not yet undergone independent expert review.
- The complete registered theorem `PC005536.vonNeumann_crossover_sublogarithmic` **passes the standalone Lean 4.35.0 build and axiom audit** using the pinned Mathlib revision. [Successful CI run 47608455040](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608455040). The final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- The verified [submission/Solution.lean](submission/Solution.lean) has Git blob `a1d03daac931b29ff6fff797de2b383a856ce884` and SHA-256 `d1644d0393826fb2eb93a5d948fea4ddeb27a515728534aa21af8879f2273155`. The official statement and definitions match the uploaded challenge after removal of comments and whitespace folding, with normalized SHA-256 `7b339fb1bded6ba5b3b66e3161d24662fe08a4a24afcdb9fcb1688c105d434d7`; see `scripts/check_registered_source.py`.
- The Lean proof establishes the required uniform bound `4 sqrt(log d)`, hence the official `o(log d)` claim. The sharper analytic three-parameter theorem and lower bounds are not part of the registered Lean target and are not claimed to be formalized. Independent comparator attempts are documented in `check_output.txt`. The original Python wrapper's A/L4 verdict remains unavailable; no official acceptance is claimed.
- A numerical diagnostic of the lower-bound construction and random small-system derivative identities is supplied in `numerics/check.py` (Python 3, NumPy, SciPy). Run `python numerics/check.py`.
- The official gated task package is not redistributed here. Obtain it from the official dataset if you have access. See `lean/ROADMAP.md` for the formalization obligations.
- [check_output.txt](check_output.txt) records actual build and axiom-audit output; [trace/verification.md](trace/verification.md) links the redacted AI-assisted engineering record, commit history, and CI runs. The official Python wrapper's A/L4 verdict is not fabricated.
- `log.md` records the limited novelty search and verification status. Absence of search results is not a claim of absolute priority.

## Source

D. Kim et al., *Spectral Small-Incremental-Entangling: Breaking Quasi-Polynomial Complexity Barriers in Long-Range Interacting Systems*, [arXiv:2509.12014v2](https://arxiv.org/html/2509.12014v2), Section X, Problem 1; published as *Phys. Rev. X* **16**, 041035 (2026), [DOI:10.1103/8fcr-5tf4](https://doi.org/10.1103/8fcr-5tf4). This work poses the unification problem and gives the separate spectral and dimension-based bounds. The joint estimate below is a proposed analytic resolution of the asymptotic question, not a claim to have settled all open directions in that paper. 

The [additional comparator run with pinned Physlib 4a0b4acf65e13854b5c99a167749d295f849c958 and Mathlib](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608427139) also completed successfully under standard bubblewrap. The original platform's Python-wrapper JSON verdict is still pending.
