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

- The analytic proof is supplied for review; it has not yet undergone independent expert review.
- The formal PC milestone, `PC005536.vonNeumann_crossover_sublogarithmic`, has **not** been kernel-checked or accepted by the official comparator. `lean/ScalarCrossover.lean` is an auxiliary arithmetic lemma draft, not a proof of the milestone. No official verdict is claimed.
- A numerical diagnostic of the lower-bound construction and random small-system derivative identities is supplied in `numerics/check.py` (Python 3, NumPy, SciPy). Run `python numerics/check.py`.
- The official gated task package is not redistributed here. Obtain it from the official dataset if you have access. See `lean/ROADMAP.md` for the formalization obligations.
- `log.md` records the limited novelty search and verification status. Absence of search results is not a claim of absolute priority.

## Source

D. Kim et al., *Spectral Small-Incremental-Entangling: Breaking Quasi-Polynomial Complexity Barriers in Long-Range Interacting Systems*, [arXiv:2509.12014v2](https://arxiv.org/html/2509.12014v2), Section X, Problem 1; published as *Phys. Rev. X* **16**, 041035 (2026), [DOI:10.1103/8fcr-5tf4](https://doi.org/10.1103/8fcr-5tf4). This work poses the unification problem and gives the separate spectral and dimension-based bounds. The joint estimate below is a proposed analytic resolution of the asymptotic question, not a claim to have settled all open directions in that paper.