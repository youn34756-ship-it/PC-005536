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

**2026-12-06 comparator update:** Independent comparator runs rejected the earlier locally compiling version because the elaborated `entropyAlongEvolution` declaration was not structurally identical to the registered reference. The registered source fingerprint did match. The current candidate (blob `a1d03daac931b29ff6fff797de2b383a856ce884`) elaborates the official definitions before the auxiliary development; the original statements and proof mathematics are unchanged. It is under re-verification. No comparator acceptance is claimed until the new run succeeds.

- The analytic proof is supplied for review; it has not yet undergone independent expert review.
- The complete registered theorem `PC005536.vonNeumann_crossover_sublogarithmic` **passes the standalone Lean 4.35.0 build and axiom audit** using the pinned Mathlib revision. [Successful CI run 47567186028](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47567186028). The final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- The earlier independently compiled proof had Git blob `39fd7ac0fa1519985dc416bfd8138fdf3e4479ad`; it is preserved in commit `7e02fbaa6d68ccee7fdb5328cfe1dd9dca1337ee`. The current [submission/Solution.lean](submission/Solution.lean) is the reordered candidate. The official statement and definitions match the uploaded challenge after removal of comments and whitespace folding, with normalized SHA-256 `7b339fb1bded6ba5b3b66e3161d24662fe08a4a24afcdb9fcb1688c105d434d7`; see `scripts/check_registered_source.py`.
- The Lean proof establishes the required uniform bound `4 sqrt(log d)`, hence the official `o(log d)` claim. The sharper analytic three-parameter theorem and lower bounds are not part of the registered Lean target and are not claimed to be formalized. Independent comparator attempts are documented in `check_output.txt`. The original Python wrapper's A/L4 verdict remains unavailable; no official acceptance is claimed.
- A numerical diagnostic of the lower-bound construction and random small-system derivative identities is supplied in `numerics/check.py` (Python 3, NumPy, SciPy). Run `python numerics/check.py`.
- The official gated task package is not redistributed here. Obtain it from the official dataset if you have access. See `lean/ROADMAP.md` for the formalization obligations.
- [check_output.txt](check_output.txt) records actual build and axiom-audit output; [trace/verification.md](trace/verification.md) links the redacted AI-assisted engineering record, commit history, and CI runs. The official Python wrapper's A/L4 verdict is not fabricated.
- `log.md` records the limited novelty search and verification status. Absence of search results is not a claim of absolute priority.

## Source

D. Kim et al., *Spectral Small-Incremental-Entangling: Breaking Quasi-Polynomial Complexity Barriers in Long-Range Interacting Systems*, [arXiv:2509.12014v2](https://arxiv.org/html/2509.12014v2), Section X, Problem 1; published as *Phys. Rev. X* **16**, 041035 (2026), [DOI:10.1103/8fcr-5tf4](https://doi.org/10.1103/8fcr-5tf4). This work poses the unification problem and gives the separate spectral and dimension-based bounds. The joint estimate below is a proposed analytic resolution of the asymptotic question, not a claim to have settled all open directions in that paper.