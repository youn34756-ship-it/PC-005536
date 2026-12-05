# Lean verification status and remaining work

The registered target is `PC005536.vonNeumann_crossover_sublogarithmic` in the official `Challenge.lean`, for all finite local ancillas and normalized amplitude matrices. The target asserts existence of the right entropy derivative and its epsilon-log(d) bound. Do not change the official definitions or weaken the target.

The independent auxiliary file `ScalarCrossover.lean` drafts the last purely real inequality, with no placeholder proof or custom axiom. It has not been compiled. It is not a replacement for `Solution.lean`.

The mathematical derivation in PROOF.md suggests these formalization obligations:

1. Finite-dimensional Schmidt decomposition of the amplitude matrix, eigenvalues of A A^dagger, singular values, nuclear norm bound against diagonal overlaps, and the operator norm of the identity extension.
2. Compress the extended Hermitian interaction to the Schmidt-diagonal subspace; prove the row and column absolute sums at most `log d` using the exact `SpectralStrengthLE` predicate, then the Euclidean operator norm at most 1.
3. Prove the entropy derivative in the official `HasDerivWithinAt` sense, including zero and repeated reduced eigenvalues. The Hermite-polynomial argument in PROOF.md avoids assuming differentiable eigenvectors. It still requires Hermitian min-max/eigenvalue perturbation lemmas or suitable equivalent formal arguments.
4. Formalize the finite exponential sum F and strip bounds. The pinned Mathlib source contains `Complex.HadamardThreeLines.norm_le_interpStrip_of_mem_verticalClosedStrip` in `Mathlib/Analysis/Complex/Hadamard.lean`. Combine with Cauchy estimate and F'(0) identity to get `2 * exp 1 * (1 + log (log d))`.
5. Prove the scalar lemma; combine with 1--4 to discharge the complete quantified target. Copy the exact official definitions into Solution.lean as required by the comparator, not an import of the challenge module. No target or definition changes.
6. Compile using Lean 4.35.0 with the official pinned Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and original package environment. Run `#print axioms PC005536.vonNeumann_crossover_sublogarithmic` and the unchanged `tests/verifier/check.py` against the completed submission. Accept only a genuine comparator pass with the permitted standard axioms.

The local environment has neither Lean/Lake nor the required `/opt/lean-env`; network access to GitHub for installation also failed. A probe of the unchanged official verifier reported the missing environment (see log.md). Consequently no actual Lean build, axiom audit, or official acceptance has taken place. The gated official problem files are not included in this public-ready research package.