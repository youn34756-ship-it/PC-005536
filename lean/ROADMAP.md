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

## 2026-12-06: actual CI progress

Lean 4.35.0 is installed by GitHub Actions; Mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679 and its public dependencies are
locked. The first failed workflow was a missing Lake manifest, not
a rejection of a mathematical statement.

- Successful workflow [47564575545](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47564575545):
  scalarCrossover, build successful, permitted axiom set only.
- Successful workflow [47564722899](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47564722899):
  scalarCrossover, halfStripDerivative, sqrtCrossover, build successful,
  each printed exactly propext, Classical.choice, Quot.sound.
- Workflow [47565266085](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47565266085)
  failed in the ancillary block operator-norm lemma. Its actual elaboration
  log nevertheless reports only the three permitted axioms for
  finiteCompressionDerivative, orthonormalColumns_norm_le_one,
  compress_norm_le_one, hermitian_row_bound_of_col,
  quadratic_form_norm_le_one, and blockLift_mulVec. This is not a successful
  full-library build. The blockLift_norm_le error was addressed in a
  subsequent commit and the subsequent build result must be checked.

The newly written SchmidtBridge and EntropyRateBridge sections are
unverified until their own build logs succeed. The chosen official-proof
route uses the fixed half-radius bound 4 sqrt(log d), sufficient for
the required o(log d) milestone. The sharper published research-note
proof is unchanged.

Still required: construct and normalize the full positive-Schmidt
subtype from the official amplitude matrix; derive the product-overlap
columns directly from SpectralStrengthLE; prove the derivative formula
for the actual entropyAlongEvolution including rank-deficient states;
assemble the exact official theorem in submission/Solution.lean; run
the official comparator and audit its axiom dependency. No official
milestone or submission is claimed.
