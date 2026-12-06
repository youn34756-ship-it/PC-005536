# Lean verification status

## Registered theorem verified by the actual comparator

The exact registered theorem `PC005536.vonNeumann_crossover_sublogarithmic` is proved in [submission/Solution.lean](../submission/Solution.lean). The development file is identical.

- [Standalone build and final axiom audit, run 47608455040](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608455040): success.
- [Standard sandboxed comparator, run 47608427133](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608427133): success.
- [Independent repeat, run 47608458782](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608458782): success.

The comparator used Lean 4.35.0 and the exact pinned Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The reference statement was reconstructed from the original definitions in the solution and compared to the normalized fingerprint obtained directly from the supplied official archive. All original definitions and theorem statement were retained. The comparator checked the declarations, the kernel replay, and permitted axioms, with the sandbox enabled.

```text
'PC005536.vonNeumann_crossover_sublogarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
Lean default kernel accepts the solution
Your solution is okay!
```

Verified submission Git blob: `a1d03daac931b29ff6fff797de2b383a856ce884`.

SHA-256: `d1644d0393826fb2eb93a5d948fea4ddeb27a515728534aa21af8879f2273155`.

Normalized original Challenge.lean SHA-256: `7b339fb1bded6ba5b3b66e3161d24662fe08a4a24afcdb9fcb1688c105d434d7`.

The formal proof establishes the explicit uniform bound `4 sqrt(log d)`. The full analytic Rényi theorem and matching lower bounds are outside the registered formal target and are not claimed to be Lean-verified.

The original task Python wrapper requires its prescribed /opt/lean-env installation. Its A/L4 JSON verdict remains unavailable here; the actual comparator output is in [check_output.txt](../check_output.txt). No platform acceptance is claimed before the official review.

## Debugging history

The earlier locally compiling proof was rejected by the structural comparator for the elaborated `entropyAlongEvolution` declaration. Moving the unchanged official definitions before the auxiliary development resolved that rejection, and the new file was recompiled and independently accepted.

<details><summary>Earlier stages (historical)</summary>

# Lean verification status

## Complete local formalization of the registered target

The exact registered theorem `PC005536.vonNeumann_crossover_sublogarithmic` is proved in [submission/Solution.lean](../submission/Solution.lean). The source development file is `ScalarCrossover.lean`.

The successful [GitHub Actions run 47567186028](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47567186028) used Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both `lake build ScalarCrossover` and independent compilation of the standalone `submission/Solution.lean` succeeded. The final axiom audit reports exactly:

```text
'PC005536.vonNeumann_crossover_sublogarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The submitted source is identical to the successfully checked blob `39fd7ac0fa1519985dc416bfd8138fdf3e4479ad`. The source fingerprint for the official definitions and statement also matches the uploaded challenge: `7b339fb1bded6ba5b3b66e3161d24662fe08a4a24afcdb9fcb1688c105d434d7`. Reproduce this source check with `python scripts/check_registered_source.py submission/Solution.lean`.

The proof includes arbitrary finite ancillas, Schmidt decomposition and diagonal overlaps, compression bounds, the rank-deficient entropy derivative, exact matrix exponential evolution and normalization, strip interpolation and the explicit uniform `4 sqrt(log d)` bound. No proof placeholders or extra axioms remain.

## Remaining acceptance step

The original verifier's `lake comparator` in the official Physlib/bubblewrap environment has not been run. The local environment lacks `/opt/lean-env`. The local Lean pass is not a claim of an official A/L4 result. Use the original, unchanged task verifier with `submission/Solution.lean`. The full analytic Rényi theorem and matching lower bounds in PROOF.md go beyond the registered formal target and have not been formalized.

## Development history

<details><summary>Earlier incomplete CI attempts</summary>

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


</details>


</details>
