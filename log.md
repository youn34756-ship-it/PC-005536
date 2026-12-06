# Work log and verification record

## 2026-12-06

- Inspected the supplied PC-005536 archive: original task, formal `Challenge.lean`, pinned project/toolchain, and official comparator script. The formal target covers only the von Neumann normalized crossover, not the entire Rényi question.
- Re-derived the Schmidt compression and independent dimension cap `G=min(g,dv)`, checking all local ancillary dimensions. Established the analytic strip estimate and Cauchy derivative estimate.
- Replaced informal differentiability of spectral branches with a finite Hermite polynomial interpolation proof, controlling initially zero eigenvalues by a quadratic bound from the min-max principle.
- Explicitly verified the flag-swap interaction norm, spectral strength including arbitrary local ancillary inputs, support dimension and entropy spectrum. Used the exact 2-dimensional invariant subspace evolution for the lower bounds. Added one-sided norm derivatives at alpha=1/2 and infinity, and a separate nonvanishing lower bound for bounded K.
- Checked the original paper at https://arxiv.org/html/2509.12014v2 (Section X first problem, Sections III and V). Searched web/arXiv/Zenodo/GitHub for PC-5536/PC-005536 and joint spectral-strength entangling-rate/interpolation/log-log terms; no directly matching resolution was surfaced in the results reviewed. A systematic citation-network and expert priority audit remains incomplete; no guarantee of priority is made.
- Ran `OPENBLAS_NUM_THREADS=1 python numerics/check.py` successfully:
  - Flagged swap: 50 rate checks; maximum absolute finite-difference error 6.5e-05.
  - Random Hermitian interactions: 180 derivative checks; maximum error 3.89e-09.
  - All diagnostics passed. These are numerical checks, not proof of a universal claim.
- GitHub connector confirmed account `youn34756-ship-it`; no dedicated PC-005536 repository was listed. The connector has file-write but not repository-creation capability. No unrelated repository was modified and no official issue was filed.
- Lean/Lake/Elan and `/opt/lean-env` were not installed; a direct HTTPS availability probe for GitHub failed with DNS resolution error. No formal proof completion or axiom audit is asserted. See `lean/ROADMAP.md`.

Official environment probe (a minimal import-only file, not a solution):
{"valid": false, "level": null, "milestone": null, "score": null, "message": "Lean environment not found at /opt/lean-env"}

- The dedicated public repository PC-005536 has now been created. Original research materials are being committed; the gated task package is not redistributed. The official theorem remains unverified.

## Formalization completed on 2026-12-06

- [CI 47567186028](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47567186028) successfully built the full 1,897-line Lean development and separately compiled the submission file using Lean 4.35.0 and the pinned Mathlib commit. The registered target `PC005536.vonNeumann_crossover_sublogarithmic` depends exactly on `propext, Classical.choice, Quot.sound`.
- The committed `submission/Solution.lean` has the identical Git blob `39fd7ac0fa1519985dc416bfd8138fdf3e4479ad`. No proof placeholders or additional axioms are present.
- Reopened the original supplied task archive; recomputed the normalized Challenge.lean SHA-256: `7b339fb1bded6ba5b3b66e3161d24662fe08a4a24afcdb9fcb1688c105d434d7`. It matches the registered statement and definitions extracted from the public proof.
- The official statement is proved via the explicit bound `4 sqrt(log d)`, sufficient for its uniform `o(log d)` conclusion. The sharper written result and lower bounds are outside the Lean scope.
- Independent sandboxed comparator workflows were launched at [47608013925](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608013925) (pinned Physlib and Mathlib) and [47608062713](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608062713) (same pinned Mathlib imports). These use a fingerprint-checked reference statement reconstructed at runtime, not a redistribution of the gated archive. The original official Python wrapper is not available in its required local environment.
- Rechecked the official issue list for both PC identifiers and source-paper title; no competing submission was surfaced. The latest official founding catalogue still lists the problem as open. See the actual results in `check_output.txt` and the selected redacted engineering trace at `trace/verification.md`.

## Final comparator verification, 2026-12-06

The old source fingerprint matched, but the comparator rejected the elaborated entropyAlongEvolution definition. The official definitions were moved ahead of the auxiliary development, with no changes to their text or the theorem proof. The final submission blob is a1d03daac931b29ff6fff797de2b383a856ce884, SHA-256 d1644d0393826fb2eb93a5d948fea4ddeb27a515728534aa21af8879f2273155. The local build (47608455040), standard sandboxed comparator (47608427133 and 47608458782), and pinned Physlib/Mathlib sandboxed comparator (47608427139) all succeeded. The actual transcript is in check_output.txt. All comparator runs were of the exact registered target with the three allowed axioms. No official platform A/L4 JSON is invented.
