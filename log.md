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
