# Redacted AI-assisted verification record

Human-directed work with ChatGPT (GPT-6.2), Lean 4.35.0, Mathlib, Python, and GitHub Actions.

This is a redacted engineering trace and selected actual tool outputs, together with the public commit history and CI transcripts. It is not a full raw chat-session export. The original gated task archive, private chat content, and credentials are not included.

## Public development history

- [Commits](https://github.com/youn34756-ship-it/PC-005536/commits/main/).
- [Actions](https://github.com/youn34756-ship-it/PC-005536/actions).
- [Initial scalar and complex-strip lemmas, successful run](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47564722899).
- [Finite compression and ancillary identity extension development](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47565266085).
- [Matrix entropy derivative development](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47566118932).
- [Matrix exponential evolution and physical compression development](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47566560746).
- [Complete target first assembled; earlier failed build](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47566683788).
- [Final local errors identified, prior build](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47567072609).
- [Final complete Lean build, independent Solution.lean compilation, and axiom audit](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47567186028).

## Final proof artifact

The successful proof commit is `7e02fbaa6d68ccee7fdb5328cfe1dd9dca1337ee`. Git blob `39fd7ac0fa1519985dc416bfd8138fdf3e4479ad` is identical to the stored `submission/Solution.lean` (commit `40df0b264b3e19327fb6e711bc20517eef20c332`).

Actual terminal output from successful CI job 145821505393:
```
'PC005536Research.gramEntropy_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC005536Research.ampEvolve_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC005536Research.compressed_spectral_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC005536Research.gramRate_compressed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC005536Research.jointEntropyRateBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC005536.vonNeumann_crossover_sublogarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
Local build and final theorem axiom audit passed; official comparator not run.
```

The proof has no extra axioms or placeholders. The original challenge's normalized source SHA-256 was recomputed from the supplied task archive and is `7b339fb1bded6ba5b3b66e3161d24662fe08a4a24afcdb9fcb1688c105d434d7`. The reconstructed challenge from the public proof has the same hash, using comment removal and whitespace folding. No gated archive is redistributed.

## Independent comparator attempt, 2026-12-06

- The original task Python wrapper requires `/opt/lean-env`; the local environment lacks it, Docker, and network DNS for GitHub.
- In commit `4293dc1a681499aa24b1073c5bc75927e192c5fc` a sandboxed CI workflow was created with the publicly pinned Physlib and Mathlib revisions. [Run 47608013925](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608013925).
- In commit `5a63d908be7a507a6a48179e2ec2bc05fe0e7a2f` a second independent standard sandboxed comparator workflow was created for the exact same registered target against its pinned Mathlib imports. [Run 47608062713](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608062713).
- The actual verification results are recorded in [check_output.txt](../check_output.txt). No unobserved verdict is asserted.

## Novelty search

The official issues were queried for PC-5536, PC-005536 and Spectral Small-Incremental; no matching issues were returned at the time of the search. The catalogue still lists the problem as open. The source paper [arXiv:2509.12014v2](https://arxiv.org/html/2509.12014v2) and its [published record](https://doi.org/10.1103/8fcr-5tf4) were opened. The absence of search results is not a guarantee of priority.

## Successful final comparator runs

The structural comparison failure in the earlier candidate was repaired by elaborating the unchanged registered definitions first. The current proof is commit bbe5fef24b5f5a96a795fdf1679325a8f0a3cd95 and blob a1d03daac931b29ff6fff797de2b383a856ce884. Actual results:
- [Local build and audit 47608455040](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608455040): success.
- [Standard comparator 47608427133](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608427133): success.
- [Independent repeat 47608458782](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608458782): success.
- [Pinned Physlib and Mathlib comparator 47608427139](https://github.com/youn34756-ship-it/PC-005536/actions/runs/47608427139): success.

All successful comparator outputs include:

```text
Lean default kernel accepts the solution
Your solution is okay!
```

The official task Python wrapper's A/L4 verdict remains unavailable; the actual comparator transcripts are recorded, not a simulated JSON verdict.
