# PC-5536 manuscript — working draft (2026-12-08)

**Universal Crossover and Optimal Bounds on Quantum Entanglement Rates**

This folder contains an English PRL-style Letter and a standalone Supplemental Material file. It is a working research manuscript for the human author's review, not a journal submission or a claim of expert-reviewed publication.

- `main.tex`: REVTeX 4.2 Letter, including the uniform joint rate, the exact crossover, flagged-swap and Clifford constructions, and MPS approximation.
- `supplement.tex`: detailed analytical proofs, derivative regularity, endpoints, uniformity and the sharp limit.
- `submission-notes.md`: proposed editorial justification and pre-submission checklist.

## Build

Use a TeX Live installation with REVTeX 4.2, amsmath, amssymb, and hyperref. From this directory:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error supplement.tex
```

References are embedded in the TeX source; no external BibTeX file or images are required. No synthetic or experimental data are used. Compilation and visual inspection must be completed before submission.

## Verification status

The official Lean target `PC005536.vonNeumann_crossover_sublogarithmic` was accepted by Physics Commons (issue [#261](https://github.com/OpenRSI-Foundation/physics-commons/issues/261), A/L4, score 1, Machine-verified). The checked commit is `d9a18cf167a6`. The original checker files and proof note are unchanged. The stronger statements in this manuscript are analytical extensions, including the index-uniform constants and exact crossover. They are not independently Lean-verified or expert-reviewed. The manuscript does not claim exact optimal constants at all fixed indices or an efficient classical simulation algorithm.

The AI-use disclosure records substantive assistance; the contributor must independently check the expanded results and confirm author details and disclosures before submission.
