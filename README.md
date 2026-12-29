# Quantitative Stability of the Reuleaux Triangle among Constant-Width Bodies

- **Author:** Zhide Duan (Tongji University, Shanghai, China)
- **ORCID:** [0009-0001-4324-4422](https://orcid.org/0009-0001-4324-4422)
- **Contact:** `2252878@tongji.edu.cn`

---

## Overview

This repository provides the manuscript, LaTeX source, figures, Python numerical diagnostics, **complete Lean 4.36.0 / Mathlib formalization**, and independent read-only audit records for *Quantitative Stability of the Reuleaux Triangle among Constant-Width Bodies*.

- **Formalization coverage:** 126 Lean 4 modules, 2,222 declarations (1,814 theorems), 0 `sorry`, 0 custom axioms (axiom union `[propext, Classical.choice, Quot.sound]`), covering all **9/9** numbered results (Theorem 1.1, Lemma 2.1, Theorem 3.1, Lemma 4.1, Lemma 4.2, Lemma 5.1, Theorem 5.2, Corollary 5.3, Proposition 7.1) with no mathematical discrepancies found in independent read-only audit (`lean4/ASTRA_FAITHFULNESS_AUDIT.md`).

## Repository Layout

- `paper/` — Compiled PDF (`reuleaux_manuscript.pdf`, 20 pages), LaTeX source (`reuleaux_manuscript.tex`), vector figures (`figures/`), and manuscript referee report (`review_astra.md`).
- `lean4/` — Complete Lean 4 formalization (`Formalization/ReuleauxStability/`), audit files (`Audit/`), `lean-toolchain`, `lakefile.toml`, `LEAN_PROOFS.md`, and `ASTRA_FAITHFULNESS_AUDIT.md`.
- `supplement/` — Floating-point verification and figure scripts (`check.py`, `figures.py`, `geometry.py`, `README.md`).

## AI Disclosure

The author proposed the research direction, read and reviewed the manuscript, and takes responsibility for its public presentation and faithful disclosure. AI systems autonomously carried out the mathematical proofs, computational verification, code and figure generation, complete Lean 4 formalization, independent read-only reviews, English exposition, and LaTeX/PDF typesetting. All formal proofs, verification scripts, and audit records are openly archived for independent machine verification. This preprint has not undergone external human peer review.

## License

Code and Lean 4 formalization files are released under the **MIT License** (see `LICENSE`).
