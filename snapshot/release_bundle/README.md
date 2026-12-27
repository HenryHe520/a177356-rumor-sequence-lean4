# Strict Half-Entropy and Sparse Reachability for the Binary Rumor Sequence (OEIS A177356)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25295580.svg)](https://doi.org/10.5281/zenodo.25295580)
[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1%20(Std%20only)-blue.svg)](verify/rebuild.log)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

- **Zenodo Preprint (DOI)**: [`10.5281/zenodo.25295580`](https://doi.org/10.5281/zenodo.25295580) ([https://zenodo.org/records/25295580](https://zenodo.org/records/25295580))
- **Hexagon Preprint**: [`hexagon:2612.02935`](https://hexagonmath.org/2612.02935v1) ([https://hexagonmath.org/2612.02935v1](https://hexagonmath.org/2612.02935v1))
- **Author**: Henry He (Beijing Institute of Technology) · ORCID [`0009-0002-4021-070X`](https://orcid.org/0009-0002-4021-070X)

This repository contains the Lean 4.33.1 formal verification bundle, reproducibility scripts, and companion mathematical preprints for the binary running-modulus ("rumor") sequence associated with OEIS A177356.

> **Status: Conjecture H1 remains open.** Conjecture H1 asserts that every valid orbit $z_{i+1} = 2z_i \bmod (u+i+1)$ ($1 \le x \le u$) eventually reaches zero. This release does **not** prove H1; it establishes machine-verified structural constraints, equivalence reductions, and arithmetic barriers characterizing any surviving orbit.

## Repository contents

- `paper/` — two complementary academic editions (both self-contained LaTeX sources and compiled PDFs):
  - `A177356_H1_preprint.pdf` / `.tex`: **Preprint + Lean 4 edition** (18 pages) — full mathematical proofs, literature context, formal verification architecture, and an appendix traceability matrix linking theorems to exact Lean 4 declarations.
  - `A177356_H1_natural_language_v2.pdf` / `.tex`: **Natural-language edition** (16 pages) — pure mathematical exposition readable independently of Lean identifiers.
- `lean/` — **52** self-contained Lean 4.33.1 source modules (zero Mathlib; standard library `Std` only), comprising **417** public theorems.
- `verify/` — self-contained clean-build and axiom-audit script (`rebuild.py`), together with its generated `Audit.lean`, `Audit.log`, and `rebuild.log`.
- `experiments/` — exact-integer and symbolic Python verification scripts (`verify_v2_examples.py`, `round7_backward.py`, `round12_experiments.py`, `round14_experiments.py`, `check.py`). These are finite diagnostics and consistency checks, not general proofs.
- `LICENSE`, `CITATION.cff`, `SHA256SUMS.txt` — MIT license, citation metadata, and SHA-256 checksums.

## One-command Lean 4 verification

Requirements: **Lean 4.33.1** (e.g., via `elan`) and **Python 3.9+**. No Mathlib dependency is required.

From the repository root, run:

```bash
python verify/rebuild.py
```

The script checks all 52 `lean/H1*.lean` files for forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`) and debug directives (`#check`, `#eval`, `#print`), compiles all 52 modules from scratch in a fresh temporary directory in topological dependency order (requiring exit code 0, zero compiler warnings, and empty stdout), generates `verify/Audit.lean`, verifies `#print axioms` on all **417** public theorems (requiring only subsets of `[propext, Classical.choice, Quot.sound]`), and writes `verify/Audit.log` and `verify/rebuild.log`. A passing run ends with `RESULT: PASS (52/52 clean modules, 0 warnings, 417/417 axiom checks)`.

To run the exact-arithmetic Python check of all numerical examples and tables in the paper:

```bash
python experiments/verify_v2_examples.py
```

## Main results and Lean module index

The table below summarizes the Lean-verified cores of the five theorem groups. Analytic extensions (real logarithms, Vitali covering, asymptotic limits, $Q>1$ entropy counts, the sharpened $43/171$ exponent, and the Hausdorff dimension $\dim_H(K_T)=1/3$) are proved by hand in the paper and marked explicitly in Appendix A of `A177356_H1_preprint.pdf`.

| Group | Lean-verified core | Primary Lean modules |
|---|---|---|
| **A. Periodic denominator obstruction & overlap bounds** | Squarefree periodic denominator divisibility (`periodic_denom_dvd`) and finite non-vanishing (`ew_ne_zero_squarefree`, `ew_ne_zero_one_third`); arbitrary-lag bound `universal_lag_bound`; sharp dyadic small-residue dichotomy `dyadic_small_residue_min`, `same_orbit_dyadic_unified`, and sharpness `approach_two`; base-3 extension `same_orbit_b3` | `H1Squarefree`, `H1SecondDiff`, `H1SmallResidue`, `H1Sharp`, `H1TripleLag` |
| **B. Strict half-entropy & universality** | Strict half-entropy `strict_square` ($P(v)^2 > 2^v$ for all $v \ge 1$) and equivalence `dies_iff_square` ($Q=1$); prescribed-history arbitrary-word universality `history_and_word` and `clear_word` | `H1Strict`, `H1Half`, `H1Universal`, `H1Excursion` (supporting trunk: `H1Complexity` → `H1Slope` → `H1Entropy` → `H1Spacing`) |
| **C. Local empirical entropy & prediction** | Finite-integer intercept uniqueness `same_I`, denominator bound `denominator_bound`, selective counting `selected`, and peak/pricing bounds `peak_bound`, `local_bound`, `mark_bound` ($Q=1$); auxiliary exact rounding and binary-cost toolkit | `H1Grid`, `H1Bands`, `H1Prices`; auxiliary chain `H1Rounding` → `H1Distinct` → `H1Cutoff` → `H1BinaryCost` |
| **D. 2-adic missing-level density & reductions** | Flat subset-sum divisibility `flat_dvd`, linear missing-level bound `loss` ($128d \ge 43k-512$), explicit support bound `support_quarter` ($B\,D(S,h) \le 2\cdot 2^h$ for $2^{25}B^4 \le h$), terminal-layer injectivity `key_injective_mod`, folding characterization `H1Fold`, observation reduction `H1Observe.theorem_8_2`, and fixed-cohort extinction equivalence `H1Observe.section_10_1` | `H1Missing`, `H1WeightLoss`, `H1Branch`, `H1Potential`, `H1Quarter`, `H1Support`, `H1LayerPack`, `H1Observe`, `H1Fold`, `H1SmallHit`, `H1Synthesis`, `H1UnitChain` |
| **E. Arithmetic, coset & Cantor barriers** | Non-coalescing 6-periodic rational pairs in $\mathbb{Z}+32/49$ (`non_coalescing_coset_49`) and $\mathbb{Z}+26/27$ (`positive_and_non_coalescing_27`); non-vanishing on the $1/3$-orbit (`ew_ne_zero_one_third`); integer exclusion from $K_T$ via `H1Strict.strict_square` | `H1CoalesceCounterexample`, `H1Coalesce27`, `H1Squarefree`, `H1Strict` |

## Integrity, licensing, and citation

`SHA256SUMS.txt` records SHA-256 checksums for all files in `lean/`, `verify/rebuild.py`, `experiments/`, and `paper/`. This repository is released under the MIT License (`LICENSE`); citation metadata is provided in `CITATION.cff`.

## AI-assisted research provenance

This project is a human-directed, AI-assisted mathematical research effort. Henry He directed the research program, reviewed all mathematical arguments, and approved this release. Large language model agents assisted with proof exploration, literature checking, auxiliary Python diagnostics, Lean 4 formalization, and verification tooling. All formal claims rest solely on Lean 4.33.1's kernel verification (`verify/rebuild.py` and `verify/Audit.log`), and all analytic arguments are presented in complete human-checkable form in `paper/`.
