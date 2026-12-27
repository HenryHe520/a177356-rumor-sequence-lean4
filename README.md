# The binary rumor sequence and OEIS A177356

**Henry He** · Beijing Institute of Technology · [ORCID 0009-0002-4021-070X](https://orcid.org/0009-0002-4021-070X)

For integers $1\leq r\leq t$, set $z_t=r$ and take $z_m=2z_{m-1}\bmod m$ for $m>t$. Does every such orbit reach zero? **The general conjecture H1 remains open.** The unit starts give the waiting times of [OEIS A177356](https://oeis.org/A177356).

## Preprints and citations

Cite each paper using its own DOI. [BibTeX entries for all five papers](preprints/references.bib) are available together.

| Preprint | Zenodo DOI | Files | Archive notes |
|---|---|---|---|
| Strict half-entropy and sparse reachability for the binary rumor sequence (OEIS A177356) | [10.5281/zenodo.25295580](https://doi.org/10.5281/zenodo.25295580) | [PDF, 18 pp.](paper/A177356_H1_preprint.pdf) · [TeX](paper/A177356_H1_preprint.tex) | [Original release](https://github.com/HenryHe520/a177356-rumor-sequence-lean4/releases/tag/v1.0.0) |
| **01** · Boundary returns and dyadic expansions for the binary rumor sequence | [10.5281/zenodo.25673766](https://doi.org/10.5281/zenodo.25673766) | [PDF, 7 pp.](preprints/01-boundary/01-boundary-v1.pdf) · [TeX](preprints/01-boundary/main.tex) | G552, G557 |
| **02** · Reverse multiplicity and one-sided prediction for the binary rumor sequence | [10.5281/zenodo.25674066](https://doi.org/10.5281/zenodo.25674066) | [PDF, 7 pp.](preprints/02-history/02-history-v1.pdf) · [TeX](preprints/02-history/main.tex) | G558 |
| **03** · Fast first zeros on rational lines in the binary rumor sequence | [10.5281/zenodo.25674064](https://doi.org/10.5281/zenodo.25674064) | [PDF, 7 pp.](preprints/03-rays/03-rays-v1.pdf) · [TeX](preprints/03-rays/main.tex) | G035, G025 |
| **04** · First zeros of binary rumor sequences through initial layer 274,877,906,925 | [10.5281/zenodo.25674062](https://doi.org/10.5281/zenodo.25674062) | [PDF, 6 pp.](preprints/04-finite/04-finite-v1.pdf) · [TeX](preprints/04-finite/main.tex) · [checker](preprints/04-finite/check_finite.py) | G043, G041, G066, G032 |

For the Lean proofs, code and research archive, cite [release v2.0.0](https://github.com/HenryHe520/a177356-rumor-sequence-lean4/releases/tag/v2.0.0) using **Cite this repository** or [CITATION.cff](CITATION.cff).

[Reproduction guide](preprints/README.md) · [Research archive / 中文总目录](snapshot/总整理_20261227/README.md) · [Lean catalogue](snapshot/总整理_20261227/04_Lean总目.md) · [File manifest](snapshot/总整理_20261227/资料表/全部文件.tsv)

* **Boundary and prediction.** Paper 01 isolates two requirements for termination. Paper 02 proves that, in a logarithmic number of steps, a full cohort still has nearly as many distinct endpoints on a logarithmic scale. A bound on multiplicity alone cannot certify that the last positive state disappears.
* **Short words and full cohorts.** Paper 03 classifies fast first zeros on non-dyadic rational lines. Its Corollary 5.3 turns any verified interval of starting layers into families of terminating examples. Paper 04 reports the finite maximum over all starts through layer 274,877,906,925. The maximum absolute first-zero layer is 2,071,605,984,630, attained at $(274877906891,1)$. Additional isolated starts have separate records.

## The research snapshot

The [snapshot](snapshot/) contains 40 rounds of project reports, 564 subsequent research notes in 20 subject groups, source files, verification logs, numerical records, eight historical archives and the two paused calculations. The Chinese-language catalogue is also available as a [single offline HTML reader](snapshot/总整理_20261227/全库检索.html). Download the repository and open the reader locally in a current browser. The raw files supply large data and binaries.

The active proof inventory contains 121 Lean sources with 926 public and 296 private named theorems across development and release versions. The 52-module original release is a subset. The [archived audit](snapshot/总整理_20261227/核查/交付核对.md) covers 172 distinct build units including historical dependency versions. Counts refer to declarations and can include alternative proofs. Working notes include conjectural, corrected and superseded statements. Formal verification applies only to the specified Lean statements. No independent review of every working note or fresh replay of all long computations is implied.

**Provenance.** The manuscripts were prepared under human direction with substantial AI assistance in research, drafting and code. Each manuscript specifies its own verification scope. Local machine paths have been replaced in the public copy and one Python bytecode cache was omitted. The snapshot manifest uses public-copy bytes. Its 62-file first-release manifest preserves original source line endings. The root manifest uses the same 62 paths with Git line endings. All mathematical source content agrees after newline normalization.

**Rights.** The four new preprints and associated manuscript text are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is under the [MIT license](LICENSE). Existing works and bundled third-party materials retain their respective notices, including the [KaTeX license](snapshot/总整理_20261227/工具/KaTeX许可.txt).

## Original preprint and verification bundle

The following notes describe the first preprint and the Lean verification bundle released with it.

### Strict half-entropy and sparse reachability for the binary rumor sequence (OEIS A177356)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25295580.svg)](https://doi.org/10.5281/zenodo.25295580)
[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1%20(Std%20only)-blue.svg)](verify/rebuild.log)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

- **Zenodo Preprint (DOI)**: [`10.5281/zenodo.25295580`](https://doi.org/10.5281/zenodo.25295580) ([https://zenodo.org/records/25295580](https://zenodo.org/records/25295580))
- **Hexagon Preprint**: [`hexagon:2612.02935`](https://hexagonmath.org/2612.02935v1) ([https://hexagonmath.org/2612.02935v1](https://hexagonmath.org/2612.02935v1))
- **Author**: Henry He (Beijing Institute of Technology) · ORCID [`0009-0002-4021-070X`](https://orcid.org/0009-0002-4021-070X)

This repository contains the Lean 4.33.1 formal verification bundle, reproducibility scripts, and companion mathematical preprints for the binary running-modulus ("rumor") sequence associated with OEIS A177356.

> **Status: Conjecture H1 remains open.** Conjecture H1 asserts that every valid orbit $z_{i+1} = 2z_i \bmod (u+i+1)$ ($1 \le x \le u$) eventually reaches zero. This release does **not** prove H1; it establishes machine-verified structural constraints, equivalence reductions, and arithmetic barriers characterizing any surviving orbit.

### Repository contents

- `paper/` — two complementary academic editions (both self-contained LaTeX sources and compiled PDFs):
  - `A177356_H1_preprint.pdf` / `.tex`: **Preprint + Lean 4 edition** (18 pages) — full mathematical proofs, literature context, formal verification architecture, and an appendix traceability matrix linking theorems to exact Lean 4 declarations.
  - `A177356_H1_natural_language_v2.pdf` / `.tex`: **Natural-language edition** (16 pages) — pure mathematical exposition readable independently of Lean identifiers.
- `lean/` — **52** self-contained Lean 4.33.1 source modules (zero Mathlib; standard library `Std` only), comprising **417** public theorems.
- `verify/` — self-contained clean-build and axiom-audit script (`rebuild.py`), together with its generated `Audit.lean`, `Audit.log`, and `rebuild.log`.
- `experiments/` — exact-integer and symbolic Python verification scripts (`verify_v2_examples.py`, `round7_backward.py`, `round12_experiments.py`, `round14_experiments.py`, `check.py`). These are finite diagnostics and consistency checks, not general proofs.
- `LICENSE`, `CITATION.cff`, `SHA256SUMS.txt` — MIT license, citation metadata, and SHA-256 checksums.

### One-command Lean 4 verification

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

### Main results and Lean module index

The table below summarizes the Lean-verified cores of the five theorem groups. Analytic extensions (real logarithms, Vitali covering, asymptotic limits, $Q>1$ entropy counts, the sharpened $43/171$ exponent, and the Hausdorff dimension $\dim_H(K_T)=1/3$) are proved by hand in the paper and marked explicitly in Appendix A of `A177356_H1_preprint.pdf`.

| Group | Lean-verified core | Primary Lean modules |
|---|---|---|
| **A. Periodic denominator obstruction & overlap bounds** | Squarefree periodic denominator divisibility (`periodic_denom_dvd`) and finite non-vanishing (`ew_ne_zero_squarefree`, `ew_ne_zero_one_third`); arbitrary-lag bound `universal_lag_bound`; sharp dyadic small-residue dichotomy `dyadic_small_residue_min`, `same_orbit_dyadic_unified`, and sharpness `approach_two`; base-3 extension `same_orbit_b3` | `H1Squarefree`, `H1SecondDiff`, `H1SmallResidue`, `H1Sharp`, `H1TripleLag` |
| **B. Strict half-entropy & universality** | Strict half-entropy `strict_square` ($P(v)^2 > 2^v$ for all $v \ge 1$) and equivalence `dies_iff_square` ($Q=1$); prescribed-history arbitrary-word universality `history_and_word` and `clear_word` | `H1Strict`, `H1Half`, `H1Universal`, `H1Excursion` (supporting trunk: `H1Complexity` → `H1Slope` → `H1Entropy` → `H1Spacing`) |
| **C. Local empirical entropy & prediction** | Finite-integer intercept uniqueness `same_I`, denominator bound `denominator_bound`, selective counting `selected`, and peak/pricing bounds `peak_bound`, `local_bound`, `mark_bound` ($Q=1$); auxiliary exact rounding and binary-cost toolkit | `H1Grid`, `H1Bands`, `H1Prices`; auxiliary chain `H1Rounding` → `H1Distinct` → `H1Cutoff` → `H1BinaryCost` |
| **D. 2-adic missing-level density & reductions** | Flat subset-sum divisibility `flat_dvd`, linear missing-level bound `loss` ($128d \ge 43k-512$), explicit support bound `support_quarter` ($B\,D(S,h) \le 2\cdot 2^h$ for $2^{25}B^4 \le h$), terminal-layer injectivity `key_injective_mod`, folding characterization `H1Fold`, observation reduction `H1Observe.theorem_8_2`, and fixed-cohort extinction equivalence `H1Observe.section_10_1` | `H1Missing`, `H1WeightLoss`, `H1Branch`, `H1Potential`, `H1Quarter`, `H1Support`, `H1LayerPack`, `H1Observe`, `H1Fold`, `H1SmallHit`, `H1Synthesis`, `H1UnitChain` |
| **E. Arithmetic, coset & Cantor barriers** | Non-coalescing 6-periodic rational pairs in $\mathbb{Z}+32/49$ (`non_coalescing_coset_49`) and $\mathbb{Z}+26/27$ (`positive_and_non_coalescing_27`); non-vanishing on the $1/3$-orbit (`ew_ne_zero_one_third`); integer exclusion from $K_T$ via `H1Strict.strict_square` | `H1CoalesceCounterexample`, `H1Coalesce27`, `H1Squarefree`, `H1Strict` |

### Integrity, licensing, and citation

`SHA256SUMS.txt` records SHA-256 checksums for all files in `lean/`, `verify/rebuild.py`, `experiments/`, and `paper/`. The original software is released under the [MIT License](LICENSE). [CITATION.cff](CITATION.cff) covers the full repository and lists all five preprints.

### AI-assisted research provenance

The original release is a human-directed, AI-assisted mathematical research effort. Henry He directed the research program, reviewed all mathematical arguments, and approved this release. Large language model agents assisted with proof exploration, literature checking, auxiliary Python diagnostics, Lean 4 formalization, and verification tooling. All formal claims rest solely on Lean 4.33.1's kernel verification (`verify/rebuild.py` and `verify/Audit.log`), and all analytic arguments are presented in complete human-checkable form in `paper/`.
