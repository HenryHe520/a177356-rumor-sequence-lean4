# Reproducing the companion preprints

Each numbered directory has a single self-contained main.tex, suitable for pdfLaTeX. Run pdflatex three times inside that directory. The PDF and TeX files of these four manuscripts are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Their associated code uses the original [MIT license](../LICENSE).

The short commands below run from the repository root with Lean 4.33.1 and Python 3.10 or later. Keep Python assertions enabled. These commands do not start the large calculations. Use the recorded build and data files from the snapshot when comparing results.

## Boundary returns and dyadic expansions for the binary rumor sequence

[Paper](01-boundary/01-boundary-v1.pdf) · [Source](01-boundary/main.tex) · Notes G552, G557

The two Lean 4.33.1 files check the integer results listed in Section 6. The arguments on infinite expansions, coalescence and real approximation are paper proofs. The matching log files are archived outputs.

~~~text
lean "snapshot/研究资料/全局研究/Boundary.lean"
lean "snapshot/研究资料/全局研究/TwoEnds.lean"
~~~

[Stored checks and source data](../snapshot/研究资料/全局研究/) · [Boundary.lean](../snapshot/研究资料/全局研究/Boundary.lean) · [TwoEnds.lean](../snapshot/研究资料/全局研究/TwoEnds.lean) · [Boundary_audit.log](../snapshot/研究资料/全局研究/Boundary_audit.log) · [TwoEnds_audit.log](../snapshot/研究资料/全局研究/TwoEnds_audit.log)

## Reverse multiplicity and one-sided prediction for the binary rumor sequence

[Paper](02-history/02-history-v1.pdf) · [Source](02-history/main.tex) · Notes G558

In the separate verification supplement, AuditHistory.lean reproduces BackwardRead.lean with 16 axiom queries appended. The Lean 4.33.1 file checks the finite decoder inequalities and low-bit dependence. The entropy argument is a paper proof. The Python script includes exact small residue checks and floating point entropy diagnostics. The integer tests are distinct from the numerical entropy tests.

~~~text
lean "snapshot/研究资料/全局研究/BackwardRead.lean"
python -B "snapshot/研究资料/全局研究/check_information.py"
~~~

[Stored checks and source data](../snapshot/研究资料/全局研究/) · [BackwardRead.lean](../snapshot/研究资料/全局研究/BackwardRead.lean) · [lean_audit.log](../snapshot/研究资料/全局研究/lean_audit.log) · [check_information.py](../snapshot/研究资料/全局研究/check_information.py) · [information.log](../snapshot/研究资料/全局研究/information.log)

## Fast first zeros on rational lines in the binary rumor sequence

[Paper](03-rays/03-rays-v1.pdf) · [Source](03-rays/main.tex) · Notes G035, G025

The Python program reproduces the sample word insertions and the progression tests. The classification is proved in the text. The use of a finite cohort bound in Corollary 5.3 is conditional on the companion computation and is not needed for the main theorems.

~~~text
python -B "snapshot/研究资料/全局研究/check_ray_lifts.py"
~~~

[Stored checks and source data](../snapshot/研究资料/全局研究/) · [check_ray_lifts.py](../snapshot/研究资料/全局研究/check_ray_lifts.py) · [check_ray_lifts.log](../snapshot/研究资料/全局研究/check_ray_lifts.log)

## First zeros of binary rumor sequences through initial layer 274,877,906,925

[Paper](04-finite/04-finite-v1.pdf) · [Source](04-finite/main.tex) · Notes G043, G041, G066, G032

This is the complete input for the short consistency checks of Section 6. The checker recomputes the two initial supports and audits the recorded tables. It does not repeat the long runs or certify their interiors. The full original computation programs, intermediate data and provenance are in the project snapshot.

~~~text
python -B preprints/04-finite/check_finite.py snapshot
~~~

[Stored checks and source data](../snapshot/研究资料/全局研究/) · [fold_lift38.log](../snapshot/研究资料/全局研究/fold_lift38.log) · [ordinary_extra38_353617531486.tsv](../snapshot/研究资料/全局研究/ordinary_extra38_353617531486.tsv) · [unit38_353617531486.tsv](../snapshot/研究资料/全局研究/unit38_353617531486.tsv) · [through_V3_38_units.tsv](../snapshot/研究资料/全局研究/through_V3_38_units.tsv)

## Citing this material

Use the DOI of the specific preprint you cite. The [publication list](../README.md#preprints-and-citations) and [BibTeX file](references.bib) cover the original paper and all four companion papers. For the Lean proofs, code and research archive, use the [repository citation](../CITATION.cff).

[SHA-256 checksums](SHA256SUMS.txt)
