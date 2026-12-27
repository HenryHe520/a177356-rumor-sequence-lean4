H1 / Revision 2 / 16 December 2026

The English report and the Chinese reading notes are independent UTF-8 LaTeX documents. All proofs and tables are typeset directly. No separate data files, bibliography databases or proof-assistant projects are needed.

English report (two runs for internal references)
pdflatex -no-shell-escape A177356_H1_Research_Report_v2.tex
pdflatex -no-shell-escape A177356_H1_Research_Report_v2.tex

Chinese notes (CTeX with Fandol fonts)
xelatex -no-shell-escape A177356_H1_Stage_Notes_ZH.tex
xelatex -no-shell-escape A177356_H1_Stage_Notes_ZH.tex

The typesetting environment used TeX Live 2026. The source package covers the revised texts only. It does not contain a new formal verification.
