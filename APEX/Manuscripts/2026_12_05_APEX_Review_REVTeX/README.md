# Обзорная статья APEX (REVTeX 4.2, стиль Phys. Rev. D / Phys. Rev. A)

* `apex_review.tex` — рукопись (класс `revtex4-2`, опции `aps,prd,reprint`; для PRA заменить `prd` на `pra`, для рецензирования — `reprint` на `preprint`).
* `apex_review.bib` — библиография (`apsrev4-2`).
* PDF намеренно не собирался. Сборка: `pdflatex apex_review && bibtex apex_review && pdflatex apex_review && pdflatex apex_review`.
* Источник всех утверждений: `APEX/Audit/APEX_RESULTS.json`, `AXIOM_REPORT.txt`, `RED_TEAM.md` на коммите 3f049b0.
* Перед подачей: вписать авторов и аффилиацию (поля `[Author name]`), выбрать PhySH-термины при подаче.
