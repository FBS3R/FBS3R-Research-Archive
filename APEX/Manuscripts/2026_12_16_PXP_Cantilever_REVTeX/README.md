# PXP spectral moments and the cantilever beam (REVTeX 4.2)

`pxp_cantilever.tex`: short note, Physical Review E layout (`pre`, switchable to `pra`).
Lean source: `APEX/Lean/APEX/PXP/Cantilever.lean` (registry APEX-PXP-14).
[K] = kernel-checked (standard axioms only); [N] = numerical, not formalized
(asymptotics / Mittag-Leffler expansion over the cantilever spectrum).
Numerical scripts used: mpmath residues over 300 roots of 1+cos b cosh b = 0; argument-principle
zero count of cosh x cos x - sinh x sin x on |x| = 1, 3, 5, 8, 12.
No PDF (no TeX in the build container).
