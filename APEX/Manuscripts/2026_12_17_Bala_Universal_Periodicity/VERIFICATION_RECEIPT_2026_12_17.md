# Independent verification receipt — 2026-12-17

## Kernel evidence (immutable input commit)
Commit: 9272acef4a3c518a3fd21f0a5205332c24ad7363
GitHub Actions run 68: https://github.com/FBS3R/FBS3R-Research-Archive/actions/runs/49929588331
Job: https://github.com/FBS3R/FBS3R-Research-Archive/actions/runs/49929588331/job/153889642942
- preflight: success
- lean: success
- large-certificates: skipped (not a pass)
- log: Built APEX.PXP.TwoUpTwoDownPeriod (3.5s)
- log: bala_shift_100 and bala_shift_requires_100 each depend on [propext, Classical.choice, Quot.sound]
- log: Build completed successfully (8384 jobs).
These two theorems are kernel-checked at the pinned commit, not yet admitted into the main accepted-theorem registry. This receipt does not certify any subsequent changes.

## Independent finite tests
Using exact modular Pascal rows and a(n)=1+sum_{j=1}^n 2*(-4)^(j-1)*binom(4n+3,4j)*a(n-j), each of the following 23 cases passed the predicted period. The last two columns result from testing divisors of the analytic period on a full tail window and checking the initial indices. Their global minimality depends on the analytical universal-period proof, not a separate Lean certificate.

```csv
m,bound,threshold,least_period,preperiod
2,1,0,1,0
4,2,0,2,0
8,4,0,4,0
16,8,0,8,0
32,16,0,16,0
64,32,0,32,0
128,64,0,64,0
256,128,0,128,0
512,256,0,256,0
1024,512,0,512,0
3,2,0,2,0
9,6,0,6,0
27,18,0,18,0
81,54,1,54,1
5,1,0,1,0
25,5,0,5,0
125,25,0,25,0
625,125,1,125,1
7,12,0,12,0
49,84,0,84,0
11,30,0,30,0
13,3,0,3,0
17,4,0,4,0
```

All ten powers of two also passed normalized spectral half-period checks. For modulus 1000, the spectral residues over 0<=n<250 were exactly the distinct multiples of 4 and repeated over the next 250 terms.

Open research question: are the odd-prime period bounds always sharp? The 13 tested odd prime powers agree; the observations do not constitute a proof. Likewise the observed preperiod max(0,floor(r/4)) is a conjectural exact formula, not established beyond tested cases.

## Current scope
The universal-period proof and sharp two-adic period remain analytical; the new spectral Lean module needs its own successful CI. Do not mark the entire PR as certified or submit to a journal without checking its latest head and literature. OEIS A131454 original 2007 wording independently confirmed. Related literature arXiv:2608.27058 and 2609.07238 explicitly concerns distinct sequences.
