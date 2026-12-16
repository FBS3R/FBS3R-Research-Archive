# Where new Lean-verified results are achievable: survey of AI/formal-math catalogues (2026-12-16)

Scope: the most promising directions for new machine-checked results, weighted by overlap with
the FBS3R archive (PXP moments, blockade hierarchies, S³ information bounds, topology). Every
entry says whether others are already working on it. "Achievable" means achievable in a cloud
session with Lean 4.36 + Mathlib. It promises nothing "unprecedented".

## Catalogues checked

| Catalogue | Size / status (Dec 2026) | Who is mining it | Overlap with archive |
|---|---|---|---|
| OpenAI `openai/math` (12 manuscripts of 2026-12-11: Schanuel, abc, ERH for Dedekind ζ, Vojta, Zilber–Pink, Leopoldt, …; earlier batch of 722) | Lean checks by Rubinstein (ERH, 1083 modules) and Sutherland (abc, Schanuel family). Statement fidelity remains open | OpenAI + external checkers | none |
| Zamir–Williams finding: superlinear Boolean-circuit lower bound for element distinctness hidden in OpenAI's "ω = 9/4" preprint | the lemma is **not** formalized | TCS community | none (high value, very hard) |
| DeepMind `formal-conjectures` | 2239 files; OEIS 407 (265 open), Erdős, Open Quantum Problems (MUB d=6, SIC d≥56, AME(8,4), PPT² d=4 …) | AlphaProof Nexus (9 Erdős + 44 OEIS), atlas-fc-verified, many agents | OQP touches quantum information; open cases are genuinely hard |
| Epoch OEIS-Open benchmark | 492 conjectures, **191 settled** across the published runs (computed from `LeanOpenProblems-results`); 322 remain, mostly Sun-type supercongruences and additive-basis conjectures | Epoch, all frontier labs | low (a few Apéry/Catalan supercongruences) |
| FrontierMath Erdős (68 Bloom-selected) | 3 accepted at most per run (Erdős 1, 74, 126) | Epoch, labs | none |
| Hardin "Empirical" OEIS recurrences | 17,965 sequences carry an `Empirical` formula | **heavily mined**: `open-math-agents` (>37k PRs), several individual repos | high (transfer-matrix / blockade arrays), but crowded |
| OEIS open comments (questions in `%C` lines, not in any benchmark) | thousands, unindexed | almost nobody | **high where the generating function is ours** |

## Ranked directions

1. **Open OEIS questions inside our own generating-function family** (1 + cos·cosh, Fibonacci-cube
   moments, blockade transfer matrices). *Done this round:* Bala's 2007 question on A131454 is
   proved for all n (APEX-PXP-15). Also proved: the exact identity c_m = 2m·A005981(m−1)
   linking PXP top coefficients to 2-up-2-down permutations. These questions are not in any
   benchmark, they are uncrowded, and our existing Lean infrastructure applies directly.
   *Next candidates:* A185071 ("a(n) ≡ 1 mod 10", e.g.f. 1/√(cos cosh − sin sinh)); the
   2-adic polynomial behaviour of A131454 (deg 2 mod 16, deg 3 mod 64, numerical); the analogous
   congruences for the odd PXP coefficients c_(2n+1)/(4n+2) (A005981 even part).
2. **Blockade / hard-square strip counts with conjectural recurrences.** This is our transfer-matrix
   territory (APEX "universal automaton rationality"). It is achievable at scale, but crowded,
   so only the sequences that are not yet claimed are worth doing. Check `open-math-agents`
   before starting.
3. **Statement-fidelity audits of the OpenAI Lean releases** (do the formal statements of abc /
   ERH / Schanuel match the classical conjectures?). This is useful and is explicitly left open
   by the checkers. It is a reading and modelling task, with low risk of a race.
4. **Formalizing the Zamir–Williams circuit lemma.** Highest external value, high difficulty,
   and it depends on a not-yet-understood derivation.
5. **Open Quantum Problems special cases** (MUB d=6, SIC d=56, AME(8,4), PPT² d=4). These are
   real open problems. Expect no quick wins. A sensible use is to formalize known partial
   results that sit close to the S³ information-bound work.

## Sources
- OpenAI math repository: https://github.com/openai/math (reported in https://ultrathink.ai/news/openai-posts-twelve-math-manuscripts)
- Zamir–Williams: https://aiweekly.co/alerts/zamir-and-williams-say-openais-matrix-multiplication-paper-hides-first
- DeepMind formal-conjectures: https://github.com/google-deepmind/formal-conjectures
- AlphaProof Nexus: https://the-decoder.com/google-deepminds-alphaproof-nexus-solved-dozens-of-open-math-problems-and-actually-got-peer-reviewed/
- OEIS-Open: https://groups.google.com/g/seqfan/c/gbb7MKvandc, https://github.com/epoch-research/LeanOpenProblems-results
- open-math-agents (Hardin recurrences): https://github.com/lefttosolve2/open-math-agents
- OEIS data dump: https://github.com/oeis/oeisdata
