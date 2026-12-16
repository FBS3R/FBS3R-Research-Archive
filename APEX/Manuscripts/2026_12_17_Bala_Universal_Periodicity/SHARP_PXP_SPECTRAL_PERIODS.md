# APEX-PXP-16 addendum: sharp spectral arithmetic

Status: analytically derived; independent Lean certification pending. 2026-12-17.
Let a_n be A131454 and C_n=c_(2n+2)=4(n+1)a_n as in certified PR #23. Put B_n=C_n/4=(n+1)a_n.

## 1. Exact valuation
Every a_n is odd, either by bala_mod_10 or directly from the integer recurrence. Hence v_2(C_n)=2+v_2(n+1). In particular C_n is never zero.

## 2. Sharp minimal periods at powers of two
For r>=1 the analytic APEX-PXP-16 theorem gives a pure period H=2^(r-1) for a modulo 2^r. Then B has pure period 2H, because the factors n+1 and a_n both repeat modulo 2^r at that shift. For every n,
B_(n+H)-B_n = H*a_n = H mod 2^r.
Thus H is not a period. Any minimal pure period divides 2H, and every proper divisor divides H, so the exact minimal pure period is 2^r. Any eventual period is pure by shifting both indices by a large multiple of 2H. Therefore the minimal eventual period is also 2^r.

For C modulo 2^r the exact minimal period is 1 if r<=2, and 2^(r-2) if r>=3, by cancellation of the factor 4.

## 3. Exact spectral period modulo 1000
Certified Bala congruence gives B_n mod 250 = Q(n) mod 250 where
Q(X)=(X+1)(1+70X+200X(X-1))=200X^3+70X^2-129X+1.
For any integers n,T, Q(n+T)-Q(n)=T*R(n,T), where
R(n,T)=200(3n^2+3nT+T^2)+70(2n+T)-129.
R is odd and R=1 mod 5. Thus gcd(R,250)=1. Consequently a single equality C_(n+T)=C_n mod 1000 holds if and only if 250 divides T. This establishes exact minimal pure and eventual periods 250, and proves the 250 successive residues form precisely the 250 distinct multiples of 4 modulo 1000. Equivalently Q induces a permutation of Z/250Z.

## 4. General finite exact-period certification
If a sequence is known to have eventual period T from index N onward, its minimal eventual period d divides T. Indeed any two periods on the tail permit Euclidean division, proving the smallest divides every other. Therefore for each prime ell dividing T, test T/ell on the finite block n=N,...,N+T-1. If all fail, T is minimal; if one passes replace T by T/ell and repeat. All such finite tests are sufficient by the established universal bound. After identifying d, the minimal preperiod is 0 if all n<N satisfy a_(n+d)=a_n mod m; otherwise it is 1+max of the failing n<N. This yields a terminating exact algorithm, not a heuristic period search, for every positive modulus. The same applies to the PXP subsequence using its inherited bound.

## Lean implementation contract
- Prove a canonical integer representative of seq udEGF n and its oddness.
- State valuation result using integer divisibility if Nat.factorization or padicValNat conversion is inconvenient.
- Prove period transport with cancellation and exact half-period difference; derive minimality by Euclidean division.
- Prove spectral polynomial congruence and gcd(R,250)=1 or modular cancellation by separate powers 2 and 5.
- Formalize finite-window exactness separately as a reusable theorem about sequences into ZMod m.
- No certification claim before pinned Lean build and axiom checks.

## Reproducibility
Independent integer recurrence evaluation of the existing 23-case regression test passed (moduli 2 through 1024, plus odd prime powers). This finite check is not evidence of kernel certification. Original question confirmed in OEIS A131454 (Peter Bala, July 13, 2007). The related 2026 Hurwitz frequency result arXiv:2608.27058 is for Euler zigzag numbers, not A131454. No world-priority claim is made.
