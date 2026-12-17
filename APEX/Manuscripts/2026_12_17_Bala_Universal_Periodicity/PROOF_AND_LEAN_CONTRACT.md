# APEX-PXP-16: Universal modular periodicity of OEIS A131454

**Status: analytical proof draft; not yet Lean-certified.** 2026-12-17.
Depends on merged PR #23 (APEX-PXP-15), in particular ud_rec and bala_mod_1000.
Do not add this result to the accepted-theorem registry until an independent kernel check passes.

## Theorem
Let a(n) = (4n+3)! [x^(4n+3)] (sinh x - sin x)/(1 + cos x cosh x).
For every positive integer m, a(n) mod m is ultimately periodic.
More precisely:
- modulo 2^r, r >= 1, 2^(r-1) is a period from n=0;
- modulo p^r for odd prime p, r >= 1, T = p^(r-1)(p^2-1)/4 is a period for all n with 4n+3 >= r;
- if p = 1 mod 4, the smaller T = p^(r-1)(p-1)/4 also works;
- for composite m use the lcm of the prime-power periods and the maximum of the thresholds. For m=1 use T=1, N=0.
These are upper bounds for the minimal period, not claims of sharpness.

## Proof: odd primes
Use the ring R = (Z/p^r Z)[i] = (Z/p^r Z)[X]/(X^2+1). The natural map Z/p^r Z -> R is injective by the monic degree-two presentation.
Use Hurwitz series H(R): sequences with binomial convolution (u*v)_N = sum_{j=0}^N binom(N,j) u_j v_{N-j}. This is the rigorous meaning of exponential series over a ring in which factorials need not be invertible. Define E_b = (b^N)_{N>=0}, with 0^0=1. The binomial theorem gives E_b E_c = E_{b+c}, E_0 = 1.

Normalize D=(1+cos x cosh x)/2 and F=(sinh x-sin x)/2 in H(R). Their integer Hurwitz coefficients follow from PR #23: D_0=1; D_{4j}=(-4)^j/2 for j>=1; all others zero; F_{4j+3}=1 and all others zero. Their quotient is the full integer Hurwitz series A=F D^{-1}. Invertibility and integrality follow by coefficient recursion; its (4n+3)rd coefficient is a(n). For odd p, write:
D = (1/2) E_0 + (1/8) sum_{epsilon,delta in {+1,-1}} E_{epsilon+delta*i},
F = (E_1-E_{-1})/4 - (E_i-E_{-i})/(4i).
Every denominator is a unit.

Reduce coefficientwise to H(R/pR). Frobenius in characteristic p gives D^p = 1: each E_b^p = E_{pb} = E_0 and the pth powers of the scalar coefficients sum to (D_0)^p = 1. Thus D^p = 1+pH in H(R), for some H (coefficientwise divisibility). Repeated binomial lifting shows (1+p^s H)^p = 1 mod p^(s+1) for each s>=1, so D^(p^r)=1 in H(R). Consequently A = F D^(p^r-1) is a finite R-linear combination of E_b, b in R. No factorial inverses are used.

For each b in R and each integer k>=r, b^(k+L)=b^k where L=p^(r-1)(p^2-1). Proof: if p=3 mod 4, R/pR is F_{p^2}; b is either divisible by p, in which case b^r=0, or b^(p^2-1)=1 mod p, in which case binomial lifting gives b^L=1. If p=1 mod 4, X^2+1 splits into two distinct roots mod p, which lift mod p^r by the elementary Hensel step using the unit derivative 2X. CRT gives R isomorphic to Z/p^r Z x Z/p^r Z. Each component is either nilpotent with rth power zero or a unit with exponent dividing p^(r-1)(p-1). In this split case replace L by the latter exponent. Thus each coefficient of A is periodic with shift L for indices k>=r. Since 4 divides L, taking k=4n+3 yields the claimed period T=L/4. The injective scalar embedding transfers equality in R to congruence of integers.

## Proof: powers of two
PR #23 gives
a(n)=1+sum_{j=1}^n 2*(-4)^(j-1)*binom(4n+3,4j)*a(n-j).
Put T=2^(r-1), K=4T=2^(r+1), w_j=2*(-4)^(j-1), v_2(w_j)=2j-1.
For any j>=1 and any nonnegative N,
w_j binom(N+K,4j) = w_j binom(N,4j) mod 2^r.
Indeed Vandermonde expresses the difference as a sum over i=1..4j of binom(K,i)*binom(N,4j-i), with binom(K,i)=0 for i>K. For 1<=i<=K, i binom(K,i)=K binom(K-1,i-1) gives v_2(binom(K,i))>=r+1-v_2(i). Since i<=4j<=2^(2j), v_2(i)<=2j. Multiplication by w_j gives valuation >=r. This proves the claimed coefficient congruence for every j.
Now use strong induction in n to compare the recurrence for a(n+T) with that for a(n). Terms j>n vanish modulo 2^r in the former because binom(4n+3,4j)=0 and the coefficient congruence holds. For 1<=j<=n, the coefficients agree modulo 2^r and the induction hypothesis applies to a(n+T-j) and a(n-j). Hence a(n+T)=a(n) mod 2^r for every n, including n=0.

## Composite moduli and exact period 100
CRT yields the universal result. Since PR #23 proves a(n)=P(n) mod 1000 with P(n)=1+70n+200n(n-1), we have
P(n+T)-P(n)=400nT+200T^2-130T.
Any eventual period modulo 1000 is a multiple of 10 by reduction modulo 100 (70T=0 mod 100). Write T=10k. The difference is congruent to -1300k mod 1000, so 10 divides k. Conversely T=100 works for all n. The minimal eventual period and the minimal pure period are both exactly 100.

## Consequence for PXP
With the already certified c_(2n+2)=4(n+1)a(n), any eventual period T for a(n) mod m transfers to c_(2n+2) with period lcm(T,m) (or lcm(T,m/gcd(4,m))) and the same threshold.

## Literature and novelty boundary
- Peter Bala, OEIS A131454, 13 July 2007, https://oeis.org/A131454 : the conjecture concerns arbitrary integer moduli.
- Berke Güleç, Modular periodicity of the Euler up/down numbers at odd prime powers, arXiv:2608.27058, https://arxiv.org/abs/2608.27058 (related Hurwitz frequency method for a different sequence, sec+tan; cite in manuscript).
- Ahaan Kallat, A Proof of Bala's Congruence Conjectures for A158690, arXiv:2609.07238, https://arxiv.org/abs/2609.07238 (different sequence).
Targeted searches did not locate an existing proof for A131454 itself; no priority claim. Full literature comparison and independent mathematical review remain required.

## Lean implementation contract
1. Define a canonical integer sequence using the well-founded recurrence above; prove equality with seq udEGF via ud_rec and rec_unique. Do not silently substitute an unrelated sequence.
2. Formalize the binomial-convolution ring and E_b E_c=E_(b+c), coefficientwise reduction and normalized D,F identities.
3. Prove the Frobenius and p-power lifting lemma; prove D^(p^r)=1 and the finite exponential expansion for A.
4. Prove the Gaussian prime-power power-period lemma, first with a coarser finite-ring bound if necessary, then the explicit bounds and split refinement.
5. Formalize the 2-adic Vandermonde lemma and strong induction; CRT; exact period 100; PXP transfer.
6. State the final theorem for all m>0, with no external hypotheses beyond definitions. Reproduce in pinned Lean 4.36 / Mathlib. No sorry, admit, extra axioms, native_decide trust extensions or unverified certificates. Run lake build, #print axioms, preflight and independent CI; only then update accepted registry and manuscript.
7. Separately formalize the permutation-count interpretation, and make any remaining literature-only assertions explicit before submission.
