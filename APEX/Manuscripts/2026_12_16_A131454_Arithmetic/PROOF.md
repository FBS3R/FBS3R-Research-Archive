# APEX-PXP — A131454 congruences and universal eventual periodicity

2026-12-16. Mathematical proof draft; Lean companion is uncompiled. Do not enter
the accepted-theorem registry until all bridges have been kernel-checked.
Source problem: https://oeis.org/A131454. Existing bridge: APEX-PXP-14,
PR #19, APEX/Lean/APEX/PXP/Cantilever.lean.

## 1. Integer Hurwitz series and recurrence

Work in the ring of exponential (Hurwitz) coefficients over Z: multiplication
is (u*v)[j] = sum_{k=0}^j C(j,k) u[k] v[j-k]. This is not an ordinary
power series over Z/m with factorial denominators.

Let F=(1+cos x cosh x)/2, G=(sinh x-sin x)/2 in the rational EGF notation.
Their Hurwitz coefficients are integral: F[0]=1, F[4k]=(-4)^k/2 for k>0,
zero otherwise; G[j]=1 if j=3 mod 4, zero otherwise.
There is a unique inverse of F in the integer Hurwitz ring by triangular
recursion. Set A=G/F, with A[4n+3]=a_n and other coefficients zero.
Then a_0=1 and
a_n = 1 - sum_{k=1}^n ((-4)^k/2) C(4n+3,4k) a_{n-k}.
This also proves integrality and identifies the sequence by its defining EGF.

## 2. Modulo 8

All k>=2 terms vanish; a_n = 1+2 C(4n+3,4) a_{n-1} mod 8.
In (Z/4)[X], (1+X)^4=1+2X^2+X^4. The coefficient of X^4 in
(1+X)^3(1+2X^2+X^4)^n is n+6n+4 C(n,2) = -n mod 4.
Induction yields a_n=1-2n mod 8, since 4n(n-1) is divisible by 8.
The proposed polynomial P(n)=1+70n+200n(n-1) has the same residue mod 8.

## 3. Modulo 125: finite exponential-moment proof

For a list W of (base,weight) pairs in Z/125, define E_W(j)=sum w*t^j.
Addition of bases and multiplication of weights defines the list product
W*V (all pairs). The binomial theorem gives
E_(W*V)(j)=sum_{k=0}^j C(j,k) E_W(k) E_V(j-k).
Use the following explicit lists:

F: (0,63),(58,47),(69,47),(56,47),(67,47).
B: (1,92),(4,42),(22,106),(38,62),(41,34),(57,119),(68,6),
   (84,91),(87,63),(103,19),(121,83),(124,33).
G: (1,94),(124,31),(57,108),(68,17).

For every t mod 125, t^103=t^3: a nonunit is divisible by 5,
so its cube is zero; a unit satisfies Euler's theorem with exponent 100.
Consequently E_W(j+100)=E_W(j) for all j>=3.
The expected coefficients F[j], G[j] have the same property
((-4)^25=1 mod 125). The candidate B_expected[j]=P(j/4) if j=3 mod 4
and zero otherwise also has this property, because
P(n+25)-P(n)=125(974+80n).
Thus checking j=0,...,102 suffices for ALL j in the four identities
E_F=F, E_G=G, E_B=B_expected, E_(F*B)=E_G.
The companion Lean file encodes these four certificates and their induction
to all indices. The following independent exact-arithmetic Python certificate
checks all 412 equalities and 125 power identities:

```python
F=[(0,63),(58,47),(69,47),(56,47),(67,47)]
B=[(1,92),(4,42),(22,106),(38,62),(41,34),(57,119),
   (68,6),(84,91),(87,63),(103,19),(121,83),(124,33)]
G=[(1,94),(124,31),(57,108),(68,17)]
C=[((s+t)%125,a*b%125) for s,a in F for t,b in B]
E=lambda w,j:sum(a*pow(s,j,125) for s,a in w)%125
P=lambda n:1+70*n+200*n*(n-1)
assert all(pow(t,103,125)==pow(t,3,125) for t in range(125))
for j in range(103):
    assert E(F,j)==(1 if j==0 else 63*pow(-4,j//4,125)%125 if j%4==0 else 0)
    assert E(G,j)==(1 if j%4==3 else 0)
    assert E(B,j)==(P(j//4)%125 if j%4==3 else 0)
    assert E(C,j)==E(G,j)
```

By the binomial theorem and uniqueness of the Hurwitz quotient, a_n=P(n)
mod 125 for all n. A second equivalent expression is
a_n=-7+2*6^n+6*11^n mod 125: expand (1+5)^n and (1+10)^n
through degree two, since all higher terms vanish mod 125.

CRT (8 and 125) proves a_n=P(n) mod 1000, hence the three OEIS
congruences. Exact minimal periods are 1 mod 10, 10 mod 100, 100 mod 1000.
For the last statement, any positive period T must be a multiple of 4
by the mod 8 result; P(T)-P(0)=5T(40T-26) forces 25|T mod 125.
Conversely P(n+100)-P(n)=1000(1987+40n).

## 4. General theorem (including even moduli)

Let H be the integer Hurwitz ring and U[0]=1. For a prime p, U^p=1 mod p:
the coefficient of positive degree j is a sum over ordered partitions
of a j-element labelled set into p blocks, weighted by the product of U
coefficients of the block sizes. Cyclic rotation of blocks is free for
j>0 because a fixed ordered partition would have all disjoint blocks equal
and therefore empty. Every orbit contributes a multiple of p.
The constant coefficient is 1. Repeated binomial lifting gives
U^(p^r)=1 mod p^r. CRT then gives U^M=1 mod M for every integer M>=1.

Apply this to F. In H modulo M, A=G*F^(M-1).
Let D be the shift on Hurwitz coefficients, D u[j]=u[j+1].
Pascal's identity proves the Leibniz rule for D. Directly from the
coefficient patterns, D^5 F=-4 D F and D^4 G=G.
For fixed M>=2, the finite collection of products
(D^i G)*prod_{j=0}^4 (D^j F)^e_j, with 0<=i<4, e_j>=0,
sum e_j=M-1, is closed under D up to integer linear combinations.
Its size is d=4*C(M+3,4); A is one of these products modulo M.
The vector of constant coefficients of their successive derivatives
evolves by a fixed matrix over Z/M. There are at most M^d states.
Sampling every fourth derivative starting at D^3 gives the sequence a_n
as a coordinate of a finite deterministic system. Hence both an eventual
period and a preperiod can be chosen <= M^d (M=1 is immediate).
This proves the fourth OEIS conjecture for all positive moduli, with
an explicit uniform bound, without a separate 2-adic case.

More general statement: for integer Hurwitz series U,V each satisfying
a monic constant-coefficient linear differential recurrence, U[0]=1,
the quotient V/U has eventually periodic coefficients modulo every M.
Proof: replace the derivative-span dimensions 5 and 4 by their recurrence
orders, and use the identical finite-dimensional symmetric-power argument.

## 5. PXP transfer (scope)

The already formalized cantilever EGF is
C(x)D(x)=x(sinh x-sin x+sin x cosh x+cos x sinh x),
C(x)=sum c_m x^(2m)/(2m)! and D(x)=2F.
The second numerator pair has support at degrees 1 mod 4, as follows
from the coefficient pattern bN or differentiating sin x sinh x.
Since F and F^(-1) have support at multiples of 4, the degrees 0 mod 4
in C(x) arise exclusively from xA(x). Thus
c_(2n+2)=(4n+4)a_n for every n>=0.
It follows that
c_(2n+2)=4(n+1)P(n) mod 4000.
This concerns top coefficients of the PXP moment polynomials, NOT
an equivalence of the full PXP Hamiltonian and the beam spectrum.

## 6. Kernel admission contract

- Compile the new module using pinned Lean 4.36.0 / Mathlib v4.36.0.
  Fix any elaboration errors, and report actual command output.
- Formalize Hurwitz multiplication, binomial theorem for moments,
  quotient uniqueness, and recurrence identity, not merely finite tests.
- Formalize the mod-8 coefficient identity and induction, CRT, exact periods.
- Formalize cyclic partition orbit divisibility, prime-power lift, and
  finite derivative-state argument for arbitrary M.
- Link the integer sequence to Cantilever.lean's actual chainCount and EGF.
- No sorry, admit, extra axioms, or native_decide/trustCompiler.
  Check #print axioms and run the project's axiom/manifest audit.
- No KERNEL_PROVED label, registry modification, or publication of a world
  priority claim until those independent gates pass. Literature priority
  has not been exhaustively checked.
