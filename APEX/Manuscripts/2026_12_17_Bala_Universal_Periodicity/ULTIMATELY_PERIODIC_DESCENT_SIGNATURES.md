# APEX-PXP-18 — Modular periodicity of permutations with any ultimately periodic descent signature

Status: mathematical proof, not yet Lean-certified. This is a new application of the kernel-checked Hurwitz quotient theorem of PR #22. Priority is not established; known determinantal generating functions for periodic signatures must be credited.

## Main theorem
Let D be a subset of positive integers with ultimately periodic indicator: there are L>=1 and K>=1 for which k in D iff k+L in D for all k>=K. Let A_n count permutations of {1,...,n} whose descent set is exactly D intersect {1,...,n-1}, and let A_0=1. For every integer m>=1, (A_n mod m) is eventually periodic.

This includes every periodic word of rises and falls, every k-alternating pattern, any finite alteration of a periodic signature, and OEIS A131454.

## Proof
Write H(Z) for the ring of integer sequences with Hurwitz multiplication (u*v)_n = sum_{k=0}^n binom(n,k) u_k v_(n-k). The unit is (1,0,0,...). The subring of monic constant-coefficient linear recurrent sequences is closed under addition, scalar multiplication and Hurwitz multiplication (finite shift models or tensor/Kronecker-sum realization, PR #22; related prior art Alecci–Barbero–Murru).

For n>=1 set D_n=D intersect {1,...,n-1} and B_n=(-1)^|D_n| A_n. For T subset D_n with ordered cuts 0=t_0<t_1<...<t_s<t_(s+1)=n, the number of permutations whose descents are contained in T is n!/prod_j (t_(j+1)-t_j)!: choose the sets of labels for the consecutive blocks, and list each block in increasing order. Inclusion-exclusion over missing required descents gives
B_n=sum_{T subset D_n} (-1)^|T| n!/prod_j (t_(j+1)-t_j)!.
Partition nonempty T by its largest cut k. For each k in D_n the earlier cuts are precisely subsets of D_k, and the final block has n-k labels. Therefore
B_n = 1 - sum_{1<=k<n, k in D} binom(n,k) B_k.      (1)
Set B_0=0 for the auxiliary signed series.

First take D purely periodic with residue set S subset Z/LZ. For i,j in Z/LZ define the integer sequence K_ij by K_ij(t)=1 if t>0 and t = j-i mod L, otherwise 0. Every K_ij has constant coefficient zero and satisfies K_ij(t+L+1)=K_ij(t+1) for all t>=0, a monic recurrence of order L+1. Define F_j(n)=B_n if n=j mod L, otherwise zero, including F_j(0)=0. Equation (1) is precisely
F_j = K_0j - sum_{s in S} F_s * K_sj.             (2)
Indeed the right side is supported in residue j; at such an n each summand selects exactly the permissible cuts k<n with residue s. The zero-length exclusion in K prevents a terminal cut and F_s(0)=0 excludes an initial cut.

Restrict (2) to j in S, obtaining the square system M F = g with M_(j,s)=delta_(j,s) 1_H + K_sj and g_j=K_0j. The matrix entries belong to the recurrent subring. Since K_sj(0)=0, the constant coefficient of det M is det I=1. The adjugate identity gives det(M)*F_j=(adj(M)*g)_j. All numerator and denominator sequences in these quotients are monic recurrent by closure. Apply the universal integer Hurwitz quotient theorem from PR #22: every F_j for j in S is eventually periodic modulo m. For j outside S, multiply (2) by det M and substitute the adjugate numerators to obtain a quotient with the same normalized recurrent denominator and recurrent numerator. Thus all F_j are eventually periodic. If S is empty, the matrix determinant is 1 by convention and (2) reads F_j=K_0j, so the same conclusion holds.

Summing the F_j gives eventual periodicity of B_n modulo m. For n>=1, |D_(n+L)|-|D_n|=|S|, so (-1)^|D_n| is periodic with period dividing 2L. The product A_n=(-1)^|D_n| B_n is eventually periodic modulo m.

For an ultimately periodic D, choose a purely periodic set D' agreeing with D beyond K. Let E be their finite symmetric difference and let delta_k=1_D(k)-1_D'(k) for k in E. Define the Hurwitz monomial H_k with coefficient 1 at index k and 0 elsewhere. Then replace g_j in (2) by
g_j=K_0j - sum_{k in E} delta_k B_k (H_k * K_(k mod L),j).
Here B_k are fixed integers given by (1). The correction subtracts or adds exactly the exceptional cuts and is itself monic recurrent: H_k is finitely supported, and the recurrent subring is closed under finite sums and Hurwitz multiplication. The determinant argument is unchanged. The sign (-1)^|D_n| is periodic with period dividing 2L after the exceptional positions. The initial value A_0=1 does not affect eventual periodicity. This proves the theorem for every ultimately periodic signature.

## A131454: direct combinatorial identification (no citation-only EGF assumption)
For the up-up-down-down pattern take L=4 and S={0,3}. Let H_r(x)=sum_{j>=0} x^(4j+r)/(4j+r)! for r=0,1,2,3. We can work over Q[[x]] for the EGF presentation of the preceding integer Hurwitz identities. Then K_00=K_33=H_0-1, K_03=H_3, K_30=H_1. Equations (2) for residues 0 and 3 read
H_0 F_0 + H_1 F_3 = H_0-1,
H_3 F_0 + H_0 F_3 = H_3.
Elimination gives (H_0^2-H_1 H_3) F_3=H_3. The denominator has constant term 1.
H_0=(cosh x+cos x)/2, H_1=(sinh x+sin x)/2, H_3=(sinh x-sin x)/2.
Thus H_0^2-H_1 H_3=(1+cosh x cos x)/2 by cosh^2-sinh^2=1 and cos^2+sin^2=1. For n=4k+3, exactly 2k prescribed descents occur among positions 1,...,n-1, so the sign is positive. Consequently
F_3(x)=sum_{k>=0} A_(4k+3) x^(4k+3)/(4k+3)! = (sinh x-sin x)/(1+cosh x cos x).
This identifies the original combinatorial sequence with the rational formal series in certified PR #23, independently of any assumed literature identity. The proof still requires Lean formalization.

## Finite validation and remaining tasks
Independent Python brute-force checks confirmed the signed recurrence against exact permutation enumeration for all 30 binary patterns of lengths 1 through 4 at n=1,...,7 (210 cases). A131454 matched the certified integer recurrence through the first five coefficients: 1, 71, 45541, 120686411, 908138776681.
This validates the finite computations, not the general theorem or Lean certification.

Lean contract: define exact descent sets of Fin n permutations, prove the increasing-block multinomial count, inclusion-exclusion, largest-cut recurrence, residue-filter convolution, normalized determinant, recurrent closure for matrix determinant/adjugate, and application of integer_hurwitz_quotient_periodic. For A131454 prove the two-equation elimination in Q power series and formally identify the coefficients with seq udEGF. Preserve all prior certified modules, never use sorry/admit/new axioms.

## Prior literature / novelty boundary
- Peter Bala, OEIS A131454, 13 July 2007, https://oeis.org/A131454
- G. Alecci, S. Barbero, N. Murru, Some notes on the algebraic structure of linear recurrent sequences, Ricerche di Matematica 74 (2025), 431–447, https://doi.org/10.1007/s11587-023-00826-5 (Hurwitz product closure).
- B. Shapiro et al., Periodic de Bruijn triangles: exact and asymptotic results, Discrete Mathematics (2005), https://www.sciencedirect.com/science/article/pii/S0012365X05002463 (known generating functions of periodic signatures).
- Modular Periodicity of the Euler Numbers and a Sequence by Arnold, https://arxiv.org/abs/1712.08666 (classical alternating case, earlier periodicity by Knuth and Buckholtz).
- B. Güleç, Modular periodicity of the Euler up/down numbers at odd prime powers, https://arxiv.org/abs/2608.27058 (related but different sequence).
- A Proof of Bala's Congruence Conjectures for A158690, https://arxiv.org/abs/2609.07238 (distinct sequence and method).
A targeted search found related formulae and special cases, but no verified source proving the full ultimately-periodic-signature theorem above. This is not a worldwide priority claim; comprehensive bibliographic and independent mathematical review remain necessary.
