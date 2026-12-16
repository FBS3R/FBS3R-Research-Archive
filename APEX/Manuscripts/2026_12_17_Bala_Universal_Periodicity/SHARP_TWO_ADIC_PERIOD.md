# Sharp 2-adic period (analytic addendum to APEX-PXP-16)

For every r>=1 the exact minimal eventual period of A131454 modulo 2^r is 2^(r-1). It is also the minimal pure period.

Proof. The main draft gives pure period T=2^(r-1). For r=1 the conclusion follows. For r>=2 put H=T/2=2^(r-2), K=4H=2^r. As in the main proof write w_j=2*(-4)^(j-1) and use Vandermonde.

For j>=2 and 1<=i<=min(4j,K), v_2(binomial(K,i)) >= r-v_2(i). Since 4j<=2^(2j-1) for j>=2, v_2(i)<=2j-1=v_2(w_j). Therefore w_j*(binomial(N+K,4j)-binomial(N,4j)) vanishes modulo 2^r.

For j=1 the terms i=1,2,3 in Vandermonde, multiplied by w_1=2, also vanish modulo 2^r. The term i=4 is 2*binomial(K,4), with valuation exactly r-1: binomial(2^r,4)=2^r*(2^r-1)*(2^r-2)*(2^r-3)/24, and v_2(2^r-2)=1. Thus
2*(binomial(N+K,4)-binomial(N,4)) = 2^(r-1) mod 2^r
for every N>=0.

Take N=3 in these coefficient congruences. In the recurrence for a(H), every term with j>=2 vanishes mod 2^r, since binomial(3,4j)=0. The j=1 term equals 2^(r-1)*a(H-1) mod 2^r, and all a(k) are odd from the integral recurrence. Hence
a(H)=1+2^(r-1) mod 2^r, whereas a(0)=1.
So H is not a pure period. Because T is a pure period, any eventual period is also a pure period (shift both sides by a sufficiently large multiple of T). The smallest pure period divides T by Euclidean division: if T=q*d+s and both T,d are periods, then a(n+s)=a(n+s+qd)=a(n+T)=a(n), so s=0 by minimality of d. Every proper divisor of the power of two T divides H. If d<T then H would be a period, contradiction. Therefore d=T.

Status: analytical only. Add to Lean contract; do not certify before a kernel check. This result is independent of the mod-1000 polynomial.
