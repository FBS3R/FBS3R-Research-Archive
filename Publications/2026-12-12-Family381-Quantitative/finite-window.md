# Finite-Window Separation of Connected-Sum Powers from Polynomial Monopole Degrees

FBS3R/APEX research note (AI-assisted), 12 December 2026.

**Status:** self-contained analytic algebraic argument; conditional geometric application; Lean candidates not yet executed. Not peer reviewed. No worldwide priority claim.

## Abstract

A rational polynomial of degree $d\ge1$ separates its integer translates by a window of $d$ evaluations; this uniform count is optimal. A stability inequality controls separation under entrywise errors. We apply the result conditionally to the published monopole degree theorem, rather than claiming an independent exotic sphere construction.

## Theorem 1: finite-window separation and stability

Let $P\in\mathbb Q[x]$ have degree $d\ge1$, leading coefficient $c\ne0$, and $A=d!c$. Write $\Delta f(n)=f(n+1)-f(n)$. Then $\Delta^{d-1}P(n)=An+B$ for some constant $B$, because taking one forward difference reduces degree by one and multiplies the leading coefficient by the previous degree.

For $V(n)=(P(n),\ldots,P(n+d-1))$ and nonnegative integers $n,m$,

$$|A|\,|n-m|\le 2^{d-1}\|V(n)-V(m)\|_\infty.$$

**Proof.** By induction and Pascal's identity, $\Delta^k f(n)=\sum_{j=0}^k(-1)^{k-j}\binom{k}{j}f(n+j)$. The absolute coefficients sum to $2^k$. Apply the triangle inequality to the difference of the windows at $n,m$, with $k=d-1$, and use $\Delta^{d-1}P(n)-\Delta^{d-1}P(m)=A(n-m)$. In particular $V$ is injective. For a known calibrated polynomial, replacing each window value by an observation of error at most $\delta$ in the affine reconstruction formula gives a multiplicity error at most $2^{d-1}\delta/|A|$. If strictly below $1/2$, rounding recovers the integer. The coefficient $2^k$ is sharp for arbitrary errors: choose their signs to agree with the alternating binomial coefficients. This is not a stochastic error claim.

## Theorem 2: optimality

No uniform window shorter than $d$ consecutive evaluations separates all integer translates for all rational polynomials of degree $d$.

**Proof.** Choose $Q(x)=\prod_{j=0}^{d-2}(x-j)$, with the empty product equal to one. The map $P\mapsto P(x+1)-P(x)$ from polynomials of degree at most $d$ to polynomials of degree at most $d-1$ is surjective: the images of $x,x^2,\ldots,x^d$ have successive degrees and leading coefficients $1,\ldots,d$. Choose $P$ with $\Delta P=Q$; it has degree $d$. For $j=0,\ldots,d-2$, $P(j+1)=P(j)$, so windows at zero and one of length $d-1$ coincide. For $d=1$ the empty window is vacuous.

## Conditional geometric consequence

Write $X_n=M\#(\#^n E)$ for oriented diffeomorphism classes. Assume the monopole degree theorem and companion nonzero count give a rational invariant $\nu$ for which $P(n)=\nu(X_n)$ is nonconstant polynomial. Equality of $X_n$ and $X_m$ implies equality after adding $j$ copies of $E$. Hence the first $d$ degree values coincide, and Theorem 1 forces $n=m$. This finite proof replaces the eventual-periodicity argument; it assumes neither cancellation nor monotonicity of $P$. The degree and leading coefficient are model-dependent and are not computed here. The invariant is oriented; an orientation-blind conclusion requires the separate at-most-two-to-one argument of the source. No bound on complexity of computing the geometric invariant is asserted.

## Verification

The Lean candidates in [FiniteWindow.lean](FiniteWindow.lean) cover five elementary declarations: window bound, affine recovery from constant next difference, exact and robust separation, and orbit injectivity. They are **not kernel-verified**. The bridge from polynomial degree to constant next difference and the optimality argument above are analytic. The regression tested 1,200 polynomial pairs of degrees 1–12. Neither the tests nor the elementary proofs verify the geometric premises.

## References

1. OpenAI, [Polynomial monopole degrees and infinitely many exotic four-spheres](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026), 4 December 2026, theorem D:poly and main theorem proof in D-thm.tex.
2. OpenAI, [The exact Yamabe invariant of an exotic four-sphere](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026), 4 December 2026.
