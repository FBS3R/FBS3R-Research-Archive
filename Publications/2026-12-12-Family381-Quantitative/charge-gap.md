# Charge Isolation and Quantitative Defect Control near a Four-Dimensional Scalar-Curvature Threshold

FBS3R/APEX research note (AI-assisted), 12 December 2026.

**Status:** conditional analytic technical note; Lean candidates not yet executed; not peer reviewed. No independent proof of the geometric identity or priority claim.

## Source and assumptions

For an ordinary solution at charge $q\le q_*=(-1,-1,-1,0)$ componentwise, use the notation of the cited preprint. Set $d=\sum_i(q_{*,i}-q_i)\in\mathbb N$, $u=|\psi|^2$, $s=R_g^-$, $S=\int s^2\,dV_g$, $C=\pi^2$. Abbreviate the nonnegative defect quantities as

$$F=\|F^-\|_2^2,\quad G=\|\nabla_A\psi\|_2^2,$$

$$H=\int(|\mu(\psi)|^2-u^2/24)\,dV_g,\quad T=\int R_g^+u\,dV_g,\quad U=\int(u-3s/2)^2\,dV_g.$$

The source's moment inequality ensures $H\ge0$. The scalar-defect identity in the source gives

$$\frac3{32}S-12C=4Cd+F+\frac G2+H+\frac T8+\frac U{24}.$$

We take this equality and nonnegativity as hypotheses, rather than re-proving the gauge-theoretic ingredients.

## Theorem 1: integral charge gap

$$S\ge128\pi^2+\frac{128}{3}\pi^2d.$$

If $S<512\pi^2/3$, every such solution has $q=q_*$. A charge deficit $d\ge1$ forces $\|R_g^-\|_2\ge8\sqrt2\pi\sqrt{4/3}$. This lower bound does not assert attainability at the next charge.

**Proof.** Discard the nonnegative continuous defects from the identity and multiply by $32/3$. If $d\ge1$, the lower bound is $512C/3$, a contradiction to the strict threshold. Thus $d=0$; each nonnegative integer coordinate deficit vanishes.

## Theorem 2: simultaneous defect control

If $S\le128\pi^2+\delta$, then

$$4\pi^2d\le3\delta/32,\quad F\le3\delta/32,\quad G\le3\delta/16,$$

$$H\le3\delta/32,\quad T\le3\delta/4,\quad U\le9\delta/4.$$

**Proof.** The weighted sum of the six nonnegative terms equals $3(S-128\pi^2)/32$. Each is bounded by the total, hence dividing by its positive coefficient yields the estimates.

If $0\le\delta<128\pi^2/3$, the charge is isolated. Along a sequence with $S\to128\pi^2$ the continuous defects vanish in their respective integrated norms and the charge deficit eventually vanishes, whenever the requisite ordinary solutions exist. These controls do not establish pointwise convergence, compactness of metrics, or attainment/nonattainment of the exact Yamabe invariant. The nonzero degree provides existence under the source's hypotheses. No physical spacetime consequence is asserted.

## Verification

[ChargeGap.lean](ChargeGap.lean) has three Lean candidates on real scalar variables and a natural number deficit; the identity is a literal hypothesis, not a geometric theorem supplied by this module. The local rational regression tested 1,200 fixtures. No fresh Lean build was possible here. These are elementary consequences of attributed work, not a new independent exotic-sphere proof.

## Reference

OpenAI, [Polynomial monopole degrees and infinitely many exotic four-spheres](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026), 4 December 2026, D-thm.tex, scalar-defect identity in the monopole corollary.
