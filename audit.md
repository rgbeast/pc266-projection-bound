---
title: "Proof audit for the rank-two projection bound"
date: "14 December 2026"
geometry: margin=24mm
fontsize: 11pt
---

This is a second derivation and a set of internal checks by the same AI assistant. This audit covers the original projection proof and the additional physical application. Below $p=p(E)$, $n=a+b$ and $\|\cdot\|_F$ is the Frobenius norm.

## A second derivation by Hermitian dilation

Choose a Frobenius unit matrix $X$ of **maximal rank in the plane**, and complete to an orthonormal basis $X,Y$. Set
$$
 F=\begin{pmatrix}0&X\\X^*&0\end{pmatrix},\qquad
 G=\begin{pmatrix}0&Y\\Y^*&0\end{pmatrix}.
$$
Every combination $zF+wG$ has squared operator norm at most $p(|z|^2+|w|^2)$. The upper block uses $z,w$ and the adjoint of the lower block uses their conjugates. In particular for unit $u$, writing $\alpha=\|Fu\|^2$ and $m=u^*GFu$, we have $|m|^2\le\alpha(p-\alpha)$ by testing against $Fu/\sqrt\alpha$ when $\alpha>0$. If $\alpha=0$, then $m=0$.

For real $t$ one has $2t\operatorname{Re}m-t^2\alpha\le p-\alpha$ by completing the square, likewise for the imaginary part. Apply these inequalities in eigenbases of arbitrary Hermitian $H,K$ with $t$ equal to the respective eigenvalues. Adding and putting $C=H+\mathrm iK$ gives, for every complex $C$,
$$
 2\operatorname{Re}\operatorname{tr}(C^*GF)
 -\tfrac12(\|CF\|_F^2+\|FC\|_F^2)
 \le 2(np-\operatorname{tr}F^2).
$$
Here $C^*C+CC^*=2(H^2+K^2)$, so there is no commutativity assumption.

In a diagonal basis of $F$ let $f_i$ be its real eigenvalues and $g_{ij}$ the entries of $G$. Choose $C_{ij}=2g_{ij} f_j/(f_i^2+f_j^2)$ with zero for a zero denominator. The left side becomes
$$
 \sum_{f_i^2+f_j^2>0}\frac{2|g_{ij}|^2 f_j^2}{f_i^2+f_j^2}
 =\sum_{f_i^2+f_j^2>0}|g_{ij}|^2
$$
by Hermitian symmetry. The compression of $G$ to $\ker F$ is zero. Indeed in singular coordinates of $X$, any nonzero entry of the lower right block of $Y$ would give an enlarged minor of $X+tY$ with nonzero linear term, contradicting maximal rank. This argument also covers rectangular matrices.

Thus the left side is $\|G\|_F^2=2$ and $\operatorname{tr}F^2=2$, proving $np\ge3$. This derivation bypasses the common-block tail estimate. It shares the elementary product test with the main proof. It does not by itself establish the equality classification.

\newpage

## Audit of the equality argument

1. **Every test must saturate.** For any orthonormal basis $X,Y$ of the plane the difference between the two sides of the claimed bound is the sum of nonnegative terms. These are the squared norm of $W$, the unused row and column budgets, and half the sum of the four eigenbasis cost slacks. Thus this argument works for each $X$ separately, including rank-deficient choices.
2. **Complex signs.** For the imaginary Hermitian part, equality forces $u^*Mu=\mathrm i t\alpha$. The maximizing combination is $X-\mathrm i tY$. The equations $ML_R=G$ and $ML_I=\mathrm i G$ therefore imply $MT=0$ and $MT^*=2G$, now using the paper's notation.
3. **No cancellation by a singular matrix.** Taking adjoints gives $TM^*=2G$. Associativity yields $MG=0$. The adjoint pair's weighted diagonal test excludes a vanishing column when $\lambda_j\ne p$. No inverse of $M$ or $T$ occurs.
4. **Classification.** Once $B=W=0$ and $D=\sqrt p I$, row and column norm saturation implies the two scaled outer blocks are a coisometry and an isometry. The equation for the polynomial in $t,\bar t$ can be tested on $t=e^{\mathrm i\theta}$. Its second Fourier coefficient is $Y_0X_0^*Y_0$, hence $V_0U_0=0$. Orthogonality of the two ranges and $h+k=s$ give exactly the claimed normal form. Both extreme cases $h=0$ and $k=0$ are allowed.
5. **Product span.** Invertible local basis changes need not preserve operator norms. The corollary uses those changes only after equality gives constant rank. Rank is preserved. A two-plane cannot have constant nonzero rank in a diagonal space, since a nonzero coordinate functional has a one-dimensional kernel over the complex numbers.

## Computational coverage

The numerical script repeats the block test on 500 complex pairs of specified first-slice ranks. Its separate dilation routine constructs actual coefficient witnesses, including both conjugate choices. It checks 140 generic cases and 54 randomly rotated equality types. For each equality case, recover_blocks uses only the rotated pair to recover both orthonormal bases and compares the two transformed slices with their canonical forms. This includes empty row or column groups. The skew example uses an exact symbolic characteristic polynomial. These are regression tests, not proofs by exhaustion.

StageA.lean verifies the matrix inequality from the operator and Frobenius norms and proves existence of a maximizer. It replaces the maximal-rank step above by an imaginary shift. StageB.lean proves the equality classification by compressing to the nonzero spectrum and constructing two orthonormal bases from a common projection. The reverse implication uses the cubic identity and the operator norm of the Gram matrix. See lean/StageA.md and lean/StageB.md. StageC.lean proves strictness for a product span by finding two nonzero slices of different ranks under the equality hypothesis. It also checks the sector dimension argument for a possibly redundant family. Exact tests in check.py cover two rank drops and all 22 deletions for sectors of dimensions two through four in a list containing repeated and zero products. See lean/StageC.md. The earlier conditional proofs in Pencil.lean are independent.

StageD.lean constructs the tensor coordinate map and uses Mathlib's orthogonal projection. It proves equality of the three attained maxima, including the supremum taken over two independently chosen product vectors. The numerical test constructs explicit projection matrices and checks 162 product expectations against squared singular values. See lean/StageD.md.

## Revision for PC-266

Theorem 4 derives the hypotheses used by the earlier conditional bound. At equality the purifier is independent of the discarded qubit. The Schmidt expansion gives two orthogonal sectors of equal rank. Separability supplies a spanning set of product vectors even for a singular residual. Selecting a basis requires no product spectral decomposition.

The singular comparator test uses only additions of product projectors, followed by normalization. For a fixed label of weight $p$ and a purifier eigenvalue $t$, the diagonal input weight is $pt$ and the comparator eigenvalue is $p^2t$. The integral of $pt/(p^2t+x)^2$ from zero to infinity is $1/p$. The kernel contributes nothing because the input support is covered. The two-product span rules out sector dimension one by Schmidt rank.

Corollary 5 uses upper semicontinuity of the one-copy relative entropy upper bound. No continuity of operational rates or explicit size of the uniform gap is assumed. Physical.lean checks the finite-cover argument given a compact model and continuous approximating costs. It also derives the sector dimensions and product basis from purification and separability data. The conditional rate theorem uses the published key bound, entropy inputs and the trial estimate on page 6. The code checks the limit of finite sums after the cutoff, while the logarithm and resolvent calculations are analytical. See lean/Physical.md for the full list of hypotheses.

The extension Bridges.lean derives the entropy facts by a weighted scalar Klein inequality. It proves the same cutoff estimate as the resolvent calculation using three spectral moments of the rank-one perturbation. Zero eigenvalues are handled by orthogonality to the update and the old positive eigenvectors. The compact model includes zero purifier weights. Removing the corresponding columns leaves both the residual and the qubit marginal unchanged. The proof of the common margin checks continuity and white-noise approximation. The variational comparisons are inputs to this intermediate module. See lean/Bridges.md.

Variation.lean defines $E_R$ in spectral coordinates. Normalizing the comparator preserves the cost and support. In the block comparisons, a zero eigenvalue forces every input column to have zero weight there. The code also derives equality of complementary spectral entropies, including at degeneracies. The perturbation and white-noise comparisons follow from the spectral infimum and the separable cone. Theorem uniform applies to $E_R$ on the fixed model. The operational interpretation of the rate bounds is analytical. Reduction.lean supplies the dimension reduction. See lean/Variation.md.

## Response to the [editor's request](https://github.com/OpenRSI-Foundation/physics-commons/issues/923#issuecomment-7701972484)

* Page 5 defines the loss by partial trace and the sectors by conditional blocks. The restriction to separable residuals and the nonuniform full-rank spectrum are explicit. Theorem 4 treats both rates.
* Pages 5–6 derive independence at equality, then orthogonality, dimension $d$, the $2d$ product basis and the squared Schmidt bound $p$. The basis products need not be orthogonal. Corollary 3 on page 4 supplies the strict inequality after the dimension argument on page 6.
* Page 7 turns the obstruction into a uniform loss gap under a rank cap. No example attaining the ceiling in the restricted class is claimed.
* Page 8 and lean/Variation.md distinguish the operational comparisons from the formal spectral theorem. Reference [5], Theorem 9, supports only the regularized upper bound. The adjacent comparisons have separate arguments on page 5. The comparison with Titov on page 7 is contextual and supplies no hypothesis of Theorem 4.
