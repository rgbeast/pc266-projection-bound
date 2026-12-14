---
title: "Proof audit for the rank-two projection bound"
date: "14 December 2026"
geometry: margin=24mm
fontsize: 11pt
---

This is a second derivation and a set of internal checks by the same AI assistant. There has been no external review. Below $p=p(E)$, $n=a+b$ and $\|\cdot\|_F$ is the Frobenius norm.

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

The projection bound and the classification are the claims for review. Novelty of the classification has not been established. The PC-266 sector assumptions are external to this note.
