---
title: "The projection norm and the matrix maximum"
subtitle: "A guide to StageD.lean"
geometry: margin=21mm
papersize: a4
fontsize: 11pt
---

## Main result

Work in the complex Euclidean space indexed by pairs of local indices. Let $E$ be a subspace of dimension at least two, $P_E$ its orthogonal projection, and $\mathcal U$ the unit products. The theorem **Pencil.StageD.maxima** proves
$$
 \max_{x,y\in\mathcal U}|\langle x,P_Ey\rangle|
 =\max_{x\in\mathcal U}\operatorname{Re}\langle x,P_Ex\rangle
 =\max_{0\ne Z,\ \mathrm{vec}(Z)\in E}
 \frac{\|Z\|_{\rm op}^2}{\|Z\|_F^2}.
$$
The definition **sOne** takes the supremum of the first set. The theorem supplies an actual greatest element of each of the three sets. It also gives the matrix norm cap with this same constant. The proof uses Mathlib's orthogonal projection.

## Coordinates and conjugation

**tensorCoords** is a complex linear equivalence from the algebraic tensor product to product coordinates, built from the two standard orthonormal bases. The identity **pure_ip** computes the inner product of two elementary tensors as the product of their local inner products. **vec** identifies a rectangular matrix with its entries in this same space. **vec_inner** and **vec_norm** check the Frobenius conventions. In particular
$$
 u\otimes\bar v=\mathrm{vec}(uv^*),\qquad
 \langle u\otimes\bar v,\mathrm{vec}(Z)\rangle=u^*Zv.
$$
Conjugation on the second vector preserves the unit sphere and is its own inverse. The map on elementary tensors is linear in each factor. The lemma **unit_iff** shows that normalizing the two factors separately covers all unit elementary tensors.

## How the maxima are related

For $z\in E$, orthogonality gives $\langle x,z\rangle=\langle P_Ex,z\rangle$. Put $z=P_Ex$. The matrix cap with constant $p$ and the product test give $\|P_Ex\|^4\le p\|P_Ex\|^2$. The proof handles a zero projection separately. Cauchy–Schwarz bounds the two-product amplitude by the same $p$.

Conversely, start with the maximizing Frobenius unit matrix from Stage A. **entry_attained** maximizes $\|Zv\|$ on the unit sphere and takes $u=Zv/\|Zv\|$. Applying Cauchy–Schwarz to the projection of $u\otimes\bar v$ gives the reverse inequality. Using this product in both arguments also attains the two-product maximum.

## Consequences

**projection_bound** proves $(a+b)\|P_E\|_{S(1)}\ge3$. For two-planes, **projection_equality** characterizes equality by the column groups of Stage B. For $a=b=n$ with $3\nmid n$, **square_projection_strict** gives strict inequality. For a $d$-dimensional subspace covered by $m$ products, **projection_sector** gives $2(m-d+2)\|P_E\|_{S(1)}>3$. The physical hypotheses for PC-266 are separate.
