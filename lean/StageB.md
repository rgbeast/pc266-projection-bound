---
title: "Equality in the matrix bound"
subtitle: "A guide to StageB.lean"
geometry: margin=24mm
fontsize: 11pt
---

## What Lean proves

Let $E$ be a complex two-plane of $a\times b$ matrices, and fix $p$ with
$(a+b)p=3$. The theorem **Pencil.StageB.equality_iff** proves that
$$
 \|Z\|_{\rm op}^2\le p\|Z\|_F^2\quad\text{for all } Z\in E
$$
holds precisely when $E$ has the common-parameter row and column form of Theorem 1.
By **StageA.attained**, this cap is equivalent to equality for the maximum.
The code uses Mathlib's operator and Frobenius norms. The only import is StageA.

Several consequences hold for any dimension at least two under the same cap and equality of constants.

* **all_cubic** gives $XX^*X=p\|X\|_F^2X$ for every $X\in E$.
* **constant_rank** proves $p\,\mathrm{rank}(X)=1$ and $3\,\mathrm{rank}(X)=a+b$ whenever $X\ne0$. It uses Mathlib's matrix rank.
* **square_dvd** gives $3\mid n$ when $a=b=n$. Without assuming a cap, **square_strict** finds a Frobenius unit matrix with $2n\|X\|_{\rm op}^2>3$ whenever $3\nmid n$.

## How to read the normal form

The code records the columns of the two unitary matrices in three groups each. The predicate **Ortho3** says that each group has identity Gram matrix, different groups are mutually orthogonal and their range projections sum to the identity. Empty groups are allowed.

In **Blocks**, write $L,R$ for the central groups on the left and right, with $h,k$ columns. The two slices are $X,Y$. Set
$$
 U=XR,\quad V=YR,\qquad S=X^*L,\quad T=Y^*L.
$$
The groups are $(L,U,V)$ on the left and $(R,S,T)$ on the right. **Ortho3.size** gives $a=h+2k$ and $b=k+2h$. The two remaining equations in **Blocks** are
$$
 X=LS^*+UR^*,\qquad Y=LT^*+VR^*.
$$
Thus the coordinates of $zX+wY$ in these bases are
$$
 \begin{pmatrix}
 0&zI_h&wI_h\\ zI_k&0&0\\ wI_k&0&0
 \end{pmatrix}.
$$
Reading the columns by index gives $h$ row blocks and $k$ column blocks with the same $z,w$. The theorem **spans** ensures that every member of $E$ occurs and every combination lies in $E$. The index sets for $L,R$ are subtypes of the original finite sets.

\newpage

## From equality to the two bases

**Compression.** Start with a Frobenius orthonormal pair. Denote its Hermitian dilations by $F,G$ and diagonalize $F$ with eigenvalues $d_i$. Both energies are two. The lemma **tail** bounds the energy lost by restricting $G$ to the nonzero support of $d$ by twice $p$ times the number of omitted indices. Thus, writing $D$ and $B$ for the compressed matrices of size $r$,
$$
 2(rp-\|D\|_F^2)\le\|B\|_F^2 .
$$
This avoids a limiting argument at zero eigenvalues.

**Saturation.** Put $A=D^2$, $M=BD$, $C_{ij}=M_{ij}/(d_i^2+d_j^2)$ and $H=pI-A$. The two tests use $C+C^*$ and $\mathrm i(C^*-C)$. The lemma **exact_gain** evaluates their total slack as $2(rp-\|D\|_F^2)-\|B\|_F^2$. Each slack is nonnegative. Hence both vanish. The lemmas **residual** and **variational_eq** turn scalar equality into vector equations on every eigenvector. Together they imply
$$
 M(C+C^*)=H,\qquad M(C^*-C)=H .
$$
So $MC=0$, $MC^*=H$ and $MH=0$. If $d_j^2\ne p$, column $j$ of $B$ vanishes. Hermiticity makes row $j$ vanish too, contradicting $MC^*=H$. Consequently $D^2=pI$ and $B=0$. Undoing the compression and the change of basis gives $F^3=pF$ and $FGF=0$.

**The common projection.** Apply the cubic identity to the sum and difference of the original slices. After scaling both dilations by $1/\sqrt p$, reuse the letters $F,G$. Now $F^3=F$, $FGF=0$, $F^2G+GF^2=G$, and the swapped identities hold. Let
$$
 W=F^2+G^2-I,\qquad C=G^2F^2.
$$
The lemma **split_dil** proves $C=W$ by showing $\|C-W\|_F^2=0$ using the two traces. It follows that $W$ is an orthogonal projection. The subspaces $\mathrm{ran}(W)$, $F\,\mathrm{ran}(W)$ and $G\,\mathrm{ran}(W)$ are mutually orthogonal and exhaust the dilation space. The projection $W$ is block diagonal. **frame** chooses orthonormal columns for its two diagonal blocks. **blocks_of_split** converts the projection identities into **Blocks**.

**Converse.** For $Z=zX+wY$ and $q=|z|^2+|w|^2$, **block_norms** computes $ZZ^*Z=qZ$ and $\|Z\|_F^2=q(h+k)$. Applying the operator norm identity $\|P^*P\|=\|P\|^2$ to $P=Z^*Z$ gives $\|Z\|_{\rm op}^2\le q$. This proves the cap, including $Z=0$.

The proof concerns the matrix formulation. The passage to a tensor projection, the strict product-span corollary and the sector assumptions for PC-266 are outside this module.
