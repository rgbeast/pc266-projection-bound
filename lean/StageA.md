# The verified inequality

The two entry points in [StageA.lean](StageA.lean) work for arbitrary finite row and column index types. Let $E$ be a complex subspace of rectangular matrices of dimension at least two. Write $a,b$ for the cardinalities. The Lean definitions spectralNorm and frob use Mathlib's L2 operator norm and Frobenius norm, respectively.

* **stageA** proves that if $\|Z\|_{\rm op}^2\le p\|Z\|_F^2$ for every $Z\in E$, then $3\le(a+b)p$. Even $p\ge0$ is derived.
* **attained** uses only the dimension hypothesis. It constructs $X\in E$ of Frobenius norm one such that every $Z\in E$ satisfies $\|Z\|_{\rm op}^2\le\|X\|_{\rm op}^2\|Z\|_F^2$ and $3\le(a+b)\|X\|_{\rm op}^2$. Thus the constant in this statement is the actual maximum.

## Proof map

**From norms to products.** The proof uses two_vectors to construct a Frobenius orthonormal pair $X,Y$ by orthogonalization. The entry_bound lemma uses Cauchy–Schwarz and the operator norm on Euclidean space. Applying the hypothesis to the linear combination with coefficients $\overline{u^*Xv},\overline{u^*Yv}$ gives
$$
 |u^*Xv|^2+|u^*Yv|^2\le p\|u\|^2\|v\|^2.
$$
The case of zero total overlap is separate. The compactness step in attained maximizes the continuous spectral norm on the Frobenius unit sphere in $E$ and rescales nonzero matrices.

**Dilation.** Replace $X,Y$ by the Hermitian matrices
$$
 F=\begin{pmatrix}0&X\\X^*&0\end{pmatrix},
 \qquad G=\begin{pmatrix}0&Y\\Y^*&0\end{pmatrix}.
$$
The lemma test_dil combines the two block contributions by a scalar Cauchy–Schwarz estimate. Both squared Frobenius norms are two. Conjugate both by the eigenvector unitary of $F$, preserving the test and both energies. Write $F=\operatorname{diag}(d_i)$ in these coordinates, $N=a+b$.

**Shift.** Fix $e>0$. Put $B=F+\mathrm i e I$, $A=B^*B=\operatorname{diag}(w_i)$ with $w_i=d_i^2+e^2$, and $M=GB$. For unit $u$ take $v=Bu$, $\alpha=\|v\|^2>0$. The real part of $u^*Fv$ equals $\alpha-e^2$. Hence
$$
 (\alpha-e^2)^2+|u^*Mu|^2\le p\alpha .
$$
For either component $c$ of $u^*Mu$, completing the square gives
$$
 2tc-t^2\alpha\le p+2e^2-\alpha\qquad (t\in\mathbb R).
$$
This avoids choosing $X$ of maximal rank, even if $F$ has a nonzero kernel.

\newpage

**Trace tests.** For every Hermitian $L$, sum in an orthonormal eigenbasis with $t$ the corresponding eigenvalue. The lemma variational derives both inequalities
$$
 2f(\operatorname{tr}(ML))-\operatorname{tr}(LAL)
 \le N(p+2e^2)-\operatorname{tr}A,
 \qquad f\in\{\operatorname{Re},\operatorname{Im}\}.
$$
The code takes real parts of the Hermitian traces explicitly. Put $C_{ij}=M_{ij}/(w_i+w_j)$ and use $L=C+C^*$ for the real part and $L=\mathrm i(C^*-C)$ for the imaginary part. The scalar identities gain and coeff give the contribution of the ordered pair $i,j$ to the sum of the left sides:
$$
 \frac{2|G_{ij}|^2 w_j}{w_i+w_j}.
$$
Here $|M_{ij}|^2=|G_{ij}|^2w_j$. Interchanging the indices and using $|G_{ij}|=|G_{ji}|$ gives total $\|G\|_F^2$ by balance. Consequently
$$
 \|G\|_F^2\le 2(Np-\|F\|_F^2)+2Ne^2 .
$$
If the inequality with $e=0$ failed by a gap $g>0$, diagonal_bound would take $e=\sqrt{g/(2N+1)}$ to get a contradiction. Substituting both energies gives $3\le Np$.

## Scope of verification

The formal result is the matrix inequality and existence of a maximizer. The identification with the projection norm via vectorization, the equality classification, the strict product-span corollary and the quantum-information application remain outside Stage A. The earlier conditional proofs in Pencil.lean are separate. No formal step in StageA.lean imports that file or depends on its trace certificates.
