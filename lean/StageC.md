---
title: "Strictness for spaces spanned by products"
subtitle: "A guide to StageC.lean"
geometry: margin=21mm
papersize: a4
fontsize: 11pt
---

## Statements

Let $E\subset M_{a,b}(\mathbb C)$ have dimension $d\ge 2$. Suppose
$$
 E\subseteq \operatorname{span}_{\mathbb C}\{u_i v_i^*:1\le i\le m\},
 \qquad \|Z\|_{\rm op}^2\le p\|Z\|_F^2\quad(Z\in E).
$$
The list can contain dependent or zero products. The definition **products** uses the actual complex span of the outer products. The theorems below are in the namespace **Pencil.StageC**.

* **product_span** gives $2mp>3$.
* **product_attained** constructs a Frobenius unit maximizer $X\in E$ and proves $2m\|X\|_{\rm op}^2>3$ without assuming a cap.
* **sector** strengthens the estimate to $2(m-d+2)p>3$.
* **half_sector** specializes to $m=2d$ and gives $m>3/p-4$.

## Why equality is impossible

**Local dimensions.** Let $A,B$ have columns $u_i,v_i$. By **span_covered** each $Z\in E$ has the form $A\operatorname{diag}(x)B^*$. The spectral projection onto the range of $AA^*$ gives an orthonormal basis matrix $L$ with $\mathrm{rank}(A)$ columns, including when $A$ is singular. Construct $R$ from $B$ in the same way. Compression $Z\mapsto L^*ZR$ preserves rank and Frobenius energy on $E$. Substitution of $Lu,Rv$ into the product tests preserves their bound.

**Rigidity.** Stage A applied to a compressed orthonormal pair gives
$$
 3\le(\mathrm{rank}(A)+\mathrm{rank}(B))p\le 2mp .
$$
If $2mp\le3$, both ranks are $m$. For any nonzero $Z\in E$, normalize it and complete it to an orthonormal pair in $E$. Stage B applied after compression gives the cubic identity. The trace of the compressed Gram matrix then gives $p\,\mathrm{rank}(Z)=1$. This is **compressed_rigidity**.

**A rank change.** Full column rank gives left inverses for $A,B$, so the rank of each slice equals the support size of its coefficient vector. Take orthonormal slices $X,Y$ with coefficients $x,y$. Every $Y-tX$ is nonzero. Choose $i$ with $x_i\ne0$. At $t=y_i/x_i$ coordinate $i$ vanishes. Choose $w$ outside the finite set of ratios $y_j/x_j$ for $x_j\ne0$. Every nonzero coordinate at $t$ survives at $w$, and coordinate $i$ returns. Thus the rank increases, contradicting rigidity.

## The sector estimate

Discard $d-2$ indices. Write $U$ for the span of the discarded products and $V$ for the remaining span. Since $E+V\subseteq U+V$ and $\dim U\le d-2$, the dimension formula gives $\dim(E\cap V)\ge2$. Apply **product_span** to this intersection. The proof assumes no physical model. Applying the estimate to PC-266 requires establishing the product cover and the norm cap in that setting.
