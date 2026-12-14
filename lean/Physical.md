---
title: "Proof map for Section 5"
geometry: margin=24mm
---

This document describes the intermediate module. The follow-up
[Bridges module](Bridges.md) derives the entropy, trial and compactness
inputs used below from more elementary data.

The namespace is Pencil.Physical in [Physical.lean](Physical.lean).
Theorem 4 uses physical_loss and product_basis. Corollary 5 uses
rank_exclusion and uniform_gap. All information quantities in the Lean
interface are in nats. Multiplying the paper's rates, entropy and mutual
information in bits by $\ln 2$ gives this convention.

## A. Columns of the purification

Choose marginal eigenbases of $Q,C$ and restrict $C$ to its support.
The input $x(q,l)$ is the unnormalized $AB$ column of the purification.
The label true has probability $p$. The index $l$ runs over a finite
nonempty set of size $d$ with positive weights $t_l$. The Gram matrix
of the columns represents the $QC$ marginal up to transpose.
Independent states the diagonal Gram identity with entries $p_q t_l$.

Given this identity, normalized proves orthonormality after rescaling.
The same_span lemma handles possible zero vectors in general families.
The theorems sector_size, support_size and sectors_orthogonal give the
two dimensions $d$, total dimension $2d$ and orthogonality. The argument
does not require distinct eigenvalues or normalization of the $t_l$.

## B. Separable residual

The input sep equates two quadratic forms on every vector of $AB$.
One uses the purification columns, the other a finite family of products
with weights absorbed into the factors. Existence of this decomposition
is the finite-dimensional separability input. The kernel lemma identifies
the zero set with the orthogonal complement of the column span.
Theorems equal_support and product_basis then give a linearly independent
family of exactly the support dimension, even for a redundant decomposition.

## C. Trial cost and the cap

The analytic input Trial is the finite-cutoff upper estimate proved on
page 6. Write $y_l=x(1,l)$, $N=\|v\|^2$ for an arbitrary product $v$,
$B=C(\sigma)$, and $e=E_R$. For every $r>0$ the trial cost $c$ satisfies
$$
 e\le c\le B+r^2N-\frac{r^2}{1+rN}
 \sum_l\frac{|\langle y_l,v\rangle|^2}{p\|y_l\|^2+r}.
$$
The paper derives the upper bound by retaining $t\ge r$ in the resolvent
integral. The lower bound follows from separability of the trial state.
Lean quantifies over a real witness $c$. It does not construct the
density operator, its logarithm, or the resolvent integral.

Given $B=e$, cap_of_optimality cancels $r^2$ and uses tail_limit to
pass to $r\downarrow0$. The lemma parseval_sector identifies the resulting
sum with the squared projection norm divided by $p$. Thus the cap
holds for all products, including unnormalized ones.

## D. Rate comparison, rank and uniform gap

The theorem physical_loss takes explicit real inequalities. Its argument
publishedKeyBound denotes $K_D\le E_R^\infty$ from K. Horodecki,
M. Horodecki, P. Horodecki and J. Oppenheim,
[IEEE Trans. Inf. Theory 55, 1898 (2009)](https://doi.org/10.1109/TIT.2008.2009798),
[Theorem 9, Eq. (159) in the preprint](https://arxiv.org/pdf/quant-ph/0506189#page=27).
The other rate inputs are $\Delta_F\le K_D$ and $E_R^\infty\le E_R$.
The comparator and entropy inputs give $E_R\le 2S(Q)-I(Q:C)$,
$I(Q:C)\ge0$ and the Gram identity at zero mutual information.
The variation input gives Trial under that identity. These are local
hypotheses of a conditional theorem. Lean has no definitions of the
operational rates in this development.

Saturation of either $E_R$ or the loss forces optimality and the Gram
identity. The theorem equality_sectors combines A through C.
The lemma small_cover compresses a unit matrix to local supports and
sums the row estimates, giving $1\le mp$. Thus $m=2d$ excludes $d=1$
when $p<1/2$. The theorem rank_obstruction obtains the projection maximum
bound from StageD.maxima and $m>3/p-4$ from StageD.projection_sector.
StageD.maxima also bounds each squared matrix norm ratio by that maximum.

For each state under the rank cap, rank_exclusion rules out equality
for $E_R$. The abstract theorem uniform_gap takes this pointwise
strictness, a compact feasible set and continuous upper bounds that
approximate $E_R$ from above. It extracts a finite subcover by strict
cost sublevel sets and takes the minimum positive margin. The paper
supplies the local dimension reduction, compactness and full-rank
comparator approximation. No continuity of operational rates is needed.

See [the axiom report](physical-verification.txt). A dependency report
lists foundational axioms. The hypotheses above appear in the theorem
types and must be supplied in applications.
