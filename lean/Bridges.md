---
title: "Spectral proofs for the one-qubit loss bound"
geometry: margin=24mm
---

The follow-up module [Variation](Variation.md) supplies the variational
hypotheses of this intermediate module from a spectral definition of
relative entropy of entanglement.

This supplement maps Section 5 to the Lean module Pencil.Bridges.
All logarithms in the formal statements are natural. We use finite
spectral data, allowing zero eigenvalues. All cost comparisons use the
same unit.

## E. Partial traces

Write $x(q,l)$ for the $AB$ amplitudes in the product eigenbasis of
the discarded qubit $Q$ and purifier $C$. Starting with the projector
onto the pure amplitude array, left and right sum over one repeated
index. The resulting matrices are the Gram matrix on $QC$ and the
residual on $AB$. The latter is positive semidefinite with trace
$\sum_{q,l}\|x(q,l)\|^2$. Tracing first $C$ and then $Q$ yields this
same residual. Equality with a finite mixture of product projectors
implies the quadratic-form identity used in Physical.product_basis.
Theorem purification constructs a purification of any positive trace-one
matrix from the spectral theorem. Theorem qubit_loss works in the
chosen marginal eigenbases and takes the amplitudes and a finite
product decomposition as its input. The supplied matrices represent
the same physical state in these bases. The module does not implement a
change of local basis for an operational protocol.

## F. Entropy and equality

Take a spectral decomposition $U\,\mathrm{diag}(d)U^*$ of the Gram
matrix. Let $w_{ql}=p_q t_l>0$ be the product of the marginal spectra,
restricting $C$ to its support. Then
$$
 I(Q:C)=\sum_{z,j}|U_{zj}|^2
 (d_j\ln d_j-d_j\ln w_z+w_z-d_j).
$$
Here $0\ln 0=0$. Each bracket is nonnegative, with equality only at
$d_j=w_z$. At zero mutual information the equality holds at each
nonzero entry of $U$. The resolution of the identity now gives the
diagonal product Gram matrix, even in degenerate eigenspaces.

For the product comparator use the joint diagonal of the input in
marginal eigenbases. Summing the log of the product eigenvalues gives
the two marginal entropies after reversing sign. The calculation uses
zero weights on the kernel. The input initialCost uses the joint weights
$r_{qj}=d_j\sum_l|U_{(q,l),j}|^2$. The proof constructs this array,
derives its marginals and its support property, and computes the cost
$S(Q)+S(QC)-S(C)$. Interpreting this spectral expression as the cost
of the product comparator uses purity across the complementary cuts.
The variational comparison with this cost is an explicit hypothesis.

## G. A finite alternative to integrating the resolvent

Work on the positive support of the perturbed label-one block
$B=A+zz^*$, with $A=pR$, $z=rv$, $N=\|v\|^2$. Use an eigenbasis of
$B$ with positive eigenvalues $b_j$. An old unit eigenvector $u$ of
eigenvalue $a>0$ lies in this support. Missing dimensions can be padded
by coordinates with $u_j=z_j=0$ and $b_j=1$. Put
$w_j=|u_j|^2$ and $\delta=|z^*u|^2$. In these coordinates
$(b_j-a)u_j=z_j(z^*u)$, $\|z\|^2=r^2N$, and $B\ge zz^*$.
Theorems block_exists and block_update obtain these Update identities
by diagonalizing the actual matrix $pR+zz^*$ and applying its bilinear
form to the old eigenvectors. The form evaluated on arbitrary vectors
gives the order inequality. On a zero eigenspace the order inequality
forces the component of $z$ to vanish, and the eigenvector equation
forces that of $u$ to vanish. The function pad then replaces zero by
one for the logarithm. Multiplication by $\bar u_j$, taking
squared moduli, and testing the order inequality on $B^{-1}z$ give
$$
 \sum_j w_j(b_j-a)=\delta,\qquad
 \sum_j w_j(b_j-a)^2=\delta r^2N,\qquad
 \sum_j w_j(b_j-a)^2/b_j\le\delta .
$$

For $b>0$, apply $\ln x\le x-1$ to $(a+r)/(b+r)$ and
$a(b+r)/(b(a+r))$. This gives
$$
 (a+r)\ln(b/a)\ge b-a-\frac{(b-a)^2}{b+r}+r(1-a/b).
$$
For $t=rN$, the inequality
$$
 \frac1{b+r}\le\frac{t^2/b+1/r}{(1+t)^2}
$$
follows by expanding $(b-rt)^2\ge0$. The three moment bounds give
$\sum_j w_j(1-a/b_j)\ge0$ and
$\sum_j w_j(b_j-a)^2/(b_j+r)\le\delta t/(1+t)$.
Consequently
$$
 \sum_j w_j\ln(b_j/a)\ge\frac{\delta}{(a+r)(1+rN)} .
$$
Taking $u=y_l/\|y_l\|$ and $a=p\|y_l\|^2$, multiply by
$\|y_l\|^2$ and sum over $l$. Using $\ln(1+r^2N)\le r^2N$ recovers
the cutoff estimate on page 6. The theorem trials_of_feasible constructs the spectral data
required by Trials. The remaining Feasible hypothesis states that
$E_R$ is bounded above by the normalized comparator cost written in
the perturbed eigenbasis. It is required only in the independent
case. The comparison uses the exact logarithmic cost, prior to the
cutoff bound or any optimality inference. No differential calculus at a singular matrix is required.

## H. A uniform margin

Theorem local_supports constructs local subspaces of dimensions at most
$m$ from a product decomposition of the residual. In fixed dimensions,
compact_model describes the following set of purification arrays.

* Each column has norm at most one. The qubit marginal is fixed in its
  eigenbasis and the purifier marginal is diagonal.
* The residual is the sum of projectors onto $M$ columns of norm at most
  one. This includes rank-deficient arrays by zero padding.
* It is also a sum of $L$ product projectors, with the local factors
  of norm at most one. Weights can be absorbed in one factor.

The last two conditions use closed images of compact balls under
continuous maps. Theorem model_rank obtains the rank cap. On the
boundary, trim_qubit and trim_residual remove zero purifier weights
without changing either marginal. Theorem model_strict applies the
one-state result after this restriction and rules out saturation.

For a fixed comparator eigenvector, diagonalWeight is the sum over
purifier labels of squared overlaps with the input columns on $QAB$.
These weights and the spectral entropy are continuous, including at
zero. Theorems white_noise and approx_cost prove convergence of the
cost when the comparator is mixed with the maximally mixed state.
The kernel terms have zero weight for finite cost. Theorem qubit_uniform
combines pointwise strictness with compactness and these approximations
to give a single positive margin for the model. The same margin applies
to each rate bounded by the relative entropy of entanglement.

## Exact boundary of the verification

* qubit_loss uses the rate comparisons in Physical.md, including the
  published key bound. Its variational argument gives the two cost
  comparisons described in F and G for each spectral decomposition.
  The code derives nonnegativity, the zero-information implication and
  the finite-cutoff upper estimate. These were hypotheses in Physical.
* qubit_uniform also takes the infimum property for finite-cost
  comparators and an upper bound by the mixed costs. The index set,
  comparator eigenvectors, eigenvalues and white-noise eigenvalue are
  parameters. Their physical interpretation and the two comparisons
  use the definition of relative entropy of entanglement, separability
  of the trial states, and the complementary spectra of a purification.
* Applying the fixed-dimensional model to unrestricted local dimensions
  uses invariance under local isometries, choice of marginal eigenbases,
  a uniform bound on the number of products and sufficient purifier
  dimension. For residual rank at most $M$, take $L=M^2$ by
  [Watrous, Proposition 6.6](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=322).
  With local dimensions at most $M$, a purifier of dimension $2M^2$
  suffices by [Theorem 2.10](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=79).
  The reduction to these common sizes is proved on page 7 of the paper
  and in the separate Reduction module.
* The operational rates are real parameters. Their definitions and
  coding theorems are outside this module. The separate axiom report
  records Lean dependencies, while all assumptions are in theorem types.
