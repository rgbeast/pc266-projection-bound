---
title: "Compression for qubit loss"
geometry: margin=24mm
---

## From a density matrix to the fixed model

In Pencil.Reduction, the input of `reduction` is a positive semidefinite
matrix $A$ on $QAB$ with arbitrary finite local coordinate types. The
qubit spectrum fixes the trace to one. The residual is the partial trace
$R$ over the qubit. The hypotheses give a product decomposition of $R$
of any finite length, with weights absorbed into the factors, and
$\operatorname{rank}R\le M$ using Mathlib's matrix rank.

* `basis_choice` takes the eigenvalues in the specified order and
  reindexes an orthonormal eigenbasis. `diagonal_purifier` constructs
  columns from the spectral decomposition. `rotate_qubit` gives the
  diagonal qubit marginal and `rotate_residual` preserves $R$.
* `rank_eq` identifies the rank of the residual with the dimension of
  the span of the $AB$ amplitudes. Every amplitude therefore lies in
  the residual support. `compress` extracts a product basis and embeds
  each local span isometrically in $\mathbb C^M$. The tensor map
  preserves inner products on the support. Its action on each product
  is given by `both_pure`. The output state is specified by equality of
  density matrices after applying this map to every amplitude.
* `transport` preserves equality of decompositions under a common linear
  map. The compressed input gets a fresh spectral purification with
  index type Bool times two copies of Fin $M$, hence $2M^2$ slots. The
  matrix of its purifier is diagonal, with zero weights permitted.
* `rank_columns` removes zero spectral columns and pads to $M$ slots.
  `outer_span` places all rank-one projectors on this support in the
  complex span of $M^2$ outer products. If a decomposition is longer,
  `dependence` normalizes a complex relation at a nonzero coefficient.
  Taking the Hermitian part gives real coefficients with positive
  maximum. Divide by the maximum to obtain $r_j\le1$ with equality
  somewhere. Scaling each vector by $\sqrt{1-r_j}$ preserves the sum
  of projectors and removes at least one term. `shorten` and
  `length_bound` apply this to a minimal decomposition. This proves the
  bound used from [Watrous, Proposition 6.6](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=322)
  within the amplitude model.
* `bounded_factor` rescales each product so both local factors have
  norm at most one. `model_of_columns` supplies all five constraints of
  Pencil.Bridges.model. The output of `reduction` is in precisely the
  domain of Pencil.Variation.uniform with $L=M^2$.

## Operational meaning

For each block length, `prepend` transports an admissible sequence
of protocols through an exact input conversion. The output is unchanged.
`rate_invariant` proves equality of suprema when conversion is possible
both ways and the protocol classes are closed under those compositions.
The output test may include targets, target sizes, errors and a rate.
The abstract theorem does not implement quantum channels or LOCC.

The following sources specify exactly which protocol classes and tests
are used in the paper. The invariance argument is on page 7.

* [Watrous, Definition 6.25, parts 1–3](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=338)
  includes product channels by a singleton outcome and finite compositions
  of one-way LOCC channels. Apply a product of the local conversions
  independently to all copies before the original protocol.
* [Watrous, Definition 6.35, (6.215)–(6.216)](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=355)
  defines distillable entanglement by achievable rates and Bell target
  fidelity. The construction preserves each fidelity for the same rate.
* [Horodecki et al., Definition 6, (102)–(104)](https://arxiv.org/pdf/quant-ph/0506189v2#page=18)
  defines private-state distillation by LOCC, trace norm error and key
  size. Both error and key size are preserved at every block length.
  [Theorem 5, (122)–(123) and the converse](https://arxiv.org/pdf/quant-ph/0506189v2#page=22)
  connects this criterion in both directions to classical key against a
  purifying adversary. Its error bounds tend to zero in both directions.
