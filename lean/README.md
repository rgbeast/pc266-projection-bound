# Lean verification

[StageA.lean](StageA.lean) proves the matrix inequality from the norm definitions and produces an actual maximizing unit matrix. See the [proof map](StageA.md) for the imaginary shift argument and the [dependency reports](verification.txt).
[StageB.lean](StageB.lean) proves the equality classification in both directions. The entry point is `Pencil.StageB.equality_iff`. The two orthonormal bases are encoded by their groups of columns. The [equality proof map](StageB.md) translates this representation into the blocks in the paper. Theorems `constant_rank` and `square_strict` give consequences for any dimension at least two.

[StageC.lean](StageC.lean) derives strictness from a span of outer products. The theorem `product_attained` gives the result for a maximizing unit matrix. Theorems `sector` and `half_sector` give dimension bounds under a norm cap. See the [product-span proof map](StageC.md).

[StageD.lean](StageD.lean) proves the equality of the three maxima and transfers the results to orthogonal projections. The entry points are Pencil.StageD.maxima, projection_bound, projection_equality, square_projection_strict, projection_product_span and projection_sector. See the [projection proof map](StageD.md) for the tensor conventions.

[Physical.lean](Physical.lean) derives the structure at saturation under explicit rate, entropy and trial cost inputs. See [the proof map](Physical.md) for all assumptions and the abstract compactness result. [Bridges.lean](Bridges.lean) proves the partial trace, entropy, spectral perturbation and compactness steps. Its entry points are Pencil.Bridges.qubit_loss and Pencil.Bridges.qubit_uniform. See [the proof map](Bridges.md) for all remaining hypotheses and [the report](bridges-verification.txt) for the 51 new dependency checks.

[Variation.lean](Variation.lean) defines ER by a spectral infimum over covering separable comparators. It derives the variational comparisons of Bridges. The main entry points are Pencil.Variation.loss_bound for Theorem 4 and Pencil.Variation.uniform for Corollary 5 in the fixed model. See [the proof map](Variation.md) and [43 dependency reports](variation-verification.txt).

[Reduction.lean](Reduction.lean) proves the dimension reduction in Pencil.Reduction.reduction and the abstract protocol statement in Pencil.Reduction.rate_invariant. See the [proof map](Reduction.md) and [dependency reports](reduction-verification.txt).

The checker builds StageA through StageD, Physical and Bridges in a temporary directory, then checks Variation, Reduction and the earlier conditional Pencil module.

Lean 4.12.0, mathlib commit 809c3fb3b5c8f5d7dace56e200b426187516535a. With Elan, run from this directory

```sh
lake update
lake exe cache get
bash check.sh
```

With a matching compiler on PATH and all imported modules on LEAN_PATH, use `bash check.sh --local`. The original verification.txt covers the unchanged modules. The separate physical-verification.txt records a standalone check of Physical.lean against those dependencies. The check fails if Lean reports an error, a sorry dependency or an unexpected axiom list. The algebra is over the real and complex numbers. No extra axioms are declared.

## Earlier conditional results in Pencil.lean

* The type ι indexes the positive singular values d of X. The entries of B are complex. The compressed matrix M has entries B(i,j)d(j).
* For a given Hermitian solution L, `Lines` supplies the positive numbers a = u*Au on its unit eigenvectors, the real eigenvalues t, and the unused real or imaginary component b of u*Mu. The test is equation (3) of the paper multiplied by a after using the eigenvector relation. The two trace identities express tr A and tr(HL) in that eigenbasis. The costs `partR` and `partI` are written explicitly in singular coordinates and use the real and imaginary parts of the complex matrix entries.
* `line`, `line_eq` and `Lines.saturated` derive the scalar inequality and the vanishing unused component on saturation of an individual trace estimate. `pair` proves the cancellation of the four costs entry by entry. `block_bound` sums them. `pencil_bound` supplies the dimension bound given the tail inequality. `from_cover` derives it from individual omitted row and column budgets, their count, and coverage of the complementary mass.
* `rigid` takes MT = 0, TM* = 2G and the diagonal identity for the adjoint pair as explicit finite sums. It proves every d(j)^2 = p by summing to get MG = 0 and ruling out any exceptional column.

The theorems in Pencil.lean are conditional. That file does not construct an SVD or Hermitian eigenbases, derive their trace identities from the operator norm, infer all four saturations from final equality, establish the matrix equalities from saturated vector tests, classify the blocks, or prove the PC-266 sector hypotheses. Those steps should be assessed against paper.pdf. The axiom report applies only to the stated formal interface.
