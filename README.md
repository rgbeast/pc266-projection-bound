# Loss of distillable entanglement and secret key after discarding one qubit

*Residual rank and a sharp bound for rank-two projections*

Grigory I. Rubtsov · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

Review draft. [Paper](paper.pdf) · [LaTeX](paper.tex) · [Internal proof audit](audit.pdf) · [Lean boundary](lean/README.md)

[PC-266](https://openrsi.foundation/openrsi-physics/#commons/p/PC-266) asks whether discarding one qubit can cause an unbounded loss of two-way distillable entanglement or secret key per copy. Section 5 addresses the [revision request for PC-266](https://github.com/OpenRSI-Foundation/physics-commons/issues/923#issuecomment-7701972484). For a discarded qubit of smaller eigenvalue p in (0,1/2), suppose the residual state is separable. Theorem 4 derives a residual sector from exact loss of twice the qubit entropy in either two-way rate. The residual rank must be even and greater than 3/p − 4. Corollary 5 gives a uniform gap for excluded rank caps. Unrestricted lockability remains open.

For a rank-two orthogonal projection on a complex a by b bipartite space, the largest expectation on a unit product is at least 3/(a+b). Equality is characterized by common-parameter row and column pencils. For a two-plane in the span of m products the largest expectation is strictly greater than 3/(2m).

## Formal result

[Stage A](lean/StageA.lean) proves the inequality and existence of a maximizer for complex matrix spaces of dimension at least two. [Stage B](lean/StageB.lean) proves both directions of the equality classification for two-planes. It also proves constant rank at equality and strictness in square sizes indivisible by three. See the [inequality proof](lean/StageA.md), [equality proof](lean/StageB.md) and [Lean reports](lean/verification.txt).

[Stage C](lean/StageC.lean) proves the strict product-span bound and the conditional dimension estimate. A sector of dimension $d\ge2$ in the span of $m$ products with norm cap $p$ satisfies $2(m-d+2)p>3$. The products may be dependent. See the [proof map](lean/StageC.md).

[Stage D](lean/StageD.lean) proves that the two-product norm of an orthogonal projection equals the largest product expectation and the maximum squared matrix norm ratio. It derives the projection bound, the equality criterion, square strictness and the product-span estimates. See the [projection proof map](lean/StageD.md).

[Physical.lean](lean/Physical.lean) checks the conditional derivation in Section 5. It obtains the product basis, orthogonal sectors, projection cap and rank obstruction. It also checks the abstract uniform gap argument. Its entropy, trial and compactness inputs are treated in Bridges.lean. See the [proof map](lean/Physical.md) and [axiom report](lean/physical-verification.txt).

[Bridges.lean](lean/Bridges.lean) connects the partial traces to the Gram matrix and proves the entropy equality criterion. It obtains the cutoff estimate by diagonalizing the perturbed block and bounding finite sums. Theorem qubit_loss proves the rank obstruction. Theorem qubit_uniform proves a common margin on a compact set of bounded purification arrays, including zero purifier weights. The variational hypotheses of this intermediate module are proved in Variation.lean. See the [spectral proofs and assumptions](lean/Bridges.pdf) and [Lean report](lean/bridges-verification.txt).

[Variation.lean](lean/Variation.lean) defines the relative entropy of entanglement by a spectral infimum over separable comparators. It checks normalization, support, both comparator bounds and full-rank approximation. Theorem loss_bound takes the rate inequalities as inputs. Theorem uniform proves the gap for ER on the fixed model without variational or operational hypotheses. See [the variational proofs](lean/Variation.pdf) and [the Lean report](lean/variation-verification.txt).

[Reduction.lean](lean/Reduction.lean) embeds arbitrary finite input sizes in the fixed model, including the rank-squared bound on the product count. The abstract protocol theorem proves invariance under exact conversions in both directions with admissible precomposition. Section 5 constructs the local channels and identifies the operational definitions. See the [proof map](lean/Reduction.md) and [Lean report](lean/reduction-verification.txt).

## Reproduction

Use Python 3 with NumPy and SymPy. Run from the extracted directory.

```sh
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 python3 -I check.py >computed.txt
diff -u results.txt computed.txt
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
pandoc audit.md --pdf-engine=xelatex -o audit.pdf
pandoc lean/StageB.md --pdf-engine=xelatex -o lean/StageB.pdf
pandoc lean/StageC.md --pdf-engine=xelatex -o lean/StageC.pdf
pandoc lean/StageD.md --pdf-engine=xelatex -o lean/StageD.pdf
pandoc lean/Reduction.md --pdf-engine=xelatex -o lean/Reduction.pdf
pandoc lean/Variation.md --pdf-engine=xelatex -o lean/Variation.pdf
pandoc lean/Bridges.md --pdf-engine=xelatex -o lean/Bridges.pdf
pandoc lean/Physical.md --pdf-engine=xelatex -o lean/Physical.pdf
```

For Lean follow lean/README.md. Recompiling the PDFs can change file hashes. Verify the archive before rebuilding it. The two Python routines use the same test data for the exact equality family and distinct data for their generic checks. Floating point checks use tolerances. The finite tests cannot replace the mathematical argument.

The proof and verification work was performed with OpenAI Codex under the author's direction. The internal audit shares the elementary product test with the paper. External assessment of correctness and novelty is pending.
