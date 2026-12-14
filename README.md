# A sharp lower bound for the S(1) norm of rank-two projections

Grigory I. Rubtsov · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

Review draft. [Paper](paper.pdf) · [LaTeX](paper.tex) · [Internal proof audit](audit.pdf) · [Lean boundary](lean/README.md)

For a rank-two orthogonal projection on a complex a by b bipartite space, the largest expectation on a unit product is at least 3/(a+b). Equality is characterized by common-parameter row and column pencils. For a two-plane in the span of m products the largest expectation is strictly greater than 3/(2m).

The note grew out of [Physics Commons PC-266](https://openrsi.foundation/openrsi-physics/#commons/p/PC-266). The conditional corollary explains the relevance to the residual rank. The unrestricted problem is open here. This packet is for mathematical review. No referee has reviewed it. Literature comparisons and primary links are in the paper. No priority claim is made for the normal form.

## Formal result

[Stage A](lean/StageA.lean) proves the inequality and existence of a maximizer for complex matrix spaces of dimension at least two. [Stage B](lean/StageB.lean) proves both directions of the equality classification for two-planes. It also proves constant rank at equality and strictness in square sizes indivisible by three. See the [inequality proof](lean/StageA.md), [equality proof](lean/StageB.md) and [Lean reports](lean/verification.txt).

[Stage C](lean/StageC.lean) proves the strict product-span bound and the conditional dimension estimate. A sector of dimension $d\ge2$ in the span of $m$ products with norm cap $p$ satisfies $2(m-d+2)p>3$. The products may be dependent. See the [proof map](lean/StageC.md).

[Stage D](lean/StageD.lean) proves that the two-product norm of an orthogonal projection equals the largest product expectation and the maximum squared matrix norm ratio. It derives the projection bound, the equality criterion, square strictness and the product-span estimates. See the [projection proof map](lean/StageD.md).

Applying the estimate to PC-266 still requires a proof of the physical sector hypotheses.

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
```

For Lean follow lean/README.md. Recompiling the PDFs can change file hashes. Verify the archive before rebuilding it. The two Python routines use the same test data for the exact equality family and distinct data for their generic checks. Floating point checks use tolerances. The finite tests cannot replace the mathematical argument.

The proof and verification work was performed with OpenAI Codex under the author's direction. The internal audit shares the elementary product test with the paper. External assessment of correctness and novelty is pending.
