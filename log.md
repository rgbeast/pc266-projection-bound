# Research note log, 13 December 2026

Extracted the matrix problem from Sections 23–25 of the PC-266 working draft. Checked the rank-two specializations of the Johnston–Kribs bounds and the two-qutrit example in Liu et al. Compared the tensor normalization with Li et al. The initial proof of rigidity used invertibility of a subblock. Replaced that step by multiplying MT = 0 by M* and applying the diagonal estimate to the adjoint pair. Derived the normal form from the second Fourier coefficient and checked its converse.

Prepared a second derivation using the Hermitian dilation of a maximal-rank member. The zero-by-zero spectral contribution needs a maximal-rank argument. Omitting that hypothesis could discard a nonzero compression. Checked the dilation with explicit witnesses. Ran OPENBLAS_NUM_THREADS=1 python3 -I check.py. See results.txt for all counts and the example ranks.

Lean initially needed the finite sum distributivity import and an explicit rewrite of the diagonal sum. Checked with bash lean/check.sh --local using selective mathlib caches. Five dependency reports appear in lean/verification.txt. No end-to-end machine proof or independent external review has been obtained.

Built the four-page paper twice with pdflatex and the audit via pandoc and xelatex. No public release was made.

Stage A. Retained Lean 4.12.0 and the pinned mathlib revision. Replaced the maximal-rank step of the dilation argument by the test vector (F + i e I)u. Used a single incremental Lean process during development to reduce memory pressure on the 2 GB host. The initial proof needed explicit choices of the Frobenius and operator norm instances. Verified the norm cap implication and existence of a maximizing vector by compactness, independently of Pencil.lean. See lean/StageA.md for the trace calculations. The standalone command is bash lean/check.sh --local with the matching Lean path set. This verification does not extend to the equality classification.

The standalone verification finished successfully in 3 minutes 29 seconds. All eight dependency reports are in lean/verification.txt.

## Stage B

The equality proof in StageB.lean imports StageA.lean. It restricts the Hermitian dilation to its nonzero spectrum and uses the exact zero-shift trace test there. Equality gives a cubic identity for every member of the subspace. The rank calculation uses Mathlib's rank of a Gram matrix. For the classification the common projection on the dilation space produces two orthonormal bases, each given by three groups of columns. The converse follows by computing the cubic identity and the Frobenius energy on arbitrary complex combinations. See lean/StageB.md for the relationship with the coordinates of Theorem 1.

Extended check.py to recover the two bases from each of the 54 rotated pairs. The algorithm has no access to the initial unitaries or block counts. It checked the sizes, orthonormality and both canonical slices, including the two cases with an empty group. Updated the paper and audit to record the scope of the formal result. No external submission was made.

The full check from a temporary StageA build completed in 7 minutes 55 seconds with Lean 4.12.0. All 19 reports in lean/verification.txt list only propext, Classical.choice and Quot.sound. Eleven reports cover Stage B.

## Stage C, 14 December 2026

StageC.lean starts from the span of a finite list of complex outer products. It constructs orthonormal bases for the local supports even when the factors are dependent. Equality would give full column rank on both sides and constant matrix rank on every nonzero element of the sector. A finite set of exceptional coefficients gives a rank contradiction. The sector argument uses the dimension formula for a sum and an intersection, allowing arbitrary deletion of d-2 generators. The half-sector estimate is conditional on the norm cap and the product cover. See lean/StageC.md.

The exact SymPy tests use rectangular embeddings of a diagonal pencil and a redundant list of diagonal products. They check two exceptional ratios and 22 choices of discarded indices. The dimension argument in the article now covers redundant lists directly.

The full check rebuilt StageA and StageB in a fresh temporary directory and checked StageC and Pencil in 10 minutes 21 seconds. All 25 dependency reports use only propext, Classical.choice and Quot.sound. No external submission was made.

## Stage D, 14 December 2026

StageD.lean coordinates the algebraic tensor product using the standard bases and works in the Euclidean space indexed by pairs. The proof checks the inner product of elementary tensors, the normalization of the product factors, and the conjugation on the second factor in the matrix formula. The projection is Mathlib's orthogonal projection onto a subspace. The operator norm is attained by compactness, and the three optimization problems have the same greatest value. Projection versions of the lower bound, equality classification, square strictness and product-span estimates follow.

The numerical test uses 54 rotated equality pencils, three complex coefficient pairs each and explicit projection matrices. All 162 product expectations agreed with the squared leading singular values within 1e-10. The article and review notes now cover the projection formalization. The physical hypotheses for the PC-266 sector remain to be established.

The full check rebuilt the dependencies in a fresh temporary directory and finished in 12 minutes 8 seconds with Lean 4.12.0. All 34 dependency reports use only propext, Classical.choice and Quot.sound. Nine reports cover Stage D. No external submission was made.
