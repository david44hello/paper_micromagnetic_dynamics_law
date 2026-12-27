/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Fable 5, Codex
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.LinearAlgebra.Matrix.Rank. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Matrix rank

This file records general results relating matrix rank to the corresponding linear maps,
minors and change of scalars. In particular, over an integral domain a finite family of
rows is linearly independent exactly when one of its maximal minors is nonzero, and over a field
the rank is the largest size of a nonzero minor. Over a star-ordered field, the source of `A`
splits into the kernel of `A` and the range of its conjugate transpose `Aᴴ`; read in a basis, this
splits a space into the common kernel and the sum of the ranges of a family of operators that are
self-adjoint for the Hermitian form making the basis orthonormal.

## Main results

* `Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero`: over an integral domain, the
  rows are linearly independent exactly when some maximal minor is nonzero.
* `Matrix.exists_det_submatrix_ne_zero_of_linearIndepOn`: over a field, for a matrix with
  independent rows, independent columns extend to a column basis with a nonzero maximal minor.
* `Matrix.linearIndependent_row_of_map`: row independence over a domain lifts along every ring
  homomorphism of domains, such as a reduction `ℤ → ZMod ℓ`.
* `Matrix.le_rank_iff_exists_det_submatrix_ne_zero` and
  `Matrix.rank_le_iff_forall_det_submatrix_eq_zero`: over a field, the rank is at least `p`
  exactly when some `p × p` minor is nonzero, and at most `p` exactly when every
  `(p + 1) × (p + 1)` minor vanishes.
* `Matrix.finrank_ker_mulVecLin` and `Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows`: the
  kernel dimension of a matrix over a field (in general, and with independent rows).
* `Matrix.finrank_ker_mulVecLin_le_card`: the kernel dimension of a matrix over a field is at most
  its number of columns.
* `Matrix.rank_eq_of_ker_mulVecLin_eq`: over a field, matrices with the same kernel have the same
  rank.
* `Matrix.ker_mulVecLin_eq_span_of_dotProduct_eq_zero`: for an independent family `x` orthogonal
  to the independent rows of a matrix `A`, with complementary sizes, the kernel of `A` is the span
  of `x`.
* `Matrix.rank_map`: the rank is unchanged by a homomorphism of fields applied to the entries.
* `Matrix.ker_mulVecLin_transpose_mul_diagonal_mul` and
  `Matrix.rank_transpose_mul_diagonal_mul`: positive diagonal weights preserve the kernel and
  rank of a Gram matrix over a linearly ordered ring and field, respectively.
* `Matrix.isCompl_ker_mulVecLin_transpose_mul_diagonal_range_map`: the weighted transpose kernel
  and column range of a matrix over a linearly ordered field remain complementary after mapping
  its entries to any field.
* `Matrix.linearIndependent_map_algebraMap_row_iff`: row independence is unchanged by a faithful
  scalar extension to a domain.
* `Matrix.linearIndependent_rat_row_iff`: the case of integer matrices extended to `ℚ`.
* `Matrix.rank_eq_card_iff_vecMul_injective` characterizes full row rank by injectivity of right
  multiplication by the matrix.
* `Matrix.rank_eq_card_iff_mulVec_injective` characterizes full column rank by injectivity of
  matrix-vector multiplication.
* `Matrix.finite_of_mulVec_surjective`: a matrix whose `mulVec` is surjective has finitely many
  rows.
* `Matrix.mulVec_surjective_iff_linearIndependent_row`: over a field, `A.mulVec` is surjective
  exactly when the rows of `A` are linearly independent.
* `Matrix.toLin_surjective_iff_linearIndependent_row`: the same surjectivity criterion in any
  pair of finite bases, using `Matrix.repr_toLin`.
* `Matrix.rank_left_factor_eq` and `Matrix.range_left_factor_eq`: an exact-rank
  factorization gives a full-column-rank left factor with the same column range.
* `Matrix.rank_mul_eq_right_of_rank_eq_card`: left multiplication by a full-column-rank matrix
  preserves rank.
* `LinearMap.rank_toMatrix`: the rank of the matrix of a linear map is the dimension of its range.
* `TauCeti.natCard_matrix_rank_eq_natCard_linearMap_finrank_range`: right multiplication by the
  transpose identifies the counts of matrices and coordinate linear maps of a given rank.
* `LinearMap.finrank_range_eq_of_toMatrix_eq_transpose`: over a field, maps with transposed
  matrices have ranges of the same dimension.
* `Matrix.natCard_range_mulVec_eq_pow_rank`: the column space of a matrix over a field `K` has
  `|K| ^ rank` elements.
* `Matrix.rank_conjAct_smul` and `Matrix.rank_neg`: conjugation by an invertible matrix and
  negation preserve the rank.
* `Matrix.rank_mul_inv_sub_one` and `Matrix.finrank_range_mulVecLin_sub_mulVecLin`: for an
  invertible `h`, the displacement `A h⁻¹ - 1` has the rank of the difference `A - h`, as a matrix
  and as a linear map.
* `Matrix.rank_mul_sub_one_comm`: for an invertible `X`, the displacements `X Y - 1` and `Y X - 1`
  have the same rank.
* `Matrix.rank_add_le`: over a field, the rank of a sum is at most the sum of the ranks.
* `Matrix.cRank_sum_vecMulVec_le`: over a commutative semiring with the strong rank condition (with
  no finiteness assumption on row or column index types), the cardinal rank of a finite sum of outer
  products `vecMulVec (u i) (v i)` is at most the number of terms.
* `Matrix.cRank_eq_lift_mk_of_diag_ne_zero_of_offDiag_eq_zero`: over a semiring with the strong rank
  condition and right cancellation of nonzero elements, a square matrix with nonzero diagonal
  entries and zero off-diagonal entries has cardinal rank equal to the lifted cardinality of its
  index type.
* `Matrix.rank_vecMulVec_eq_one_of_isUnit`: a rank-one product `vecMulVec w v` with a unit entry
  has rank exactly one.
* `Matrix.IsIdempotentElem.rank_one_sub_add_rank`, `Matrix.IsIdempotentElem.rank_add` and
  `Matrix.OrthogonalIdempotents.rank_sum`: over a field, the ranks of `e` and `1 - e` add up to
  the size of the matrix, and the rank of a sum of orthogonal idempotent matrices is the sum of
  their ranks.
* `Matrix.rank_conjTranspose_of_field` and
  `Matrix.rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le`: over a field with a star ring
  structure, the conjugate transpose preserves the rank and `rank (X Xᴴ - Y Yᴴ) ≤ 2 * rank (X - Y)`.
* `Matrix.rank_eq_zero_iff`: over a field, a matrix has rank zero exactly when it is zero.
* `Matrix.exists_eq_mul_fin_rank`: a rectangular matrix factors through `Fin A.rank`.
* `Matrix.exists_eq_mul_of_rank_le` and `Matrix.rank_le_iff_exists_eq_mul`: a matrix has rank at
  most `r` exactly when it factors through `Fin r`.
* `Matrix.rank_le_iff_exists_mul_mul_eq`: over a field, `A'.rank ≤ A.rank` iff
  `U' * A * U = A'` for some matrices `U'` and `U`.
* `Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose`: over a star-ordered field the
  kernel of `A` and the range of `Aᴴ` are complementary, and
  `Matrix.isCompl_iInf_ker_mulVecLin_iSup_range_mulVecLin_conjTranspose` is the same for a finite
  family of matrices.
* `LinearMap.isCompl_iInf_ker_iSup_range_of_isHermitian_toMatrix`: a finite family of
  endomorphisms with Hermitian matrices in a common basis splits the space into their common kernel
  and the sum of their ranges.

-/

public section

namespace Matrix

section FullColumnRank

variable {R m n : Type*} [CommSemiring R] [OrzechProperty R] [Nontrivial R] [Fintype n]

/-- A matrix has full column rank exactly when matrix-vector multiplication by it is injective.
The row index type need not be finite. -/
theorem rank_eq_card_iff_mulVec_injective (B : Matrix m n R) :
    B.rank = Fintype.card n ↔ Function.Injective B.mulVec := by
  rw [mulVec_injective_iff, ← finrank_span_range_col,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

end FullColumnRank

section ExactRankFactorization

variable {R m n : Type*} [CommSemiring R] [StrongRankCondition R] [Finite n]

/-- If `M = L * C` has rank equal to the number of columns of `L`, then `L`
has full column rank. This holds over a commutative semiring with the strong rank condition;
the row index type need not be finite. -/
theorem rank_left_factor_eq {ι : Type*} [Fintype ι]
    {M : Matrix m n R} {L : Matrix m ι R}
    {C : Matrix ι n R} (hM : M.rank = Fintype.card ι)
    (h : M = L * C) : L.rank = Fintype.card ι := by
  refine le_antisymm (by simpa using L.rank_le_card_width) ?_
  calc Fintype.card ι = M.rank := hM.symm
    _ = (L * C).rank := by rw [h]
    _ ≤ L.rank := rank_mul_le_left L C

end ExactRankFactorization

variable {K : Type*} [Field K] {m n : Type*} [Finite n]

/-- Every matrix with finitely many columns over a field factors through a space whose dimension
is its rank. The factorization also applies to a rank-zero matrix, with inner index type `Fin 0`. -/
theorem exists_eq_mul_fin_rank (A : Matrix m n K) :
    ∃ (L : Matrix m (Fin A.rank) K) (R : Matrix (Fin A.rank) n K), A = L * R := by
  classical
  have := Fintype.ofFinite n
  let e : LinearMap.range A.mulVecLin ≃ₗ[K] (Fin A.rank → K) :=
    ((Module.finBasis K (LinearMap.range A.mulVecLin)).reindex
      (finCongr A.finrank_range_mulVecLin)).equivFun
  let l := (LinearMap.range A.mulVecLin).subtype.comp e.symm.toLinearMap
  let r := e.toLinearMap.comp A.mulVecLin.rangeRestrict
  have h : l.comp r = A.mulVecLin := by
    ext v i
    simp [l, r, LinearMap.comp_apply]
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' r, ?_⟩
  rw [← LinearMap.toMatrix'_comp, h, Matrix.toMatrix'_mulVecLin]

end Matrix

