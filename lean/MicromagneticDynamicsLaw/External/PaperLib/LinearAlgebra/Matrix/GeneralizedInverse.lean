-- Adapted from https://github.com/google-deepmind/formal-papers/blob/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/LinearAlgebra/Matrix/GeneralizedInverse.lean
-- Apache License, Version 2.0. See NOTICE for the license file and changes.
-- Taken from https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module PaperLib.LinearAlgebra.Matrix.GeneralizedInverse. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
import MicromagneticDynamicsLaw.External.TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Inverses and the Moore–Penrose Pseudoinverse of Matrices

This module develops the algebraic and rank-theoretic calculus of Penrose generalized inverses of
rectangular matrices, Frobenius's and Sylvester's rank inequalities, Rohde's rank characterization
of reflexive generalized inverses, uniqueness and universal existence of the Moore–Penrose
pseudoinverse over star-ordered fields (including `ℚ`, `ℝ`, and `ℂ`) via full-rank factorizations
(`TauCeti.LinearAlgebra.Matrix.Rank`), and concrete `2 × 2` separation witnesses distinguishing the
Penrose conditions.

## Main declarations

- `Matrix.IsInnerInverse`: Penrose `{1}`-inverse (`A * G * A = A`).
- `Matrix.IsOuterInverse`: Penrose `{2}`-inverse (`G * A * G = G`).
- `Matrix.IsReflexiveInverse`: Penrose `{1,2}`-inverse (`A * G * A = A ∧ G * A * G = G`).
- `Matrix.IsLeastSquaresInverse`: Penrose `{1,3}`-inverse (`A * G * A = A ∧ (A * G).IsHermitian`).
- `Matrix.IsMinNormInverse`: Penrose `{1,4}`-inverse (`A * G * A = A ∧ (G * A).IsHermitian`).
- `Matrix.IsMoorePenroseInverse`: Penrose `{1,2,3,4}`-inverse.
- `Matrix.rank_mul_add_rank_mul_le`: Frobenius's rank inequality
  `(A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank`.
- `Matrix.rank_add_rank_le_card_add_rank_mul`: Sylvester's rank inequality
  `A.rank + B.rank ≤ Fintype.card m + (A * B).rank`.
- `Matrix.IsInnerInverse.rank_eq_iff_isReflexiveInverse`: Rohde's rank theorem characterizing
  reflexive `{1,2}`-inverses among inner `{1}`-inverses by `G.rank = A.rank`.
- `Matrix.isMoorePenroseInverse_of_full_rank_mul`: MacDuffee's closed-form Moore–Penrose inverse
  formula `R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ` for any full-rank factorization `A = L * R₀`.
- `Matrix.pinv`: canonical Moore–Penrose pseudoinverse of any rectangular matrix over a
  star-ordered field, together with full-column-rank, full-row-rank, nonsingular, involution,
  conjugate-transpose, rank, and normal-equation identities.
-/

@[expose] public section

namespace Matrix

/-! ### Penrose generalized inverse predicates -/

section SemiringDefs

variable {m n R : Type*} [Semiring R] [Fintype m] [Fintype n]

/-- Over a semiring `R`, `G : Matrix n m R` is an *inner inverse* (Penrose `{1}`-inverse) of
`A : Matrix m n R` if `A * G * A = A`. -/
def IsInnerInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A

/-- Characterization of `Matrix.IsInnerInverse A G` as `A * G * A = A`. -/
@[simp, grind =] theorem isInnerInverse_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInnerInverse A G ↔ A * G * A = A := Iff.rfl

/-- Unpacks `IsInnerInverse A G` as the matrix equation `A * G * A = A`. -/
theorem IsInnerInverse.mul_mul_eq_self {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : A * G * A = A := h

/-- Over a semiring `R`, `G : Matrix n m R` is an *outer inverse* (Penrose `{2}`-inverse) of
`A : Matrix m n R` if `G * A * G = G`. -/
def IsOuterInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  G * A * G = G

/-- `G` is an outer `{2}`-inverse of `A` if and only if `A` is an inner `{1}`-inverse of `G`. -/
theorem isOuterInverse_iff_isInnerInverse {A : Matrix m n R} {G : Matrix n m R} :
    IsOuterInverse A G ↔ IsInnerInverse G A := Iff.rfl

/-- Unpacks `IsOuterInverse A G` as the matrix equation `G * A * G = G`. -/
theorem IsOuterInverse.mul_mul_eq_right {A : Matrix m n R} {G : Matrix n m R}
    (h : IsOuterInverse A G) : G * A * G = G := h

/-- Over a semiring `R`, `G : Matrix n m R` is a *reflexive generalized inverse*
(Penrose `{1,2}`-inverse) of `A : Matrix m n R` if `A * G * A = A` and `G * A * G = G`. -/
def IsReflexiveInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ G * A * G = G

/-- `G` is a reflexive `{1,2}`-inverse of `A` if and only if `G` is both an inner `{1}`-inverse
and an outer `{2}`-inverse of `A`. -/
theorem isReflexiveInverse_iff_inner_and_outer {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse A G ↔ IsInnerInverse A G ∧ IsOuterInverse A G := Iff.rfl

end SemiringDefs

section StarRingDefs

variable {m n R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]

/-- Over a star-semiring `R`, `G : Matrix n m R` is a *least-squares generalized inverse*
(Penrose `{1,3}`-inverse) of `A : Matrix m n R` if `A * G * A = A` and `(A * G).IsHermitian`. -/
def IsLeastSquaresInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ (A * G).IsHermitian

/-- `G` is a least-squares `{1,3}`-inverse of `A` if and only if `G` is an inner `{1}`-inverse of
`A` and `A * G` is Hermitian. -/
theorem isLeastSquaresInverse_iff_inner_and_isHermitian {A : Matrix m n R} {G : Matrix n m R} :
    IsLeastSquaresInverse A G ↔ IsInnerInverse A G ∧ (A * G).IsHermitian := Iff.rfl

/-- Projects a least-squares `{1,3}`-inverse to an inner `{1}`-inverse. -/
theorem IsLeastSquaresInverse.isInnerInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsLeastSquaresInverse A G) : IsInnerInverse A G := h.1

/-- For a least-squares `{1,3}`-inverse `G` of `A`, the range projector `A * G` is Hermitian. -/
theorem IsLeastSquaresInverse.isHermitian_mul_left {A : Matrix m n R} {G : Matrix n m R}
    (h : IsLeastSquaresInverse A G) : (A * G).IsHermitian := h.2

/-- Over a star-semiring `R`, `G : Matrix n m R` is a *minimum-norm generalized inverse*
(Penrose `{1,4}`-inverse) of `A : Matrix m n R` if `A * G * A = A` and `(G * A).IsHermitian`. -/
def IsMinNormInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ (G * A).IsHermitian

/-- `G` is a minimum-norm `{1,4}`-inverse of `A` if and only if `G` is an inner `{1}`-inverse of
`A` and `G * A` is Hermitian. -/
theorem isMinNormInverse_iff_inner_and_isHermitian {A : Matrix m n R} {G : Matrix n m R} :
    IsMinNormInverse A G ↔ IsInnerInverse A G ∧ (G * A).IsHermitian := Iff.rfl

/-- Over a star-semiring `R`, `G : Matrix n m R` is a *Moore–Penrose inverse*
(Penrose `{1,2,3,4}`-inverse) of `A : Matrix m n R` if `A * G * A = A`, `G * A * G = G`,
`(A * G).IsHermitian`, and `(G * A).IsHermitian`. -/
def IsMoorePenroseInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ G * A * G = G ∧ (A * G).IsHermitian ∧ (G * A).IsHermitian

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to an outer `{2}`-inverse. -/
theorem IsMoorePenroseInverse.isOuterInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsOuterInverse A G := h.2.1

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to a reflexive `{1,2}`-inverse. -/
theorem IsMoorePenroseInverse.isReflexiveInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsReflexiveInverse A G := ⟨h.1, h.2.1⟩

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to a least-squares `{1,3}`-inverse. -/
theorem IsMoorePenroseInverse.isLeastSquaresInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsLeastSquaresInverse A G := ⟨h.1, h.2.2.1⟩

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to a minimum-norm `{1,4}`-inverse. -/
theorem IsMoorePenroseInverse.isMinNormInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsMinNormInverse A G := ⟨h.1, h.2.2.2⟩

/-- A matrix `G` is a Moore–Penrose `{1,2,3,4}`-inverse of `A` if and only if it is simultaneously
a reflexive `{1,2}`-inverse, a least-squares `{1,3}`-inverse, and a minimum-norm `{1,4}`-inverse
of `A`. -/
theorem isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm
    {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse A G ↔
      IsReflexiveInverse A G ∧ IsLeastSquaresInverse A G ∧ IsMinNormInverse A G :=
  ⟨fun h ↦ ⟨h.isReflexiveInverse, h.isLeastSquaresInverse, h.isMinNormInverse⟩,
    fun ⟨hr, hl, hm⟩ ↦ ⟨hr.1, hr.2, hl.2, hm.2⟩⟩

end StarRingDefs

/-! ### Algebraic calculus of Penrose inverses -/

section StarRingAlgebra

variable {m n R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]

/-- Over a star-semiring `R`, conjugate transposition preserves `IsInnerInverse`. -/
theorem IsInnerInverse.conjTranspose {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : IsInnerInverse Aᴴ Gᴴ := by
  rw [isInnerInverse_iff, ← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc,
    h.mul_mul_eq_self]

/-- `Gᴴ` is an inner `{1}`-inverse of `Aᴴ` if and only if `G` is an inner `{1}`-inverse of `A`. -/
theorem isInnerInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInnerInverse Aᴴ Gᴴ ↔ IsInnerInverse A G :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    IsInnerInverse.conjTranspose⟩

/-- `Gᴴ` is an outer `{2}`-inverse of `Aᴴ` if and only if `G` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsOuterInverse Aᴴ Gᴴ ↔ IsOuterInverse A G := by
  rw [isOuterInverse_iff_isInnerInverse, isInnerInverse_conjTranspose_iff,
    ← isOuterInverse_iff_isInnerInverse]

/-- `Gᴴ` is a reflexive `{1,2}`-inverse of `Aᴴ` if and only if `G` is a reflexive `{1,2}`-inverse
of `A`. -/
theorem isReflexiveInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse Aᴴ Gᴴ ↔ IsReflexiveInverse A G := by
  rw [isReflexiveInverse_iff_inner_and_outer, isInnerInverse_conjTranspose_iff,
    isOuterInverse_conjTranspose_iff, ← isReflexiveInverse_iff_inner_and_outer]

/-- Conjugate-transpose duality exchanges least-squares `{1,3}`-inverses and minimum-norm
`{1,4}`-inverses: `Gᴴ` is a `{1,3}`-inverse of `Aᴴ` if and only if `G` is a `{1,4}`-inverse of
`A`. -/
theorem isLeastSquaresInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsLeastSquaresInverse Aᴴ Gᴴ ↔ IsMinNormInverse A G := by
  rw [isLeastSquaresInverse_iff_inner_and_isHermitian, isInnerInverse_conjTranspose_iff,
    ← conjTranspose_mul, isHermitian_conjTranspose_iff,
    ← isMinNormInverse_iff_inner_and_isHermitian]

/-- Conjugate-transpose duality exchanges minimum-norm `{1,4}`-inverses and least-squares
`{1,3}`-inverses: `Gᴴ` is a `{1,4}`-inverse of `Aᴴ` if and only if `G` is a `{1,3}`-inverse of
`A`. -/
theorem isMinNormInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsMinNormInverse Aᴴ Gᴴ ↔ IsLeastSquaresInverse A G := by
  rw [isMinNormInverse_iff_inner_and_isHermitian, isInnerInverse_conjTranspose_iff,
    ← conjTranspose_mul, isHermitian_conjTranspose_iff,
    ← isLeastSquaresInverse_iff_inner_and_isHermitian]

/-- `Gᴴ` is a Moore–Penrose `{1,2,3,4}`-inverse of `Aᴴ` if and only if `G` is a Moore–Penrose
`{1,2,3,4}`-inverse of `A`. -/
theorem isMoorePenroseInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse Aᴴ Gᴴ ↔ IsMoorePenroseInverse A G := by
  rw [isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm,
    isReflexiveInverse_conjTranspose_iff, isLeastSquaresInverse_conjTranspose_iff,
    isMinNormInverse_conjTranspose_iff,
    isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm]
  exact and_congr_right' and_comm

end StarRingAlgebra

/-! ### Frobenius, Sylvester, and Rohde rank theorems -/

/-! ### Uniqueness, full-rank factorization, and canonical `pinv` over star-ordered fields -/

section StarOrderedField

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Range-projector uniqueness.** Over a star-ordered field `R`, any two least-squares
`{1,3}`-inverses `G₁` and `G₂` of `A` induce the same Hermitian range projector
`A * G₁ = A * G₂`. -/
theorem IsLeastSquaresInverse.mul_eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsLeastSquaresInverse A G₁) (h₂ : IsLeastSquaresInverse A G₂) :
    A * G₁ = A * G₂ := by
  let D : Matrix m m R := A * G₁ - A * G₂
  have hDH : D.IsHermitian := h₁.isHermitian_mul_left.sub h₂.isHermitian_mul_left
  have hDA : D * A = 0 := by
    rw [Matrix.sub_mul, h₁.isInnerInverse.mul_mul_eq_self, h₂.isInnerInverse.mul_mul_eq_self,
      sub_self]
  have hAD : Aᴴ * D = 0 := by
    simpa only [conjTranspose_mul, hDH.eq, conjTranspose_zero] using congrArg conjTranspose hDA
  have hDD : Dᴴ * D = 0 := by
    calc Dᴴ * D
        = (G₁ᴴ * Aᴴ - G₂ᴴ * Aᴴ) * D := by
            rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
      _ = G₁ᴴ * (Aᴴ * D) - G₂ᴴ * (Aᴴ * D) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hAD, Matrix.mul_zero, Matrix.mul_zero, sub_self]
  exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hDD)

/-- **Row-space-projector uniqueness.** Over a star-ordered field `R`, any two minimum-norm
`{1,4}`-inverses `G₁` and `G₂` of `A` induce the same Hermitian row-space projector
`G₁ * A = G₂ * A`. -/
theorem IsMinNormInverse.mul_eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMinNormInverse A G₁) (h₂ : IsMinNormInverse A G₂) :
    G₁ * A = G₂ * A := by
  have h := (isLeastSquaresInverse_conjTranspose_iff.mpr h₁).mul_eq
    (isLeastSquaresInverse_conjTranspose_iff.mpr h₂)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h

/-- **Uniqueness of the Moore–Penrose inverse.** Over a star-ordered field `R`, every matrix
`A : Matrix m n R` admits at most one Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem IsMoorePenroseInverse.eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMoorePenroseInverse A G₁) (h₂ : IsMoorePenroseInverse A G₂) :
    G₁ = G₂ :=
  calc G₁ = G₁ * A * G₁ := h₁.isOuterInverse.mul_mul_eq_right.symm
    _ = G₂ * A * G₁ := by rw [h₁.isMinNormInverse.mul_eq h₂.isMinNormInverse]
    _ = G₂ * (A * G₁) := by rw [Matrix.mul_assoc]
    _ = G₂ * (A * G₂) := by rw [h₁.isLeastSquaresInverse.mul_eq h₂.isLeastSquaresInverse]
    _ = G₂ * A * G₂ := by rw [← Matrix.mul_assoc]
    _ = G₂ := h₂.isOuterInverse.mul_mul_eq_right

/-- Over a star-ordered field `R`, the Gram matrix `Lᴴ * L` is a unit if and only if `L.mulVec` is
injective. -/
theorem isUnit_conjTranspose_mul_self_iff_mulVec_injective [DecidableEq n] (L : Matrix m n R) :
    IsUnit (Lᴴ * L) ↔ Function.Injective L.mulVec := by
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective,
    ← rank_eq_card_iff_mulVec_injective, rank_conjTranspose_mul_self]

/-- Over a star-ordered field `R`, the Gram matrix `Lᴴ * L` is a unit if and only if `L` has full
column rank `L.rank = Fintype.card n`. -/
theorem isUnit_conjTranspose_mul_self_iff_rank_eq_card [DecidableEq n] (L : Matrix m n R) :
    IsUnit (Lᴴ * L) ↔ L.rank = Fintype.card n := by
  rw [isUnit_conjTranspose_mul_self_iff_mulVec_injective, rank_eq_card_iff_mulVec_injective]

/-- Over a star-ordered field `R`, the dual Gram matrix `R₀ * R₀ᴴ` is a unit if and only if `R₀`
has full row rank `R₀.rank = Fintype.card m`. -/
theorem isUnit_self_mul_conjTranspose_iff_rank_eq_card [DecidableEq m] (R₀ : Matrix m n R) :
    IsUnit (R₀ * R₀ᴴ) ↔ R₀.rank = Fintype.card m := by
  simpa only [conjTranspose_conjTranspose, rank_conjTranspose] using
    isUnit_conjTranspose_mul_self_iff_rank_eq_card R₀ᴴ

/-- **MacDuffee's full-rank factorization formula.** Over a star-ordered field `R`, if
`A = L * R₀` where `L : Matrix m k R` has full column rank `Fintype.card k` and
`R₀ : Matrix k n R` has full row rank `Fintype.card k`, then both `Lᴴ * L` and `R₀ * R₀ᴴ` are
invertible and `R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ` is the Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_of_full_rank_mul {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix m n R} {L : Matrix m k R} {R₀ : Matrix k n R}
    (hA : A = L * R₀) (hL : L.rank = Fintype.card k) (hR₀ : R₀.rank = Fintype.card k) :
    IsMoorePenroseInverse A (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) := by
  subst hA
  have hP : IsUnit (Lᴴ * L).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_rank_eq_card L).mpr hL)
  have hQ : IsUnit (R₀ * R₀ᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_rank_eq_card R₀).mpr hR₀)
  have hPP : (Lᴴ * L) * (Lᴴ * L)⁻¹ = 1 := (Lᴴ * L).mul_nonsing_inv hP
  have hP'P : (Lᴴ * L)⁻¹ * (Lᴴ * L) = 1 := (Lᴴ * L).nonsing_inv_mul hP
  have hQQ : (R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹ = 1 := (R₀ * R₀ᴴ).mul_nonsing_inv hQ
  have hQ'Q : (R₀ * R₀ᴴ)⁻¹ * (R₀ * R₀ᴴ) = 1 := (R₀ * R₀ᴴ).nonsing_inv_mul hQ
  have hAG : (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) = L * (Lᴴ * L)⁻¹ * Lᴴ := by
    calc (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ)
        = L * ((R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹) * (Lᴴ * L)⁻¹ * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = L * (Lᴴ * L)⁻¹ * Lᴴ := by rw [hQQ, Matrix.mul_one]
  have hGA : (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by
    calc (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀)
        = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by rw [hP'P, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀)
        = (L * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) := by rw [hAG]
      _ = L * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = L * R₀ := by rw [hP'P, Matrix.mul_one]
  · calc (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) *
          (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ)
        = (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) := by rw [hGA]
      _ = R₀ᴴ * ((R₀ * R₀ᴴ)⁻¹ * (R₀ * R₀ᴴ)) * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ := by
          simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ := by rw [hQ'Q, Matrix.mul_one]
  · rw [hAG]
    exact isHermitian_mul_mul_conjTranspose L (isHermitian_conjTranspose_mul_self L).inv
  · rw [hGA]
    exact isHermitian_conjTranspose_mul_mul R₀ (isHermitian_mul_conjTranspose_self R₀).inv

/-- **Universal existence of the Moore–Penrose inverse.** Over a star-ordered field `R`, every
matrix `A : Matrix m n R` admits a Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem exists_isMoorePenroseInverse (A : Matrix m n R) :
    ∃ G : Matrix n m R, IsMoorePenroseInverse A G := by
  obtain ⟨L, R₀, hA⟩ := A.exists_eq_mul_fin_rank
  have hcard : A.rank = Fintype.card (Fin A.rank) := (Fintype.card_fin A.rank).symm
  have hL : L.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq hcard hA
  have hR₀ : R₀.rank = Fintype.card (Fin A.rank) := by
    refine le_antisymm R₀.rank_le_card_height ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (L * R₀).rank := congrArg Matrix.rank hA
      _ ≤ R₀.rank := rank_mul_le_right L R₀
  exact ⟨R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ,
    isMoorePenroseInverse_of_full_rank_mul hA hL hR₀⟩

/-- The canonical **Moore–Penrose pseudoinverse** `A.pinv : Matrix n m R` of a rectangular matrix
`A : Matrix m n R` over a star-ordered field `R`. -/
noncomputable def pinv (A : Matrix m n R) : Matrix n m R :=
  (exists_isMoorePenroseInverse A).choose

/-- `A.pinv` satisfies all four Moore–Penrose equations for `A`. -/
theorem isMoorePenroseInverse_pinv (A : Matrix m n R) : IsMoorePenroseInverse A A.pinv :=
  (exists_isMoorePenroseInverse A).choose_spec

/-- Any Moore–Penrose `{1,2,3,4}`-inverse of `A` is equal to `A.pinv`. -/
theorem IsMoorePenroseInverse.eq_pinv {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : G = A.pinv :=
  h.eq (isMoorePenroseInverse_pinv A)

/-- Characterization of `A.pinv` as the unique Moore–Penrose `{1,2,3,4}`-inverse of `A`. -/
theorem eq_pinv_iff_isMoorePenroseInverse {A : Matrix m n R} {G : Matrix n m R} :
    G = A.pinv ↔ IsMoorePenroseInverse A G :=
  ⟨fun h ↦ h ▸ isMoorePenroseInverse_pinv A, IsMoorePenroseInverse.eq_pinv⟩

/-- Symmetric equality characterization `A.pinv = G ↔ IsMoorePenroseInverse A G`. -/
theorem pinv_eq_iff_isMoorePenroseInverse {A : Matrix m n R} {G : Matrix n m R} :
    A.pinv = G ↔ IsMoorePenroseInverse A G := by
  rw [eq_comm, eq_pinv_iff_isMoorePenroseInverse]

/-- First Penrose equation for the Moore–Penrose pseudoinverse: `A * A.pinv * A = A`. -/
@[simp, grind =] theorem mul_pinv_mul_self (A : Matrix m n R) : A * A.pinv * A = A :=
  (isMoorePenroseInverse_pinv A).1

/-- Conjugate transposition commutes with the Moore–Penrose pseudoinverse: `Aᴴ.pinv = A.pinvᴴ`. -/
@[simp, grind =] theorem pinv_conjTranspose (A : Matrix m n R) : Aᴴ.pinv = A.pinvᴴ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_conjTranspose_iff.mpr (isMoorePenroseInverse_pinv A))

end StarOrderedField

/-! ### Concrete `2 × 2` separation witnesses -/

end Matrix
