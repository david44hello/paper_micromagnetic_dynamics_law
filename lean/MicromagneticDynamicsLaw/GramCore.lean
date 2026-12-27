-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.External.PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Hermitian Gram matrices of real vectors with a quarter turn

The two identities for a finite list of vectors and their rotations suffice.
No complex scalar action on the ambient space is required. Orthogonal projection
onto the real span gives the range statement even when the Gram matrix is singular.
-/

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Gram

open Matrix
open scoped InnerProductSpace ComplexOrder

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise identities for a family `u` and its quarter turns `v`. -/
structure QuarterTurns (u v : ι → E) : Prop where
  iso (i j : ι) : ⟪v i, v j⟫_ℝ = ⟪u i, u j⟫_ℝ
  skew (i j : ι) : ⟪u i, v j⟫_ℝ = -⟪v i, u j⟫_ℝ

/-- The antilinear-first pairing of each vector with a test vector. -/
def correlations (u v : ι → E) (η : E) : ι → ℂ :=
  fun i ↦ ⟨⟪u i, η⟫_ℝ, ⟪v i, η⟫_ℝ⟩

/-- The matrix whose columns are the correlations with each of the generators. -/
def gram (u v : ι → E) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ correlations u v (u j) i

/-- The real span used in the saturation criterion. -/
def pairedSpan (u v : ι → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range u ∪ Set.range v)

variable {u v : ι → E}

theorem QuarterTurns.hermitian (h : QuarterTurns u v) : (gram u v).IsHermitian := by
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · change ⟪u j, u i⟫_ℝ = ⟪u i, u j⟫_ℝ
    exact real_inner_comm _ _
  · change -⟪v j, u i⟫_ℝ = ⟪v i, u j⟫_ℝ
    rw [real_inner_comm, h.skew, neg_neg]

variable [Fintype ι]

/-- Real and imaginary coefficients multiply the original and rotated vectors. -/
def synth (u v : ι → E) (c : ι → ℂ) : E :=
  ∑ i, ((c i).re • u i + (c i).im • v i)

theorem mem_pairedSpan_iff (u v : ι → E) (η : E) :
    η ∈ pairedSpan u v ↔ ∃ c : ι → ℂ, synth u v c = η := by
  rw [pairedSpan, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    exact ⟨fun i ↦ ⟨a i, b i⟩, Finset.sum_add_distrib⟩
  · rintro ⟨c, rfl⟩
    refine ⟨_, (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i ↦ (c i).re, rfl⟩,
      _, (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i ↦ (c i).im, rfl⟩, ?_⟩
    exact Finset.sum_add_distrib.symm

instance (u v : ι → E) : FiniteDimensional ℝ (pairedSpan u v) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range v))

theorem QuarterTurns.mulVec_eq (h : QuarterTurns u v) (c : ι → ℂ) :
    gram u v *ᵥ c = correlations u v (synth u v c) := by
  funext i
  apply Complex.ext <;>
    simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, correlations, synth,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, inner_sum,
      inner_add_right, real_inner_smul_right, h.iso, h.skew] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem re_dot_correlations (u v : ι → E) (c : ι → ℂ) (η : E) :
    (star c ⬝ᵥ correlations u v η).re = ⟪synth u v c, η⟫_ℝ := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, correlations, synth, sum_inner, inner_add_left,
    real_inner_smul_left, neg_mul, sub_neg_eq_add]

/-- The whole complex quadratic form equals a real squared norm. -/
theorem QuarterTurns.quadratic (h : QuarterTurns u v) (c : ι → ℂ) :
    star c ⬝ᵥ gram u v *ᵥ c = (↑(‖synth u v c‖ ^ 2) : ℂ) := by
  apply Complex.ext
  · rw [h.mulVec_eq, re_dot_correlations, real_inner_self_eq_norm_sq, Complex.ofReal_re]
  · have hs := congrArg Complex.im (h.hermitian.star_dotProduct_mulVec_comm c c)
    rw [Complex.star_def, Complex.conj_im] at hs
    rw [Complex.ofReal_im]
    linarith

/-- Lemma 2.2(1), with any finite index type. -/
theorem QuarterTurns.posSemidef (h : QuarterTurns u v) : (gram u v).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mpr
  intro c
  rw [h.quadratic]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩


theorem correlations_projection (u v : ι → E) (η : E) :
    correlations u v ((pairedSpan u v).starProjection η) = correlations u v η := by
  have aux (z : E) (hz : z ∈ pairedSpan u v) :
      ⟪z, (pairedSpan u v).starProjection η⟫_ℝ = ⟪z, η⟫_ℝ := by
    have ho := (Submodule.sub_starProjection_mem_orthogonal (K := pairedSpan u v) η) z hz
    rw [inner_sub_right, sub_eq_zero] at ho
    exact ho.symm
  funext i
  exact Complex.ext (aux _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
    (aux _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))

/-- Range membership follows from finite-dimensional projection. -/
theorem QuarterTurns.mem_range (h : QuarterTurns u v) (η : E) :
    correlations u v η ∈ LinearMap.range (gram u v).mulVecLin := by
  obtain ⟨c, hc⟩ := (mem_pairedSpan_iff u v _).mp ((pairedSpan u v).starProjection_apply_mem η)
  exact ⟨c, by rw [mulVecLin_apply, h.mulVec_eq, hc, correlations_projection]⟩

/-- The Moore–Penrose coefficients solve the normal equations, also in deficient rank. -/
theorem QuarterTurns.solve (h : QuarterTurns u v) (η : E) :
    gram u v *ᵥ ((gram u v).pinv *ᵥ correlations u v η) = correlations u v η := by
  obtain ⟨c, hc⟩ := h.mem_range η
  rw [mulVecLin_apply] at hc
  rw [← hc, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]

/-- Synthesis of any solution of the normal equations gives the orthogonal projection. -/
theorem QuarterTurns.projection (h : QuarterTurns u v) (η : E) (c : ι → ℂ)
    (hc : gram u v *ᵥ c = correlations u v η) :
    (pairedSpan u v).starProjection η = synth u v c := by
  rw [h.mulVec_eq] at hc
  apply Submodule.eq_starProjection_of_mem_orthogonal
    ((mem_pairedSpan_iff u v _).mpr ⟨c, rfl⟩)
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_pairedSpan_iff u v _).mp hz
  rw [inner_sub_right, ← re_dot_correlations, ← re_dot_correlations, hc, sub_self]

/-- The complex Schur term is exactly the squared norm of the real projection. -/
theorem QuarterTurns.schur_eq (h : QuarterTurns u v) (η : E) :
    star (correlations u v η) ⬝ᵥ (gram u v).pinv *ᵥ correlations u v η =
      (↑(‖(pairedSpan u v).starProjection η‖ ^ 2) : ℂ) := by
  have he := h.quadratic ((gram u v).pinv *ᵥ correlations u v η)
  rw [h.solve η] at he
  rw [h.projection η _ (h.solve η), star_dotProduct, he, Complex.star_def, Complex.conj_ofReal]


/-- Lemma 2.2(3) for an arbitrary finite family, with the equality criterion. -/
theorem QuarterTurns.schur (h : QuarterTurns u v) (η : E) :
    let G := gram u v
    let w := correlations u v η
    G.PosSemidef ∧ w ∈ LinearMap.range G.mulVecLin ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).im = 0 ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).re ≤ ‖η‖ ^ 2 ∧
      ((star w ⬝ᵥ G.pinv *ᵥ w).re = ‖η‖ ^ 2 ↔ η ∈ pairedSpan u v) := by
  dsimp only
  rw [h.schur_eq, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨h.posSemidef, h.mem_range η, rfl, ?_, ?_⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) ((pairedSpan u v).norm_starProjection_apply_le η) 2
  · rw [Submodule.mem_iff_norm_starProjection]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] in
/-- Orthogonal complex structures on real inner product spaces give quarter turns. -/
theorem of_isometry (J : E →ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x) (u : ι → E) :
    QuarterTurns u (fun i ↦ J (u i)) where
  iso i j := J.inner_map_map (u i) (u j)
  skew i j := by
    rw [← J.inner_map_map (u i) (J (u j)), hJ, inner_neg_right]


section ComplexSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

attribute [local instance] InnerProductSpace.complexToReal

omit [Fintype ι] in
theorem complex_quarterTurns (x : ι → H) :
    QuarterTurns x (fun i ↦ Complex.I • x i) where
  iso i j := by
    change (⟪Complex.I • x i, Complex.I • x j⟫_ℂ).re = (⟪x i, x j⟫_ℂ).re
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I,
      neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  skew i j := by
    change (⟪x i, Complex.I • x j⟫_ℂ).re = -(⟪Complex.I • x i, x j⟫_ℂ).re
    rw [inner_smul_left, inner_smul_right, Complex.conj_I, neg_mul, Complex.neg_re, neg_neg]

omit [Fintype ι] in
theorem complex_correlations (x : ι → H) (η : H) :
    correlations x (fun i ↦ Complex.I • x i) η = fun i ↦ ⟪x i, η⟫_ℂ := by
  funext i
  apply Complex.ext
  · rfl
  · change (⟪Complex.I • x i, η⟫_ℂ).re = (⟪x i, η⟫_ℂ).im
    simp [inner_smul_left]

omit [Fintype ι] in
theorem complex_gram (x : ι → H) :
    gram x (fun i ↦ Complex.I • x i) = Matrix.gram ℂ x :=
  Matrix.ext fun i j ↦ congrFun (complex_correlations x (x j)) i

theorem complex_span (x : ι → H) (η : H) :
    η ∈ pairedSpan x (fun i ↦ Complex.I • x i) ↔ η ∈ Submodule.span ℂ (Set.range x) := by
  rw [mem_pairedSpan_iff, Submodule.mem_span_range_iff_exists_fun ℂ]
  refine exists_congr fun c ↦ ?_
  have he : synth x (fun i ↦ Complex.I • x i) c = ∑ i, c i • x i := by
    apply Finset.sum_congr rfl
    intro i _
    change ((c i).re : ℂ) • x i + ((c i).im : ℂ) • Complex.I • x i = c i • x i
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  rw [he]

/-- The finite Gram–Schur inequality for vectors in any complex inner product space. -/
theorem complex_schur (x : ι → H) (η : H) :
    let G := Matrix.gram ℂ x
    let w := fun i ↦ ⟪x i, η⟫_ℂ
    G.PosSemidef ∧ w ∈ LinearMap.range G.mulVecLin ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).im = 0 ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).re ≤ ‖η‖ ^ 2 ∧
      ((star w ⬝ᵥ G.pinv *ᵥ w).re = ‖η‖ ^ 2 ↔ η ∈ Submodule.span ℂ (Set.range x)) := by
  have hs := (complex_quarterTurns x).schur η
  dsimp only at hs
  rw [complex_gram, complex_correlations, complex_span] at hs
  exact hs

end ComplexSpace


section RealSplit

/-- Extension of a real matrix by the canonical embedding into the complex numbers. -/
def complexify (D : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  D.map (algebraMap ℝ ℂ)

omit [Fintype ι] in
@[simp] theorem complexify_apply (D : Matrix ι ι ℝ) (i j : ι) :
    complexify D i j = (D i j : ℂ) := rfl

/-- The four Penrose equations are preserved by scalar extension. -/
theorem complexify_pinv (D : Matrix ι ι ℝ) :
    (complexify D).pinv = complexify D.pinv := by
  have hm := D.isMoorePenroseInverse_pinv
  have hf : Function.Semiconj (algebraMap ℝ ℂ) star star := by
    intro a
    change ((star a : ℝ) : ℂ) = star (a : ℂ)
    simp
  apply Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
  unfold complexify
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hm.1]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hm.2.1]
  · rw [← Matrix.map_mul]
    exact hm.2.2.1.map _ hf
  · rw [← Matrix.map_mul]
    exact hm.2.2.2.map _ hf

/-- The complex correlation vector with the sign convention of Theorem 1.3(b). -/
def flux (C P : ι → ℝ) : ι → ℂ := fun i ↦ ⟨C i, -P i⟩

theorem complexify_mulVec (D : Matrix ι ι ℝ) (z : ι → ℂ) :
    complexify D *ᵥ z = flux (D *ᵥ fun i ↦ (z i).re) (D *ᵥ fun i ↦ -(z i).im) := by
  funext i
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, flux, Complex.re_sum, Complex.im_sum,
      ← Finset.sum_neg_distrib]

theorem real_ranges (D : Matrix ι ι ℝ) (C P : ι → ℝ)
    (hr : flux C P ∈ LinearMap.range (complexify D).mulVecLin) :
    C ∈ LinearMap.range D.mulVecLin ∧ P ∈ LinearMap.range D.mulVecLin := by
  obtain ⟨z, hz⟩ := hr
  rw [mulVecLin_apply, complexify_mulVec] at hz
  constructor
  · exact ⟨fun i ↦ (z i).re, funext fun i ↦ congrArg Complex.re (congrFun hz i)⟩
  · exact ⟨fun i ↦ -(z i).im, funext fun i ↦ neg_injective (congrArg Complex.im (congrFun hz i))⟩

/-- The real part of the Schur term always splits, without invertibility. -/
theorem schur_split_re (D : Matrix ι ι ℝ) (C P : ι → ℝ) :
    (star (flux C P) ⬝ᵥ (complexify D).pinv *ᵥ flux C P).re =
      C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P := by
  rw [complexify_pinv, complexify_mulVec]
  simp only [flux, neg_neg, dotProduct, Complex.re_sum, Complex.mul_re, Pi.star_apply,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Finset.sum_add_distrib]


/-- Real Schur splitting and saturation for a real Gram matrix. The hypotheses
identify its entries and correlations. Both range statements are conclusions. -/
theorem QuarterTurns.real_schur (h : QuarterTurns u v) (η : E) (D : Matrix ι ι ℝ)
    (C P : ι → ℝ) (hD : gram u v = complexify D) (hw : correlations u v η = flux C P) :
    D.PosSemidef ∧ C ∈ LinearMap.range D.mulVecLin ∧ P ∈ LinearMap.range D.mulVecLin ∧
      star (flux C P) ⬝ᵥ (complexify D).pinv *ᵥ flux C P =
        (↑(C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P) : ℂ) ∧
      C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P ≤ ‖η‖ ^ 2 ∧
      (C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P = ‖η‖ ^ 2 ↔ η ∈ pairedSpan u v) := by
  have hreal : Matrix.gram ℝ u = D := by
    exact Matrix.ext fun i j ↦ congrArg Complex.re (congrFun (congrFun hD i) j)
  have hs := h.schur η
  dsimp only at hs
  rw [hD, hw, schur_split_re] at hs
  obtain ⟨_, hr, hi, hb, he⟩ := hs
  have ⟨hc, hp⟩ := real_ranges D C P hr
  exact ⟨hreal ▸ Matrix.posSemidef_gram ℝ u, hc, hp,
    Complex.ext (schur_split_re D C P) hi, hb, he⟩

/-- In the positive determinant branch the two real terms use the ordinary inverse. -/
theorem pinv_eq_inv_of_det_pos [DecidableEq ι] (D : Matrix ι ι ℝ) (hD : 0 < D.det) :
    D.pinv = D⁻¹ := by
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr hD.ne'
  apply Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
  rw [IsMoorePenroseInverse, D.mul_nonsing_inv hu, D.nonsing_inv_mul hu, one_mul, one_mul]
  exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩

end RealSplit

/-- Two identical nonzero modes give a singular Gram matrix and still capture
the entire energy of every scalar test vector. -/
theorem repeated_mode (z : ℂ) :
    let x : Fin 2 → ℂ := fun _ ↦ 1
    let w : Fin 2 → ℂ := fun _ ↦ z
    let G := Matrix.gram ℂ x
    G.det = 0 ∧ (star w ⬝ᵥ G.pinv *ᵥ w).re = ‖z‖ ^ 2 := by
  intro x w G
  have hm : z ∈ Submodule.span ℂ (Set.range x) := by
    simp [x]
  have hw : (fun i ↦ ⟪x i, z⟫_ℂ) = w := by
    funext i
    simp [x, w, RCLike.inner_apply]
  constructor
  · simp [G, Matrix.det_fin_two, x]
  · rw [← hw]
    exact (complex_schur x z).2.2.2.2.mpr hm

end MicromagneticDynamicsLaw.Gram
