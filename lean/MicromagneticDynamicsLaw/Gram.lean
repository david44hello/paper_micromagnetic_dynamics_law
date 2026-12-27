-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.GramTangent

/-!
# The planar Gram–Schur law

The two spatial derivatives are indexed by `Fin 2`. The test vector is the
negative of the time derivative. The measure can be spatial or a normalized
space-time measure. Only square-integrability and tangency of the spatial
fields are used, so the singular case requires no separate regularity.
-/

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Gram

open Matrix
open scoped InnerProductSpace ComplexOrder

open MeasureTheory

/-- The signed planar area tensor in the order x, y. -/
def epsilon : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The Hermitian planar block with imaginary upper-right entry `g`. -/
def planarGram (D : Matrix (Fin 2) (Fin 2) ℝ) (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  complexify D + (g * Complex.I) • epsilon

@[simp] theorem planarGram_zero (D : Matrix (Fin 2) (Fin 2) ℝ) :
    planarGram D 0 = complexify D := by simp [planarGram]

theorem planarGram_det_re (D : Matrix (Fin 2) (Fin 2) ℝ) (g : ℝ) :
    (planarGram D g).det.re = D.det - g ^ 2 := by
  simp [planarGram, epsilon, Matrix.det_fin_two]
  ring

/-- The determinant inequality holds also for a singular planar block. -/
theorem planarGram_det_bound {D : Matrix (Fin 2) (Fin 2) ℝ} {g : ℝ}
    (h : (planarGram D g).PosSemidef) : g ^ 2 ≤ D.det := by
  have hr := (Complex.nonneg_iff.mp h.det_nonneg).1
  rwa [planarGram_det_re, sub_nonneg] at hr

variable {X : Type*} [MeasurableSpace X]

/-- Symmetric planar dissipation tensor. -/
def dissipation (μ : Measure X) (U : Fin 2 → X → Vec3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ x, ⟪U i x, U j x⟫_ℝ ∂μ

/-- Negative dot products of the spatial fields with the time derivative. -/
def mixed (μ : Measure X) (U : Fin 2 → X → Vec3) (t : X → Vec3) : Fin 2 → ℝ :=
  fun i ↦ -(∫ x, ⟪U i x, t x⟫_ℝ ∂μ)

/-- Topological fluxes paired with the time derivative. -/
def topological (μ : Measure X) (m : X → Vec3) (U : Fin 2 → X → Vec3) (t : X → Vec3) :
    Fin 2 → ℝ :=
  fun i ↦ ∫ x, ⟪m x, cross (U i x) (t x)⟫_ℝ ∂μ

/-- Integral of the oriented area density of the spatial fields. -/
def gyro (μ : Measure X) (m : X → Vec3) (U : Fin 2 → X → Vec3) : ℝ :=
  ∫ x, ⟪m x, cross (U 0 x) (U 1 x)⟫_ℝ ∂μ

/-- Topological charge per thickness, real valued without a quantization assumption. -/
def charge (μ : Measure X) (m : X → Vec3) (U : Fin 2 → X → Vec3) (h : ℝ) : ℝ :=
  (∫ x, (4 * Real.pi)⁻¹ * ⟪m x, cross (U 0 x) (U 1 x)⟫_ℝ ∂μ) / h

theorem gyro_charge (μ : Measure X) (m : X → Vec3) (U : Fin 2 → X → Vec3)
    {h : ℝ} (hh : 0 < h) : gyro μ m U = 4 * Real.pi * charge μ m U h * h := by
  rw [charge, integral_const_mul, mul_assoc (4 * Real.pi), div_mul_cancel₀ _ hh.ne', ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem triple_self (m u : Vec3) : ⟪m, cross u u⟫_ℝ = 0 := by
  simp [cross]

theorem triple_swap (m u v : Vec3) : ⟪m, cross u v⟫_ℝ = -⟪m, cross v u⟫_ℝ := by
  simp only [inner_dot, cross]
  rw [← dotProduct_neg, cross_anticomm]

theorem tangentGram_eq (μ : Measure X) (m : X → Vec3) (U : Fin 2 → X → Vec3) :
    tangentGram μ m U = planarGram (dissipation μ U) (gyro μ m U) := by
  have h10 : (∫ x, ⟪m x, cross (U 1 x) (U 0 x)⟫_ℝ ∂μ) = -gyro μ m U := by
    simp only [gyro, triple_swap _ (U 1 _) (U 0 _), integral_neg]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [tangentGram, pairing, planarGram, epsilon, dissipation, triple_self, h10, gyro]

theorem pairing_neg (μ : Measure X) (m : X → Vec3) (U : Fin 2 → X → Vec3) (t : X → Vec3) :
    (fun i ↦ pairing μ m (U i) (-t)) = flux (mixed μ U t) (topological μ m U t) := by
  funext i
  simp only [pairing, flux, mixed, topological, Pi.neg_apply, ← cross_triple, inner_neg_right,
    integral_neg]

variable {μ : Measure X} {m t : X → Vec3} {U : Fin 2 → X → Vec3} {h : ℝ}

/-- Real positive semidefiniteness is independent of the topological charge. -/
theorem dissipation_posSemidef (hu : ∀ i, MemLp (U i) 2 μ) :
    (dissipation μ U).PosSemidef := by
  have hD : dissipation μ U = Matrix.gram ℝ (liftFamily hu) := by
    exact Matrix.ext fun i j ↦ (inner_toLp (hu i) (hu j)).symm
  rw [hD]
  exact Matrix.posSemidef_gram ℝ _

/-- Anisotropic Belavin–Polyakov estimate with the charge normalized by thickness. -/
theorem belavin_polyakov (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (hh : 0 < h) :
    4 * Real.pi * |charge μ m U h| * h ≤ Real.sqrt (dissipation μ U).det := by
  have hg := tangent_posSemidef hm hunit hu ht
  rw [tangentGram_eq] at hg
  have hb := Real.abs_le_sqrt (planarGram_det_bound hg)
  rwa [gyro_charge μ m U hh, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (by positivity :
    0 < 4 * Real.pi)] at hb


/-- Theorem 1.3(b), both branches of the planar Gram–Schur law, with saturation.
There is no rank hypothesis on either matrix. -/
theorem planar_schur (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (htime : MemLp t 2 μ) :
    let D := dissipation μ U
    let G := planarGram D (gyro μ m U)
    let w := flux (mixed μ U t) (topological μ m U t)
    let d := ∫ x, ‖t x‖ ^ 2 ∂μ
    G.PosSemidef ∧ w ∈ LinearMap.range G.mulVecLin ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).im = 0 ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).re ≤ d ∧
      ((star w ⬝ᵥ G.pinv *ᵥ w).re = d ↔
        ∃ a b : Fin 2 → ℝ, ∀ᵐ x ∂μ,
          -t x = ∑ i, (a i • U i x + b i • cross (m x) (U i x))) := by
  have hs := tangent_schur hm hunit hu ht htime.neg
  dsimp only at hs
  rw [tangentGram_eq, pairing_neg] at hs
  simpa only [Pi.neg_apply, norm_neg] using hs

/-- Theorem 1.3(b), neutral case. Both correlations belong to the range
of the real tensor, and the complex Schur term splits into real energies. -/
theorem neutral_schur (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (htime : MemLp t 2 μ) (hh : 0 < h) (hQ : charge μ m U h = 0) :
    let D := dissipation μ U
    let C := mixed μ U t
    let P := topological μ m U t
    let d := ∫ x, ‖t x‖ ^ 2 ∂μ
    D.PosSemidef ∧ C ∈ LinearMap.range D.mulVecLin ∧ P ∈ LinearMap.range D.mulVecLin ∧
      star (flux C P) ⬝ᵥ (complexify D).pinv *ᵥ flux C P =
        (↑(C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P) : ℂ) ∧
      C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P ≤ d ∧
      (C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P = d ↔
        ∃ a b : Fin 2 → ℝ, ∀ᵐ x ∂μ,
          -t x = ∑ i, (a i • U i x + b i • cross (m x) (U i x))) := by
  have hr : ∀ i, MemLp (rotated m U i) 2 μ := fun i ↦ cross_memLp hm hunit (hu i) (ht i)
  have hD : gram (liftFamily hu) (liftFamily hr) = complexify (dissipation μ U) := by
    rw [gram_liftFamily, tangentGram_eq, gyro_charge μ m U hh, hQ, mul_zero,
      zero_mul, planarGram_zero]
  have hw : correlations (liftFamily hu) (liftFamily hr) (htime.neg.toLp (-t)) =
      flux (mixed μ U t) (topological μ m U t) := by
    rw [correlations_liftFamily, pairing_neg]
  have hs := (tangent_turns hunit hu ht hr).real_schur _ _ _ _ hD hw
  rw [norm_sq_toLp, mem_pairedSpan_liftFamily] at hs
  simpa only [Pi.neg_apply, norm_neg, rotated] using hs

/-- Nonsingular specialization of the neutral estimate. -/
theorem neutral_inv_bound (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (htime : MemLp t 2 μ) (hh : 0 < h) (hQ : charge μ m U h = 0)
    (hdet : 0 < (dissipation μ U).det) :
    let D := dissipation μ U
    let C := mixed μ U t
    let P := topological μ m U t
    C ⬝ᵥ D⁻¹ *ᵥ C + P ⬝ᵥ D⁻¹ *ᵥ P ≤ ∫ x, ‖t x‖ ^ 2 ∂μ := by
  have hb := (neutral_schur hm hunit hu ht htime hh hQ).2.2.2.2.1
  rwa [pinv_eq_inv_of_det_pos _ hdet] at hb


/-- On a column combination even a singular Hermitian matrix gives the
ordinary quadratic form in the coefficients. -/
theorem pinv_on_columns {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (z : ι → ℂ) :
    star (A *ᵥ z) ⬝ᵥ A.pinv *ᵥ (A *ᵥ z) = star z ⬝ᵥ A *ᵥ z := by
  rw [star_mulVec, ha.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    mul_pinv_mul_self]

/-- Real velocity coefficients isolate the real tensor in the quadratic form. -/
theorem planar_pinv_on_columns {D : Matrix (Fin 2) (Fin 2) ℝ} {g : ℝ}
    {w : Fin 2 → ℂ} (hG : (planarGram D g).PosSemidef) (v : Fin 2 → ℝ)
    (hw : planarGram D g *ᵥ (fun i ↦ (v i : ℂ)) = w) :
    (star w ⬝ᵥ (planarGram D g).pinv *ᵥ w).re = v ⬝ᵥ D *ᵥ v := by
  rw [← hw, pinv_on_columns hG.isHermitian]
  simp only [Matrix.mulVec, Matrix.vec2_dotProduct, Pi.star_apply]
  simp [planarGram, epsilon]

/-- Rigid translation saturates the Schur bound, with no determinant condition.
On a space-time measure the same velocity must work almost everywhere. -/
theorem rigid_saturation (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (htime : MemLp t 2 μ) (v : Fin 2 → ℝ) (hv : ∀ᵐ x ∂μ, -t x = ∑ i, v i • U i x) :
    let D := dissipation μ U
    let G := planarGram D (gyro μ m U)
    let w := flux (mixed μ U t) (topological μ m U t)
    G *ᵥ (fun i ↦ (v i : ℂ)) = w ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).re = v ⬝ᵥ D *ᵥ v ∧
      (∫ x, ‖t x‖ ^ 2 ∂μ) = v ⬝ᵥ D *ᵥ v := by
  have hr : ∀ i, MemLp (rotated m U i) 2 μ := fun i ↦ cross_memLp hm hunit (hu i) (ht i)
  have he : synth (liftFamily hu) (liftFamily hr) (fun i ↦ (v i : ℂ)) =
      htime.neg.toLp (-t) := by
    apply Lp.ext
    refine (synth_ae hu hr _).trans (Filter.EventuallyEq.trans ?_ htime.neg.coeFn_toLp.symm)
    filter_upwards [hv] with x hx
    simp only [Pi.neg_apply, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, hx]
  have hw := (tangent_turns hunit hu ht hr).mulVec_eq (fun i ↦ (v i : ℂ))
  rw [he, gram_liftFamily, tangentGram_eq, correlations_liftFamily, pairing_neg] at hw
  have hs := planar_schur hm hunit hu ht htime
  have hd := planar_pinv_on_columns hs.1 v hw
  refine ⟨hw, hd, Eq.trans ?_ hd⟩
  symm
  apply hs.2.2.2.2.mpr
  exact ⟨v, 0, by simpa only [Pi.zero_apply, zero_smul, add_zero] using hv⟩


/-- Planar guiding velocity determined by the two fluxes for nonzero charge. -/
def guidingVelocity (g : ℝ) (P : Fin 2 → ℝ) : Fin 2 → ℝ := ![P 1 / g, -P 0 / g]

theorem flux_residual (D : Matrix (Fin 2) (Fin 2) ℝ) (C P : Fin 2 → ℝ)
    {g : ℝ} (hg : g ≠ 0) :
    let v := guidingVelocity g P
    flux C P - planarGram D g *ᵥ (fun i ↦ (v i : ℂ)) =
      fun i ↦ ((C i - (D *ᵥ v) i : ℝ) : ℂ) := by
  dsimp only
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [Matrix.mulVec, Matrix.vec2_dotProduct, Pi.sub_apply] <;>
    simp [flux, planarGram, epsilon, guidingVelocity] <;> field_simp <;> ring

/-- Charged singular case of Theorem 1.3(b). The adjugate annihilates
the flux residual because the correlations are in the range. Its imaginary
part identifies both real correlations, so the pseudoinverse cost is exactly
the real translation cost even for a deforming field. -/
theorem charged_singular_schur (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (htime : MemLp t 2 μ) (hg : gyro μ m U ≠ 0)
    (hdet : (dissipation μ U).det = gyro μ m U ^ 2) :
    let D := dissipation μ U
    let G := planarGram D (gyro μ m U)
    let C := mixed μ U t
    let P := topological μ m U t
    let w := flux C P
    let v := guidingVelocity (gyro μ m U) P
    C = D *ᵥ v ∧ (star w ⬝ᵥ G.pinv *ᵥ w).re = v ⬝ᵥ D *ᵥ v ∧
      v ⬝ᵥ D *ᵥ v ≤ ∫ x, ‖t x‖ ^ 2 ∂μ := by
  intro D G C P w v
  have hs := planar_schur hm hunit hu ht htime
  have hd : G.det = 0 := by
    apply Complex.ext
    · rw [show G = planarGram D (gyro μ m U) from rfl, planarGram_det_re,
        show D.det = _ from hdet, sub_self, Complex.zero_re]
    · exact (Complex.nonneg_iff.mp hs.1.det_nonneg).2.symm
  have hr : w - G *ᵥ (fun i ↦ (v i : ℂ)) =
      fun i ↦ ((C i - (D *ᵥ v) i : ℝ) : ℂ) := flux_residual D C P hg
  have ha : G.adjugate *ᵥ (fun i ↦ ((C i - (D *ᵥ v) i : ℝ) : ℂ)) = 0 := by
    obtain ⟨z, hz⟩ := hs.2.1
    change G *ᵥ z = w at hz
    rw [← hr, ← hz, ← mulVec_sub, mulVec_mulVec, adjugate_mul, hd, zero_smul, zero_mulVec]
  have hc : C = D *ᵥ v := by
    have h₀ := congrArg Complex.im (congrFun ha 0)
    have h₁ := congrArg Complex.im (congrFun ha 1)
    simp only [adjugate_fin_two, Matrix.mulVec, Matrix.vec2_dotProduct] at h₀ h₁
    simp [G, planarGram, epsilon, hg] at h₀ h₁
    funext i
    simp only [Matrix.mulVec, Matrix.vec2_dotProduct]
    fin_cases i
    · exact sub_eq_zero.mp h₁
    · exact sub_eq_zero.mp h₀
  have hw : G *ᵥ (fun i ↦ (v i : ℂ)) = w := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [hr, hc]
    funext i
    simp
  have he := planar_pinv_on_columns hs.1 v hw
  exact ⟨hc, he, he.symm.trans_le hs.2.2.2.1⟩


open WithLp in
/-- A one-point tangent model at the north pole. The two spatial fields coincide.
Both real correlations are nonzero, and the singular neutral estimate is sharp. -/
theorem singular_neutral_example :
    let μ : Measure Unit := Measure.dirac ()
    let m : Unit → Vec3 := fun _ ↦ toLp 2 ![0, 0, 1]
    let U : Fin 2 → Unit → Vec3 := fun _ _ ↦ toLp 2 ![1, 0, 0]
    let t : Unit → Vec3 := fun _ ↦ toLp 2 ![-1, 1, 0]
    let D := dissipation μ U
    let C := mixed μ U t
    let P := topological μ m U t
    charge μ m U 1 = 0 ∧ D.det = 0 ∧ D 0 0 = 1 ∧ C 0 = 1 ∧ P 0 = 1 ∧
      C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P = 2 ∧ (∫ x, ‖t x‖ ^ 2 ∂μ) = 2 := by
  intro μ m U t D C P
  have hQ : charge μ m U 1 = 0 := by simp [charge, U, triple_self]
  have hm : ∀ᵐ x ∂μ, ‖m x‖ = 1 := by
    filter_upwards with x
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq]
    rw [inner_dot]
    simp [m]
  have hu : ∀ i, MemLp (U i) 2 μ := fun _ ↦ memLp_const _
  have ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0 := by
    intro i
    filter_upwards with x
    simp [m, U, inner_dot]
  have hd : (∫ x, ‖t x‖ ^ 2 ∂μ) = 2 := by
    rw [show μ = Measure.dirac () from rfl, integral_dirac, ← real_inner_self_eq_norm_sq]
    rw [inner_dot]
    norm_num [t]
  have hs := neutral_schur (m := m) (t := t) measurable_const hm hu ht (memLp_const _)
    zero_lt_one hQ
  refine ⟨hQ, ?_, ?_, ?_, ?_, Eq.trans (hs.2.2.2.2.2.mpr ?_) hd, hd⟩
  · simp [D, dissipation, Matrix.det_fin_two, U]
  · simp only [D, dissipation, Matrix.of_apply, inner_dot]
    simp [U, μ]
  · simp [C, mixed, U, t, μ, inner_dot]
  · simp only [P, topological, inner_dot]
    simp [U, m, t, μ, cross, cross_apply]
  · refine ⟨![1, 0], ![-1, 0], ?_⟩
    filter_upwards with x
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, U, t, m, cross, cross_apply]


namespace Window

/-! ## The normalized space-time measure and actual time averages -/

/-- Unnormalized product measure, time first. -/
def slab (μ : Measure X) (T : ℝ) : Measure (ℝ × X) :=
  (volume.restrict (Set.Icc 0 T)).prod μ

/-- The normalization used for time averages. -/
def normalized (μ : Measure X) (T : ℝ) : Measure (ℝ × X) :=
  ENNReal.ofReal T⁻¹ • slab μ T

def mean (T : ℝ) (f : ℝ → ℝ) : ℝ := (∫ s in Set.Icc 0 T, f s) / T

def meanD (μ : Measure X) (T : ℝ) (A : Fin 2 → ℝ × X → Vec3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ mean T fun s ↦ dissipation μ (fun k x ↦ A k (s, x)) i j

def meanC (μ : Measure X) (T : ℝ) (A : Fin 2 → ℝ × X → Vec3) (b : ℝ × X → Vec3) :
    Fin 2 → ℝ :=
  fun i ↦ mean T fun s ↦ mixed μ (fun k x ↦ A k (s, x)) (fun x ↦ b (s, x)) i

def meanP (μ : Measure X) (T : ℝ) (n : ℝ × X → Vec3)
    (A : Fin 2 → ℝ × X → Vec3) (b : ℝ × X → Vec3) : Fin 2 → ℝ :=
  fun i ↦ mean T fun s ↦ topological μ (fun x ↦ n (s, x))
    (fun k x ↦ A k (s, x)) (fun x ↦ b (s, x)) i

def meanGyro (μ : Measure X) (T : ℝ) (n : ℝ × X → Vec3)
    (A : Fin 2 → ℝ × X → Vec3) : ℝ :=
  mean T fun s ↦ gyro μ (fun x ↦ n (s, x)) (fun k x ↦ A k (s, x))

/-- If the spatial charge is conserved, the averaged gyrotropic coefficient
equals the same signed coefficient at each regular time. -/
theorem meanGyro_of_constant_charge {T Q : ℝ} (hT : 0 < T) (hh : 0 < h)
    {n : ℝ × X → Vec3} {A : Fin 2 → ℝ × X → Vec3}
    (hQ : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      charge μ (fun x ↦ n (s, x)) (fun k x ↦ A k (s, x)) h = Q) :
    meanGyro μ T n A = 4 * Real.pi * Q * h := by
  have he : (fun s ↦ gyro μ (fun x ↦ n (s, x)) (fun k x ↦ A k (s, x))) =ᵐ[
      volume.restrict (Set.Icc 0 T)] fun _ ↦ 4 * Real.pi * Q * h := by
    filter_upwards [hQ] with s hs
    rw [gyro_charge μ _ _ hh, hs]
  rw [meanGyro, mean, integral_congr_ae he, setIntegral_const, Real.volume_real_Icc_of_le hT.le,
      sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ hT.ne']

variable [SFinite μ] {T : ℝ} {n b : ℝ × X → Vec3} {A : Fin 2 → ℝ × X → Vec3}

theorem integral_eq_mean (hT : 0 < T) {f : ℝ × X → ℝ} (hf : Integrable f (slab μ T)) :
    (∫ z, f z ∂normalized μ T) = mean T fun s ↦ ∫ x, f (s, x) ∂μ := by
  rw [normalized, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, slab, integral_prod f hf, mean, div_eq_inv_mul]

theorem dissipation_eq (hT : 0 < T) (hu : ∀ i, MemLp (A i) 2 (slab μ T)) :
    dissipation (normalized μ T) A = meanD μ T A :=
  Matrix.ext fun i j ↦ integral_eq_mean hT (integrable_dot (hu i) (hu j))

theorem mixed_eq (hT : 0 < T) (hu : ∀ i, MemLp (A i) 2 (slab μ T))
    (hb : MemLp b 2 (slab μ T)) :
    mixed (normalized μ T) A b = meanC μ T A b := by
  funext i
  simp only [meanC, mixed, integral_eq_mean hT (integrable_dot (hu i) hb), mean,
    integral_neg, neg_div]

theorem topological_eq (hT : 0 < T) (hm : Measurable n)
    (hunit : ∀ᵐ z ∂slab μ T, ‖n z‖ = 1) (hu : ∀ i, MemLp (A i) 2 (slab μ T))
    (ht : ∀ i, ∀ᵐ z ∂slab μ T, ⟪n z, A i z⟫_ℝ = 0) (hb : MemLp b 2 (slab μ T)) :
    topological (normalized μ T) n A b = meanP μ T n A b :=
  funext fun i ↦ integral_eq_mean hT (integrable_triple hm hunit (hu i) (ht i) hb)

theorem gyro_eq (hT : 0 < T) (hm : Measurable n) (hunit : ∀ᵐ z ∂slab μ T, ‖n z‖ = 1)
    (hu : ∀ i, MemLp (A i) 2 (slab μ T))
    (ht : ∀ i, ∀ᵐ z ∂slab μ T, ⟪n z, A i z⟫_ℝ = 0) :
    gyro (normalized μ T) n A = meanGyro μ T n A :=
  integral_eq_mean hT (integrable_triple hm hunit (hu 0) (ht 0) (hu 1))

theorem energy_eq (hT : 0 < T) (hb : MemLp b 2 (slab μ T)) :
    (∫ z, ‖b z‖ ^ 2 ∂normalized μ T) = mean T fun s ↦ ∫ x, ‖b (s, x)‖ ^ 2 ∂μ := by
  apply integral_eq_mean hT
  simpa only [real_inner_self_eq_norm_sq] using integrable_dot hb hb


/-- The averaged Schur law uses the pseudoinverse of the averaged matrix.
The same real coefficients characterize equality on the entire space-time slab. -/
theorem schur (hT : 0 < T) (hm : Measurable n) (hunit : ∀ᵐ z ∂slab μ T, ‖n z‖ = 1)
    (hu : ∀ i, MemLp (A i) 2 (slab μ T))
    (ht : ∀ i, ∀ᵐ z ∂slab μ T, ⟪n z, A i z⟫_ℝ = 0) (hb : MemLp b 2 (slab μ T)) :
    let G := planarGram (meanD μ T A) (meanGyro μ T n A)
    let w := flux (meanC μ T A b) (meanP μ T n A b)
    let d := mean T fun s ↦ ∫ x, ‖b (s, x)‖ ^ 2 ∂μ
    G.PosSemidef ∧ w ∈ LinearMap.range G.mulVecLin ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).im = 0 ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).re ≤ d ∧
      ((star w ⬝ᵥ G.pinv *ᵥ w).re = d ↔
        ∃ a c : Fin 2 → ℝ, ∀ᵐ z ∂slab μ T,
          -b z = ∑ i, (a i • A i z + c i • cross (n z) (A i z))) := by
  have hs := planar_schur (μ := normalized μ T) hm
    (Measure.ae_smul_measure hunit (ENNReal.ofReal T⁻¹))
    (fun i ↦ (hu i).smul_measure ENNReal.ofReal_ne_top)
    (fun i ↦ Measure.ae_smul_measure (ht i) (ENNReal.ofReal T⁻¹))
    (hb.smul_measure ENNReal.ofReal_ne_top)
  dsimp only at hs
  rw [dissipation_eq hT hu, gyro_eq hT hm hunit hu ht, mixed_eq hT hu hb,
    topological_eq hT hm hunit hu ht hb, energy_eq hT hb] at hs
  have hn : ENNReal.ofReal T⁻¹ ≠ 0 := by positivity
  simpa only [normalized, Measure.ae_ennreal_smul_measure_iff hn] using hs

/-- The neutral estimate for actual iterated averages, even if the averaged
tensor is singular. Conservation of zero spatial charge is explicit. -/
theorem neutral (hT : 0 < T) (hm : Measurable n) (hunit : ∀ᵐ z ∂slab μ T, ‖n z‖ = 1)
    (hu : ∀ i, MemLp (A i) 2 (slab μ T))
    (ht : ∀ i, ∀ᵐ z ∂slab μ T, ⟪n z, A i z⟫_ℝ = 0) (hb : MemLp b 2 (slab μ T))
    (hh : 0 < h) (hQ : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      charge μ (fun x ↦ n (s, x)) (fun k x ↦ A k (s, x)) h = 0) :
    let D := meanD μ T A
    let C := meanC μ T A b
    let P := meanP μ T n A b
    let d := mean T fun s ↦ ∫ x, ‖b (s, x)‖ ^ 2 ∂μ
    D.PosSemidef ∧ C ∈ LinearMap.range D.mulVecLin ∧ P ∈ LinearMap.range D.mulVecLin ∧
      star (flux C P) ⬝ᵥ (complexify D).pinv *ᵥ flux C P =
        (↑(C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P) : ℂ) ∧
      C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P ≤ d ∧
      (C ⬝ᵥ D.pinv *ᵥ C + P ⬝ᵥ D.pinv *ᵥ P = d ↔
        ∃ a c : Fin 2 → ℝ, ∀ᵐ z ∂slab μ T,
          -b z = ∑ i, (a i • A i z + c i • cross (n z) (A i z))) := by
  have hg := gyro_eq hT hm hunit hu ht
  rw [gyro_charge _ _ _ hh, meanGyro_of_constant_charge hT hh hQ] at hg
  have hzero : charge (normalized μ T) n A h = 0 :=
    mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) (mul_right_cancel₀ hh.ne' hg)
  have hs := neutral_schur (μ := normalized μ T) hm
    (Measure.ae_smul_measure hunit (ENNReal.ofReal T⁻¹))
    (fun i ↦ (hu i).smul_measure ENNReal.ofReal_ne_top)
    (fun i ↦ Measure.ae_smul_measure (ht i) (ENNReal.ofReal T⁻¹))
    (hb.smul_measure ENNReal.ofReal_ne_top) hh hzero
  dsimp only at hs
  rw [dissipation_eq hT hu, mixed_eq hT hu hb, topological_eq hT hm hunit hu ht hb,
    energy_eq hT hb] at hs
  have hn : ENNReal.ofReal T⁻¹ ≠ 0 := by positivity
  simpa only [normalized, Measure.ae_ennreal_smul_measure_iff hn] using hs

/-- Charged singular Schur cost for iterated time averages with a common
spatial charge. The averaged velocity is obtained from the averaged flux. -/
theorem charged_singular {Q : ℝ} (hT : 0 < T) (hm : Measurable n)
    (hunit : ∀ᵐ z ∂slab μ T, ‖n z‖ = 1) (hu : ∀ i, MemLp (A i) 2 (slab μ T))
    (ht : ∀ i, ∀ᵐ z ∂slab μ T, ⟪n z, A i z⟫_ℝ = 0) (hb : MemLp b 2 (slab μ T))
    (hh : 0 < h) (hne : Q ≠ 0) (hQ : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      charge μ (fun x ↦ n (s, x)) (fun k x ↦ A k (s, x)) h = Q)
    (hdet : (meanD μ T A).det = (4 * Real.pi * Q * h) ^ 2) :
    let D := meanD μ T A
    let G := planarGram D (4 * Real.pi * Q * h)
    let C := meanC μ T A b
    let P := meanP μ T n A b
    let w := flux C P
    let v := guidingVelocity (4 * Real.pi * Q * h) P
    C = D *ᵥ v ∧ (star w ⬝ᵥ G.pinv *ᵥ w).re = v ⬝ᵥ D *ᵥ v ∧
      v ⬝ᵥ D *ᵥ v ≤ mean T fun s ↦ ∫ x, ‖b (s, x)‖ ^ 2 ∂μ := by
  have hg := (gyro_eq hT hm hunit hu ht).trans (meanGyro_of_constant_charge hT hh hQ)
  have hs := charged_singular_schur (μ := normalized μ T) hm
    (Measure.ae_smul_measure hunit (ENNReal.ofReal T⁻¹))
    (fun i ↦ (hu i).smul_measure ENNReal.ofReal_ne_top)
    (fun i ↦ Measure.ae_smul_measure (ht i) (ENNReal.ofReal T⁻¹))
    (hb.smul_measure ENNReal.ofReal_ne_top) (by rw [hg]; positivity)
    (by rw [hg, dissipation_eq hT hu, hdet])
  dsimp only at hs
  rwa [dissipation_eq hT hu, hg, mixed_eq hT hu hb, topological_eq hT hm hunit hu ht hb,
    energy_eq hT hb] at hs

end Window

end MicromagneticDynamicsLaw.Gram
