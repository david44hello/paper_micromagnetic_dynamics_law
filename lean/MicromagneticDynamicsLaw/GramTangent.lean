-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.GramCore

/-!
# Tangent fields on the sphere

Use raw vector-valued functions in integrals. Square-integrability supplies the
corresponding Hilbert vectors. The equality criterion uses constant coefficients
and holds almost everywhere for the raw functions.
-/

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Gram

open Matrix
open scoped InnerProductSpace ComplexOrder

open MeasureTheory WithLp

/-- Three-dimensional Euclidean space with the real Euclidean inner product. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The oriented vector product in the Euclidean norm. -/
def cross (m u : Vec3) : Vec3 := toLp 2 (ofLp m ⨯₃ ofLp u)

theorem continuous_cross : Continuous (Function.uncurry cross) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

theorem inner_dot (a b : Vec3) : ⟪a, b⟫_ℝ = ofLp a ⬝ᵥ ofLp b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem cross_iso {m u : Vec3} (hm : ‖m‖ = 1) (hu : ⟪m, u⟫_ℝ = 0) (v : Vec3) :
    ⟪cross m u, cross m v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hmm : ⟪m, m⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hum : ⟪u, m⟫_ℝ = 0 := by rw [real_inner_comm, hu]
  simp only [inner_dot, cross, cross_dot_cross] at hmm hum ⊢
  rw [hmm, hum, mul_zero, sub_zero, one_mul]

theorem cross_norm {m u : Vec3} (hm : ‖m‖ = 1) (hu : ⟪m, u⟫_ℝ = 0) :
    ‖cross m u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, cross_iso hm hu]

theorem cross_triple (m u v : Vec3) :
    ⟪cross m u, v⟫_ℝ = ⟪m, cross u v⟫_ℝ := by
  rw [real_inner_comm, inner_dot, inner_dot]
  exact triple_product_permutation (ofLp v) (ofLp m) (ofLp u)

theorem cross_skew (m u v : Vec3) :
    ⟪u, cross m v⟫_ℝ = -⟪cross m u, v⟫_ℝ := by
  rw [cross_triple]
  simp only [inner_dot, cross]
  rw [triple_product_permutation (ofLp u), ← dotProduct_neg, cross_anticomm]

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
  {m u v η : X → Vec3}

/-- The rotated field is square-integrable, including on spaces of infinite measure. -/
theorem cross_memLp (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : MemLp u 2 μ) (ht : ∀ᵐ x ∂μ, ⟪m x, u x⟫_ℝ = 0) :
    MemLp (fun x ↦ cross (m x) (u x)) 2 μ := by
  refine hu.of_le (continuous_cross.comp_aestronglyMeasurable₂
    hm.aestronglyMeasurable hu.aestronglyMeasurable) ?_
  filter_upwards [hunit, ht] with x hx htx
  exact (cross_norm hx htx).le

/-- The dot-product integrals in the Gram matrix exist. -/
theorem integrable_dot (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ⟪u x, v x⟫_ℝ) μ := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- The triple-product integrals in the Gram matrix exist. -/
theorem integrable_triple (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : MemLp u 2 μ) (ht : ∀ᵐ x ∂μ, ⟪m x, u x⟫_ℝ = 0) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ⟪m x, cross (u x) (v x)⟫_ℝ) μ := by
  simpa only [cross_triple] using integrable_dot (cross_memLp hm hunit hu ht) hv

theorem inner_toLp (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, ⟪u x, v x⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem norm_sq_toLp (hη : MemLp η 2 μ) :
    ‖hη.toLp η‖ ^ 2 = ∫ x, ‖η x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [real_inner_self_eq_norm_sq]


/-- The imaginary part is the integral of the scalar triple product. -/
def pairing (μ : Measure X) (m u v : X → Vec3) : ℂ :=
  ⟨∫ x, ⟪u x, v x⟫_ℝ ∂μ, ∫ x, ⟪m x, cross (u x) (v x)⟫_ℝ ∂μ⟩

/-- Matrix of the integral pairings from Lemma 2.2. -/
def tangentGram (μ : Measure X) (m : X → Vec3) (U : ι → X → Vec3) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ pairing μ m (U i) (U j)

/-- Pointwise rotations of a family of fields. -/
def rotated (m : X → Vec3) (U : ι → X → Vec3) : ι → X → Vec3 :=
  fun i x ↦ cross (m x) (U i x)

variable {U V : ι → X → Vec3}

/-- Lift a family of square-integrable representatives into the real Hilbert space. -/
def liftFamily (hu : ∀ i, MemLp (U i) 2 μ) : ι → Lp Vec3 2 μ :=
  fun i ↦ (hu i).toLp (U i)

theorem tangent_turns (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1) (hu : ∀ i, MemLp (U i) 2 μ)
    (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (hr : ∀ i, MemLp (rotated m U i) 2 μ) :
    QuarterTurns (liftFamily hu) (liftFamily hr) where
  iso i j := by
    simp only [liftFamily, inner_toLp]
    apply integral_congr_ae
    filter_upwards [hunit, ht i] with x hx htx
    exact cross_iso hx htx _
  skew i j := by
    simp only [liftFamily, inner_toLp, rotated, cross_skew, integral_neg]

theorem correlations_liftFamily (hu : ∀ i, MemLp (U i) 2 μ)
    (hr : ∀ i, MemLp (rotated m U i) 2 μ) (hη : MemLp η 2 μ) :
    correlations (liftFamily hu) (liftFamily hr) (hη.toLp η) =
      fun i ↦ pairing μ m (U i) η := by
  funext i
  simp only [correlations, liftFamily, pairing, inner_toLp, rotated, cross_triple]

theorem gram_liftFamily (hu : ∀ i, MemLp (U i) 2 μ)
    (hr : ∀ i, MemLp (rotated m U i) 2 μ) :
    gram (liftFamily hu) (liftFamily hr) = tangentGram μ m U :=
  Matrix.ext fun i j ↦ congrFun (correlations_liftFamily hu hr (hu j)) i

/-- Lemma 2.2(1) on an arbitrary measure space. -/
theorem tangent_posSemidef [Fintype ι] (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0) :
    (tangentGram μ m U).PosSemidef := by
  have hr : ∀ i, MemLp (rotated m U i) 2 μ := fun i ↦ cross_memLp hm hunit (hu i) (ht i)
  rw [← gram_liftFamily hu hr]
  exact (tangent_turns hunit hu ht hr).posSemidef

variable [Fintype ι]

/-- Evaluation of synthesis commutes almost everywhere with the finite sum. -/
theorem synth_ae (hu : ∀ i, MemLp (U i) 2 μ) (hv : ∀ i, MemLp (V i) 2 μ) (c : ι → ℂ) :
    ⇑(synth (liftFamily hu) (liftFamily hv) c) =ᵐ[μ]
      fun x ↦ ∑ i, ((c i).re • U i x + (c i).im • V i x) := by
  have hterm (i : ι) :
      ⇑((c i).re • liftFamily hu i + (c i).im • liftFamily hv i) =ᵐ[μ]
        fun x ↦ (c i).re • U i x + (c i).im • V i x := by
    refine (Lp.coeFn_add _ _).trans ?_
    exact ((Lp.coeFn_smul _ _).trans ((hu i).coeFn_toLp.const_smul _)).add
      ((Lp.coeFn_smul _ _).trans ((hv i).coeFn_toLp.const_smul _))
  unfold synth
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hterm] with x hx
  exact Finset.sum_congr rfl (fun i _ ↦ hx i)

/-- Membership in the paired span is an a.e. equality with constant real coefficients. -/
theorem mem_pairedSpan_liftFamily (hu : ∀ i, MemLp (U i) 2 μ)
    (hv : ∀ i, MemLp (V i) 2 μ) (hη : MemLp η 2 μ) :
    hη.toLp η ∈ pairedSpan (liftFamily hu) (liftFamily hv) ↔
      ∃ a b : ι → ℝ, ∀ᵐ x ∂μ, η x = ∑ i, (a i • U i x + b i • V i x) := by
  rw [mem_pairedSpan_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h := synth_ae hu hv c
    rw [hc] at h
    exact ⟨_, _, hη.coeFn_toLp.symm.trans h⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨fun i ↦ ⟨a i, b i⟩, Lp.ext ?_⟩
    exact (synth_ae hu hv (fun i ↦ ⟨a i, b i⟩)).trans
      (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hab) hη.coeFn_toLp.symm)

/-- Lemma 2.2(3), with any finite family of tangent fields. The test field
may be arbitrary in L². In particular it may itself be tangent. -/
theorem tangent_schur (hm : Measurable m) (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1)
    (hu : ∀ i, MemLp (U i) 2 μ) (ht : ∀ i, ∀ᵐ x ∂μ, ⟪m x, U i x⟫_ℝ = 0)
    (hη : MemLp η 2 μ) :
    let G := tangentGram μ m U
    let w := fun i ↦ pairing μ m (U i) η
    let d := ∫ x, ‖η x‖ ^ 2 ∂μ
    G.PosSemidef ∧ w ∈ LinearMap.range G.mulVecLin ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).im = 0 ∧
      (star w ⬝ᵥ G.pinv *ᵥ w).re ≤ d ∧
      ((star w ⬝ᵥ G.pinv *ᵥ w).re = d ↔
        ∃ a b : ι → ℝ, ∀ᵐ x ∂μ, η x = ∑ i, (a i • U i x + b i • cross (m x) (U i x))) := by
  have hr : ∀ i, MemLp (rotated m U i) 2 μ := fun i ↦ cross_memLp hm hunit (hu i) (ht i)
  have hs := (tangent_turns hunit hu ht hr).schur (hη.toLp η)
  dsimp only at hs
  rw [gram_liftFamily, correlations_liftFamily, norm_sq_toLp, mem_pairedSpan_liftFamily] at hs
  exact hs

end MicromagneticDynamicsLaw.Gram
