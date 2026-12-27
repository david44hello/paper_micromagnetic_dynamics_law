-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Coarea

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ChiralChain

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace

/-- The cut-open fundamental cell. The longitudinal coordinate is unrestricted. -/
def cell (L h : ℝ) : Set Vec :=
  {x | x 1 ∈ Ioo 0 L ∧ x 2 ∈ Ioo (-(h/2)) (h/2)}

theorem cell_open (L h : ℝ) : IsOpen (cell L h) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous)

theorem cell_nonempty {L h : ℝ} (hL : 0 < L) (hh : 0 < h) : (cell L h).Nonempty := by
  refine ⟨!₂[0, L / 2, 0], ?_⟩
  simp only [cell, mem_ofPred_eq, mem_Ioo]
  change (0 < L/2 ∧ L/2 < L) ∧ -(h/2) < 0 ∧ 0 < h/2
  constructor <;> constructor <;> linarith

/-- The scalar transform is globally 1-Lipschitz, including at the poles. -/
theorem transform_lipschitz : LipschitzWith 1 Chiral.transform := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun x => (Chiral.transform_derivative x).differentiableAt)
  intro x
  rw [(Chiral.transform_derivative x).deriv, nnNorm_neg]
  have h : ‖Real.sqrt (1 - x ^ 2)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (show 1 - x ^ 2 ≤ 1 by nlinarith)
  exact_mod_cast h

/-- Coordinate lines are indexed by their base point in the ambient space. -/
def line (i : Fin 3) (x : Vec) (t : ℝ) : Vec := x + t • EuclideanSpace.single i 1

/-- Local absolute continuity and almost everywhere partial derivatives.
Using all translates as base points counts the same line multiple times. -/
def ACL (Ω : Set Vec) (u : Vec → ℝ) (G : Vec → Vec) : Prop :=
  ∀ i : Fin 3, ∀ᵐ x ∂(volume : Measure Vec), ∀ a b : ℝ, a ≤ b →
    MapsTo (line i x) (Icc a b) Ω →
      AbsolutelyContinuousOnInterval (u ∘ line i x) a b ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt (u ∘ line i x) (G (line i x t) i) t

/-- The signed gradient, with no division by the sine of the polar angle. -/
def transformedGrad (u : Vec → ℝ) (G : Vec → Vec) (x : Vec) : Vec :=
  (-Real.sqrt (1 - (u x)^2)) • G x

theorem norm_transformedGrad (u : Vec → ℝ) (G : Vec → Vec) (x : Vec) :
    ‖transformedGrad u G x‖ = Real.sqrt (1 - (u x)^2) * ‖G x‖ := by
  rw [transformedGrad, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

variable {Ω : Set Vec} {u : Vec → ℝ} {G : Vec → Vec}

theorem ACL.transform (h : ACL Ω u G) :
    ACL Ω (Chiral.transform ∘ u) (transformedGrad u G) := by
  intro i
  filter_upwards [h i] with x hx
  intro a b hab hs
  obtain ⟨hac, hd⟩ := hx a b hab hs
  refine ⟨transform_lipschitz.comp_absolutelyContinuousOnInterval hac, ?_⟩
  filter_upwards [hd] with t ht
  exact (Chiral.transform_derivative _).comp t ht

/-- The integral transform is constant beyond the poles. This also controls
its levels when the chosen representative is exceptional at some points. -/
theorem transform_range (r : ℝ) : Chiral.transform r ∈ Icc 0 (π / 2) := by
  have hm : Antitone Chiral.transform :=
    antitone_of_hasDerivAt_nonpos Chiral.transform_derivative
      (fun _ => neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hlo : Chiral.transform 1 = 0 := by simp [Chiral.transform]
  have hhi : Chiral.transform (-1) = π / 2 := by
    simpa using Chiral.transform_eq π ⟨pi_pos.le, le_rfl⟩
  constructor
  · rcases le_total r 1 with hr | hr
    · exact hlo ▸ hm hr
    rw [Chiral.transform, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hr]
    have he : (∫ x in Ioc 1 r, Real.sqrt (1 - x ^ 2)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [hx.1])
    rw [he, neg_zero]
  · rcases le_total (-1) r with hr | hr
    · exact (hm hr).trans hhi.le
    have he : (∫ x in r..(-1 : ℝ), Real.sqrt (1 - x ^ 2)) = 0 := by
      rw [intervalIntegral.integral_of_le hr]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [hx.2])
    have hc : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by fun_prop
    rw [← hhi, Chiral.transform, Chiral.transform,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable r (-1)) (hc.intervalIntegrable (-1) 1), he, zero_add]

/-- At almost every point for normalized Hausdorff area, the mean deviation
from the chosen value tends to zero. Balls are measured inside the cell. -/
def Precise {E : Type*} [NormedAddCommGroup E] (Ω : Set Vec) (f : Vec → E) : Prop :=
  ∀ᵐ x ∂Published.area.restrict Ω, Tendsto
    (fun r : ℝ => ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂volume.restrict Ω)
    (𝓝[>] 0) (𝓝 0)

/-- Nonexpansive maps preserve the precise value, with the same exceptional set. -/
theorem Precise.comp {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Vec → E} {φ : E → F} (h : Precise Ω f)
    (hi : LocallyIntegrable f (volume.restrict Ω)) (hφ : LipschitzWith 1 φ) :
    Precise Ω (φ ∘ f) := by
  filter_upwards [h] with x hx
  refine squeeze_zero (fun _ => average_nonneg (fun _ => norm_nonneg _)) (fun r => ?_) hx
  have hf : IntegrableOn f (Metric.ball x r) (volume.restrict Ω) :=
    (hi.integrableOn_isCompact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall
  have hc : IntegrableOn (fun _ => f x) (Metric.ball x r) (volume.restrict Ω) :=
    integrableOn_const ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall x r).measure_lt_top).ne
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_of_nonneg
    (Eventually.of_forall (fun _ => norm_nonneg _)) (hf.sub hc).norm
  exact Eventually.of_forall (fun y => by
    simpa only [Function.comp_apply, Pi.sub_apply, NNReal.coe_one, one_mul, dist_eq_norm] using
      hφ.dist_le_mul (f y) (f x))

theorem transform_bounded (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    MemLp (Chiral.transform ∘ u) ⊤ (volume.restrict Ω) := by
  refine memLp_top_of_bound (transform_lipschitz.continuous.comp_aestronglyMeasurable hu)
    (π/2) (Eventually.of_forall (fun x => ?_))
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (transform_range _).1]
  exact (transform_range _).2

theorem transformedGrad_memLp (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) :
    MemLp (transformedGrad u G) 2 (volume.restrict Ω) := by
  have hc : Continuous (fun r : ℝ => -Real.sqrt (1 - r ^ 2)) := by fun_prop
  refine hG.of_le ((hc.comp_aestronglyMeasurable hu).smul hG.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_transformedGrad]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using Real.sqrt_le_sqrt (show 1 - (u x)^2 ≤ 1 by nlinarith))

end MicromagneticDynamicsLaw.ChiralChain
