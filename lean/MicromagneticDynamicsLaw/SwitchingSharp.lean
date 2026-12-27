-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingSpiral

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real

namespace Spiral

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {T α γ s a b : ℝ} {q v : ℝ → ℝ}

/-- Coherent axial motion for a prescribed nonpolar angle and its rate. -/
def curve (μ : Measure Vec) [IsFiniteMeasure μ] (q v : ℝ → ℝ) (α γ : ℝ) : Motion μ :=
  coherent μ (fun t => spin (q t) (phase α (q t)))
    (fun t => speed (q t) (phase α (q t)) (v t) α)
    (fun t => amplitude (q t) (v t) α γ • axis)

lemma axial (q v : ℝ → ℝ) (α γ T : ℝ) :
    (curve μ q v α γ).Axial axis (fun t => amplitude (q t) (v t) α γ) T := by
  filter_upwards with t
  rfl

theorem strong (hv : 0 < V μ) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (hn : ∀ t ∈ Icc 0 T, q t ∈ Ioo 0 π) (hd : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t)
    (hc : ContinuousOn v (Icc 0 T)) : Strong (curve μ q v α γ) T α γ s := by
  have hq : ContinuousOn q (Icc 0 T) := fun t h => (hd t h).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => phase α (q t)) (Icc 0 T) :=
    fun t h => ((phase_deriv ha (hn t h)).comp t (hd t h)).continuousAt.continuousWithinAt
  apply coherent_strong hv ht ha hg hs
  · exact fun t h => spin_deriv (hd t h) ha (hn t h)
  · unfold speed polar azim
    apply ContinuousOn.sub
    · apply hc.smul
      apply vec_cont
      · exact (continuous_cos.comp_continuousOn hq).mul (continuous_cos.comp_continuousOn hp)
      · exact (continuous_cos.comp_continuousOn hq).mul (continuous_sin.comp_continuousOn hp)
      · exact (continuous_sin.comp_continuousOn hq).neg
    · exact (hc.div_const α).smul (vec_cont (continuous_sin.comp_continuousOn hp).neg
        (continuous_cos.comp_continuousOn hp) continuousOn_const)
  · exact (((continuousOn_const.mul hc).div (continuous_sin.comp_continuousOn hq)
      (fun t h => (sin_pos_of_mem_Ioo (hn t h)).ne')).smul continuousOn_const)
  · exact fun _ _ => unit _ _
  · exact fun _ _ => tangent _ _ _ _
  · exact fun t h => force ha hg (hn t h) _ _

lemma mean_curve (hv : 0 < V μ) (q v : ℝ → ℝ) (α γ t : ℝ) :
    (curve μ q v α γ).M axis t = cos (q t) := by
  simp [curve, Motion.M, coherent, mean_uniform hv, axis, spin, vec_inner]

lemma rate_curve (hv : 0 < V μ) (q v : ℝ → ℝ) (α γ t : ℝ) :
    (curve μ q v α γ).D axis t = -v t * sin (q t) := by
  simp [curve, Motion.D, coherent, mean_uniform hv, speed, inner_sub_right,
    real_inner_smul_right, axis, polar, azim, vec_inner]

lemma delta_curve (hv : 0 < V μ) (h0 : q 0 ∈ Ioo 0 π) (hT : q T ∈ Ioo 0 π)
    (v : ℝ → ℝ) (α γ : ℝ) :
    (curve μ q v α γ).delta axis T = |q T - q 0| := by
  rw [Motion.delta, mean_curve hv, mean_curve hv,
    arccos_cos h0.1.le h0.2.le, arccos_cos hT.1.le hT.2.le]

/-- Constant-speed interpolation from polar angle a to b. -/
def angle (a b T t : ℝ) := a + (b-a)/T * t

lemma interior (ht : 0 < T) (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    ∀ t ∈ Icc 0 T, angle a b T t ∈ Ioo 0 π := by
  intro t h
  have hi := convex_Ioo (𝕜 := ℝ) (0 : ℝ) π ha hb
    (sub_nonneg.mpr (div_le_one_of_le₀ h.2 ht.le)) (div_nonneg h.1 ht.le)
    (sub_add_cancel 1 (t/T))
  convert hi using 1
  simp only [angle, smul_eq_mul]
  ring

lemma angle_deriv (a b T t : ℝ) : HasDerivAt (angle a b T) ((b-a)/T) t := by
  unfold angle
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul ((b-a)/T)).const_add a)

def path (μ : Measure Vec) [IsFiniteMeasure μ] (a b T α γ : ℝ) :=
  curve μ (angle a b T) (fun _ => (b-a)/T) α γ

def field (a b T α γ t : ℝ) := amplitude (angle a b T t) ((b-a)/T) α γ

theorem delta_path (hv : 0 < V μ) (ht : 0 < T) (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (α γ : ℝ) : (path μ a b T α γ).delta axis T = |b - a| := by
  have hi := interior ht ha hb
  rw [path, delta_curve hv (hi 0 (left_mem_Icc.mpr ht.le)) (hi T (right_mem_Icc.mpr ht.le))]
  simp [angle, div_mul_cancel₀ _ ht.ne']

theorem angular (hv : 0 < V μ) (ht : 0 < T) (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (α γ : ℝ) : (path μ a b T α γ).Angular axis T := by
  let u := path μ a b T α γ
  have he : (fun t => u.D axis t ^ 2 / (1 - u.M axis t ^ 2)) =ᵐ[window T]
      fun _ => ((b-a)/T) ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t h
    have hs := sin_pos_of_mem_Ioo (interior ht ha hb t (Ioc_subset_Icc_self h))
    simp only [u, path, rate_curve hv, mean_curve hv, mul_pow, neg_sq]
    rw [show 1 - cos (angle a b T t) ^ 2 = sin (angle a b T t) ^ 2 by
      linarith [sin_sq_add_cos_sq (angle a b T t)]]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hs.ne')
  unfold Motion.Angular
  rw [integral_congr_ae he, integral_constant ht, ← sq_abs, ← Motion.delta,
    delta_path hv ht ha hb, sq_abs]
  field_simp
  exact le_rfl

/-- Exact equality for the weighted pulse at constant polar speed. -/
theorem equality (hv : 0 < V μ) (ht : 0 < T) (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (α γ : ℝ) :
    weighted (path μ a b T α γ) axis (field a b T α γ) T =
      ((1 + α ^ 2) / (α * γ)) ^ 2 * ((path μ a b T α γ).delta axis T ^ 2 / T) := by
  have he : (fun t => field a b T α γ t ^ 2 * (path μ a b T α γ).weight axis t) =ᵐ[window T]
      fun _ => ((1 + α ^ 2) / (α * γ)) ^ 2 * ((b-a)/T) ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t h
    have hs := sin_pos_of_mem_Ioo (interior ht ha hb t (Ioc_subset_Icc_self h))
    simp only [Motion.weight, path, mean_curve hv, field, amplitude, div_pow, mul_pow, neg_sq]
    rw [show 1 - cos (angle a b T t) ^ 2 = sin (angle a b T t) ^ 2 by
      linarith [sin_sq_add_cos_sq (angle a b T t)], div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
  rw [weighted, integral_congr_ae he, integral_constant ht, delta_path hv ht ha hb, sq_abs]
  field_simp

/-- Theorem 1.4(b) sharpness for arbitrary interior endpoints in either order,
in particular θ₀ and π - θ₀. -/
theorem attainment (hv : 0 < V μ) (ht : 0 < T) (hal : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    let u := path μ a b T α γ
    let A := field a b T α γ
    Strong u T α γ s ∧ u.Symmetric axis_unit T ∧ u.E 0 = u.E T ∧
      u.Axial axis A T ∧ u.Angular axis T ∧ u.delta axis T = |b-a| ∧
      weighted u axis A T = ((1 + α ^ 2) / (α * γ)) ^ 2 * (u.delta axis T ^ 2 / T) := by
  exact ⟨strong hv ht hal hg hs (interior ht ha hb) (fun t _ => angle_deriv _ _ _ t)
      continuousOn_const, coherent_symmetric _ _ _ axis_unit T, rfl, axial _ _ _ _ _,
      angular hv ht ha hb _ _, delta_path hv ht ha hb _ _, equality hv ht ha hb _ _⟩

end Spiral

end MicromagneticDynamicsLaw.Switching
