-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingBounds

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real Filter Topology

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {u : Motion μ} {T α γ s : ℝ} {z : Vec}

lemma time_CS {T : ℝ} (ht : 0 < T) {f : ℝ → ℝ} (hf : MemLp f 2 (window T)) :
    (∫ t in Ioc 0 T, f t) ^ 2 ≤ T * ∫ t in Ioc 0 T, f t ^ 2 := by
  have h := integral_CS (memLp_const (1 : ℝ)) hf
  have hc : (∫ _ in Ioc 0 T, (1 : ℝ)) = T := by simp [Real.volume_real_Ioc_of_le ht.le]
  simp only [one_mul, one_pow] at h
  rwa [hc] at h

lemma scaled_interior {r x : ℝ} (hr : r ∈ Ioo 0 1) (hx : x ∈ Icc (-1) 1) :
    r*x ∈ Ioo (-1) 1 := by
  constructor <;> nlinarith [hr.1, hr.2, hx.1, hx.2]

namespace Strong
variable (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
include sol hz

/-- Continuity upgrades the a.e. spatial bound to all times, including the endpoints. -/
theorem mean_range : MapsTo (u.M z) (Icc 0 T) (Icc (-1) 1) := by
  have hc := (sol.mean_ac z).continuousOn
  rw [uIcc_of_le sol.time_pos.le] at hc
  have he : (fun t => max (u.M z t ^ 2) 1) =ᵐ[volume.restrict (Icc 0 T)] fun _ => (1 : ℝ) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [sol.weight_pos_ae hz] with t h
    exact max_eq_right (sub_nonneg.mp h)
  have he' := Measure.eqOn_Icc_of_ae_eq volume sol.time_pos.ne he
    ((hc.pow 2).sup continuousOn_const) continuousOn_const
  intro t ht
  have h := le_max_left (u.M z t ^ 2) (1 : ℝ)
  have h' : max (u.M z t ^ 2) 1 = 1 := he' ht
  rw [h'] at h
  constructor <;> nlinarith

/-- Apply the scalar fundamental theorem and Cauchy-Schwarz to a smooth
observable of the mean. Only an integrable majorant of its squared rate is needed. -/
theorem observable {g U : ℝ → ℝ} (hc : ContDiffOn ℝ 1 g (Icc (-1) 1))
    (hu : Integrable U (window T))
    (hb : ∀ᵐ t ∂window T, (deriv g (u.M z t) * u.D z t) ^ 2 ≤ U t)
    (hd : ∀ x ∈ Icc (-1) 1, DifferentiableAt ℝ g x) :
    (g (u.M z T) - g (u.M z 0)) ^ 2 ≤ T * ∫ t in Ioc 0 T, U t := by
  obtain ⟨K, hl⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hr := sol.mean_range hz
  have hf : AbsolutelyContinuousOnInterval (g ∘ u.M z) 0 T :=
    hl.comp_absolutelyContinuousOnInterval (by rwa [uIcc_of_le sol.time_pos.le]) (sol.mean_ac z)
  have hf' : Integrable (deriv (g ∘ u.M z)) (window T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le sol.time_pos.le).mp hf.intervalIntegrable_deriv
  have ha : (fun t => deriv (g ∘ u.M z) t ^ 2) ≤ᵐ[window T] U := by
    filter_upwards [hb, sol.mean_velocity z, ae_restrict_mem (μ := volume) measurableSet_Ioc]
      with t ht hv hm
    rw [((hd _ (hr (Ioc_subset_Icc_self hm))).hasDerivAt.comp t hv).deriv]
    exact ht
  have hi := hu.mono_nonneg (hf'.aemeasurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun t => sq_nonneg _)) ha
  have hs := time_CS sol.time_pos ((memLp_two_iff_integrable_sq hf'.aestronglyMeasurable).2 hi)
  rw [← intervalIntegral.integral_of_le sol.time_pos.le, hf.integral_deriv_eq_sub] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (integral_mono_ae hi hu ha) sol.time_pos.le)

/-- Scaled arccos avoids singular endpoint derivatives. The bound is uniform in r. -/
theorem scaled_angle {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (arccos (r * u.M z T) - arccos (r * u.M z 0)) ^ 2 ≤ T * u.polarAction z T := by
  let g (x : ℝ) := arccos (r * x)
  have hc : ∀ x ∈ Icc (-1) 1, ContDiffAt ℝ 1 g x := by
    intro x hx
    have hi := scaled_interior hr hx
    exact (contDiffAt_arccos hi.1.ne' hi.2.ne).comp x (contDiffAt_const.mul contDiffAt_id)
  refine sol.observable hz (g := g) (fun x hx => (hc x hx).contDiffWithinAt)
    (sol.rate_integrable hz) ?_ (fun x hx => (hc x hx).differentiableAt one_ne_zero)
  filter_upwards [sol.equation, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hf ht
  have hi := scaled_interior hr (sol.mean_range hz (Ioc_subset_Icc_self ht))
  have hpos : 0 < 1 - (r * u.M z t) ^ 2 := by nlinarith [hi.1, hi.2]
  have hd : HasDerivAt g (-(1 / √(1 - (r * u.M z t) ^ 2)) * r) (u.M z t) := by
    simpa only [mul_one] using! ((hasDerivAt_arccos hi.1.ne' hi.2.ne).comp (u.M z t)
      ((hasDerivAt_id' _).const_mul r))
  change (deriv g (u.M z t) * u.D z t) ^ 2 ≤ u.D z t ^ 2 / (1 - u.M z t ^ 2)
  rw [hd.deriv, mul_pow, mul_pow, neg_sq, div_pow, one_pow, sq_sqrt hpos.le]
  have hw : 0 ≤ 1 - u.M z t ^ 2 := weight_nonneg sol.volume_pos hf.unit hz
  rcases hw.eq_or_lt with hw' | hw'
  · have hzero : u.D z t = 0 := velocity_at_pole hz sol.volume_pos hf.unit hf.tangent hw'.symm
    simp [hzero]
  · have hle : r ^ 2 * (1 - u.M z t ^ 2) ≤ 1 - (r * u.M z t) ^ 2 := by
      nlinarith [hr.1, hr.2]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hpos hw']
    linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (u.D z t))]

/-- The angular inequality for the actual spatial mean, including polar endpoints. -/
theorem angular : u.Angular z T := by
  let F (r : ℝ) := (arccos (r * u.M z T) - arccos (r * u.M z 0)) ^ 2
  have hc : Continuous F := by unfold F; fun_prop
  have h : F 1 ≤ T * u.polarAction z T := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio 1) (x := 1))
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact sol.scaled_angle hz hr
  simpa only [F, one_mul] using! h

end Strong

end MicromagneticDynamicsLaw.Switching
