-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingSlices

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real Filter Topology

variable {T : ℝ}

/-- Scalar energy estimate for an absolutely continuous observable whose
squared derivative is controlled by an integrable function. -/
theorem scalar_action {g U : ℝ → ℝ} (ht : 0 < T)
    (hg : AbsolutelyContinuousOnInterval g 0 T) (hu : Integrable U (window T))
    (hb : ∀ᵐ t ∂window T, deriv g t ^ 2 ≤ U t) :
    (g T - g 0) ^ 2 ≤ T * ∫ t in Ioc 0 T, U t := by
  have hf : Integrable (deriv g) (window T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hg.intervalIntegrable_deriv
  have hi := hu.mono_nonneg (hf.aemeasurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun _ => sq_nonneg _)) hb
  have he := time_CS ht ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi)
  rw [← intervalIntegral.integral_of_le ht.le, hg.integral_deriv_eq_sub] at he
  exact he.trans (mul_le_mul_of_nonneg_left (integral_mono_ae hi hu hb) ht.le)

/-- Pointwise projection of the scaled axis onto a tangent plane. -/
lemma tangent_estimate {m p z : Vec} (hm : ‖m‖ = 1) (hz : ‖z‖ = 1)
    (hp : ⟪p, m⟫ = 0) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (r * ⟪z, p⟫) ^ 2 ≤ (1 - (r * ⟪z, m⟫) ^ 2) * ‖p‖ ^ 2 := by
  have he : ⟪perp m (r • z), p⟫ = r * ⟪z, p⟫ := by
    rw [perp, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm p m,
      hp, mul_zero, sub_zero]
  rw [← he]
  refine (inner_sq_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [perp_sq hm, real_inner_smul_left, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [hr.1, hr.2]

namespace SpinCurve
variable {m p : ℝ → Vec}

/-- Differentiating the unit constraint along almost every point of the curve. -/
theorem tangent (h : SpinCurve m p T) : ∀ᵐ t ∂window T, ⟪p t, m t⟫ = 0 := by
  filter_upwards [h.velocity, ae_restrict_mem (μ := volume) measurableSet_Ioc,
    (countable_singleton T).ae_notMem (window T)] with t ht hm hne
  have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 t] fun r => ⟪m r, m r⟫ := by
    filter_upwards [Icc_mem_nhds hm.1 (lt_of_le_of_ne hm.2 hne)] with r hr
    simp [h.unit r hr]
  have hd := ((ht.inner ℝ ht).congr_of_eventuallyEq he).unique (hasDerivAt_const t 1)
  rw [real_inner_comm (p t) (m t)] at hd
  linarith

theorem scaled {z : Vec} (h : SpinCurve m p T) (hz : ‖z‖ = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (arccos (r * ⟪z, m T⟫) - arccos (r * ⟪z, m 0⟫)) ^ 2 ≤
      T * ∫ t in Ioc 0 T, ‖p t‖ ^ 2 := by
  let g (x : ℝ) := arccos (r*x)
  have hc : ContDiffOn ℝ 1 g (Icc (-1) 1) := by
    intro x hx
    have hi := scaled_interior hr hx
    exact ((contDiffAt_arccos hi.1.ne' hi.2.ne).comp x
      (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  obtain ⟨K, hl⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hm : MapsTo (fun t => ⟪z, m t⟫) (Icc 0 T) (Icc (-1) 1) :=
    fun t ht => real_inner_mem_Icc_of_norm_eq_one hz (h.unit t ht)
  have ha : AbsolutelyContinuousOnInterval (fun t => g ⟪z, m t⟫) 0 T :=
    hl.comp_absolutelyContinuousOnInterval (g := fun t => ⟪z, m t⟫)
      (by rwa [uIcc_of_le h.time_pos.le])
      ((innerSL ℝ z).lipschitzWith.comp_absolutelyContinuousOnInterval h.ac)
  refine scalar_action h.time_pos ha h.action ?_
  filter_upwards [h.velocity, h.tangent, ae_restrict_mem (μ := volume) measurableSet_Ioc]
    with t ht hp hs
  have hx := Ioc_subset_Icc_self hs
  have hi := scaled_interior hr (hm hx)
  have hd : HasDerivAt (fun s => ⟪z, m s⟫) ⟪z, p t⟫ t :=
    (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t ht
  have hd' : HasDerivAt (fun s => g ⟪z, m s⟫)
      (-(1 / √(1 - (r * ⟪z, m t⟫) ^ 2)) * (r * ⟪z, p t⟫)) t := by
    have e := (hasDerivAt_arccos hi.1.ne' hi.2.ne).comp t (hd.const_mul r)
    exact e
  have hw : 0 < 1 - (r * ⟪z, m t⟫) ^ 2 := by nlinarith [hi.1, hi.2]
  rw [hd'.deriv, mul_pow, neg_sq, div_pow, sq_sqrt hw.le, one_pow, div_mul_eq_mul_div,
    one_mul, div_le_iff₀' hw]
  exact tangent_estimate (h.unit t hx) hz hp hr

/-- Endpoint angle bound with an arbitrary unit reference spin. -/
theorem angle {z : Vec} (h : SpinCurve m p T) (hz : ‖z‖ = 1) :
    (arccos ⟪z, m T⟫ - arccos ⟪z, m 0⟫) ^ 2 ≤ T * ∫ t in Ioc 0 T, ‖p t‖ ^ 2 := by
  let G (r : ℝ) := (arccos (r * ⟪z, m T⟫) - arccos (r * ⟪z, m 0⟫)) ^ 2
  have hc : Continuous G := by unfold G; fun_prop
  have he : G 1 ≤ T * ∫ t in Ioc 0 T, ‖p t‖ ^ 2 := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio 1) (x := 1))
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact h.scaled hz hr
  simpa only [G, one_mul] using he

/-- Geodesic action bound, valid also for antipodal and coincident endpoints. -/
theorem geodesic (h : SpinCurve m p T) :
    arccos ⟪m 0, m T⟫ ^ 2 ≤ T * ∫ t in Ioc 0 T, ‖p t‖ ^ 2 := by
  have h0 := h.unit 0 (left_mem_Icc.mpr h.time_pos.le)
  simpa [real_inner_self_eq_norm_sq, h0] using h.angle h0

end SpinCurve

end MicromagneticDynamicsLaw.Switching
