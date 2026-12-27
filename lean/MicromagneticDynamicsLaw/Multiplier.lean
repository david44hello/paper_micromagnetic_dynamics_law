-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Multiplier

def demag (k h : ℝ) := 1 - (1 - Real.exp (-(|k| * h))) / (|k| * h)

private lemma demag_nonneg (k h : ℝ) (hh : 0 ≤ h) : 0 ≤ demag k h := by
  unfold demag
  set x := |k| * h
  have hx : 0 ≤ x := mul_nonneg (abs_nonneg k) hh
  rcases hx.eq_or_lt with hx0 | hxpos
  · rw [← hx0]
    simp
  · have h1 : 1 - Real.exp (-x) ≤ x := by
      have := Real.add_one_le_exp (-x)
      linarith
    have h2 : (1 - Real.exp (-x)) / x ≤ 1 := by
      calc
        (1 - Real.exp (-x)) / x ≤ x / x := div_le_div_of_nonneg_right h1 hxpos.le
        _ = 1 := div_self hxpos.ne'
    linarith

private lemma demag_le_one (k h : ℝ) (hh : 0 ≤ h) : demag k h ≤ 1 := by
  unfold demag
  set x := |k| * h
  have hx : 0 ≤ x := mul_nonneg (abs_nonneg k) hh
  have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hdiv : 0 ≤ (1 - Real.exp (-x)) / x := div_nonneg (sub_nonneg.mpr hexp) hx
  linarith

private lemma norm_demag_mul_le (w : ℝ → ℝ) (k h : ℝ) (hh : 0 ≤ h) :
    ‖demag k h * w k‖ ≤ ‖w k‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (demag_nonneg k h hh)]
  calc
    demag k h * |w k| ≤ 1 * |w k| :=
      mul_le_mul_of_nonneg_right (demag_le_one k h hh) (abs_nonneg (w k))
    _ = |w k| := one_mul _

private lemma demag_le_mul (k h : ℝ) (hk : k ≠ 0) (hh : 0 < h) :
    demag k h ≤ |k| * h := by
  unfold demag
  set x := |k| * h
  have hx : 0 < x := mul_pos (abs_pos.mpr hk) hh
  have h1 : (x + 1) * Real.exp (-x) ≤ 1 := by
    have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    calc
      (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) hpos.le
      _ = Real.exp (x + -x) := (Real.exp_add x (-x)).symm
      _ = 1 := by simp
  have h1' : Real.exp (-x) * x ≤ 1 - Real.exp (-x) := by
    have : (x + 1) * Real.exp (-x) = Real.exp (-x) * x + Real.exp (-x) := by ring
    linarith
  have h2 : Real.exp (-x) ≤ (1 - Real.exp (-x)) / x := by
    calc
      Real.exp (-x) = (Real.exp (-x) * x) / x := by
        rw [mul_div_assoc, div_self hx.ne', mul_one]
      _ ≤ (1 - Real.exp (-x)) / x := div_le_div_of_nonneg_right h1' hx.le
  have h3 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  linarith

private lemma one_sub_one_div_le_demag (k h : ℝ) (hk : k ≠ 0) (hh : 0 < h) :
    1 - 1 / (|k| * h) ≤ demag k h := by
  unfold demag
  set x := |k| * h
  have hx : 0 < x := mul_pos (abs_pos.mpr hk) hh
  have h1 : 1 - Real.exp (-x) ≤ 1 := by
    have := Real.exp_pos (-x)
    linarith
  have h2 : (1 - Real.exp (-x)) / x ≤ 1 / x :=
    div_le_div_of_nonneg_right h1 hx.le
  linarith

private lemma measurable_demag (h : ℝ) : Measurable (fun k => demag k h) := by
  unfold demag
  have hkh : Measurable (fun k : ℝ => |k| * h) :=
    (continuous_abs : Continuous fun k : ℝ => |k|).measurable.mul_const h
  exact measurable_const.sub
    ((measurable_const.sub (Real.continuous_exp.measurable.comp hkh.neg)).div hkh)

private lemma tendsto_demag_zero {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun h => demag k h) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun h : ℝ => |k| * h) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => |k| * h) (𝓝 0) (𝓝 (|k| * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hge : ∀ᶠ h in 𝓝[>] 0, (0 : ℝ) ≤ demag k h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact demag_nonneg k h (le_of_lt hh)
  have hle : ∀ᶠ h in 𝓝[>] 0, demag k h ≤ |k| * h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact demag_le_mul k h hk hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul hge hle

private lemma tendsto_one_div_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : ℝ => 1 / (c * h)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hce : 0 < c * ε := mul_pos hc hε
  refine ⟨1 / (c * ε) + 1, fun h hh => ?_⟩
  have hlt : 1 / (c * ε) < h := by linarith
  have hhpos : 0 < h := lt_trans (div_pos one_pos hce) hlt
  have hch : 0 < c * h := mul_pos hc hhpos
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hch)]
  have h1 : 1 < (c * ε) * h := by
    calc
      1 = (c * ε) * (1 / (c * ε)) := by
        rw [← mul_div_assoc, mul_one, div_self hce.ne']
      _ < (c * ε) * h := mul_lt_mul_of_pos_left hlt hce
  have h2 : 1 < (c * h) * ε := by
    have : (c * ε) * h = (c * h) * ε := by ring
    linarith
  calc
    1 / (c * h) < ((c * h) * ε) / (c * h) :=
      div_lt_div_of_pos_right h2 hch
    _ = ε := by
      rw [mul_comm (c * h) ε, mul_div_assoc, div_self hch.ne', mul_one]

private lemma tendsto_demag_atTop {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun h => demag k h) atTop (𝓝 1) := by
  have hlow : Tendsto (fun h : ℝ => 1 - 1 / (|k| * h)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun h : ℝ => 1 - 1 / (|k| * h)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_mul_atTop (abs_pos.mpr hk))
    rwa [sub_zero] at h0
  have hge : ∀ᶠ h in atTop, 1 - 1 / (|k| * h) ≤ demag k h := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    exact one_sub_one_div_le_demag k h hk hh
  have hle : ∀ᶠ h in atTop, demag k h ≤ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
    exact demag_le_one k h hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hge hle

private lemma ae_ne_zero : ∀ᵐ k : ℝ, k ≠ 0 := by
  rw [ae_iff]
  have : {k : ℝ | ¬ k ≠ 0} = {0} := by
    ext k
    simp
  rw [this, measure_singleton]

theorem film_limits (w : ℝ → ℝ) (hi : Integrable w) :
    Tendsto (fun h => ∫ k, demag k h * w k) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ k, demag k h * w k) atTop (𝓝 (∫ k, w k)) := by
  constructor
  · have hlim0 :
        Tendsto (fun h => ∫ k, demag k h * w k) (𝓝[>] 0) (𝓝 (∫ _k : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun k => ‖w k‖) ?_ ?_ hi.norm ?_
      · exact Eventually.of_forall fun h =>
          (measurable_demag h).aestronglyMeasurable.mul hi.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact Eventually.of_forall fun k => norm_demag_mul_le w k h (le_of_lt hh)
      · filter_upwards [ae_ne_zero] with k hk
        have h0 : Tendsto (fun h => demag k h * w k) (𝓝[>] 0) (𝓝 (0 * w k)) :=
          (tendsto_demag_zero hk).mul tendsto_const_nhds
        rwa [zero_mul] at h0
    rwa [integral_zero] at hlim0
  · refine tendsto_integral_filter_of_dominated_convergence (fun k => ‖w k‖) ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall fun h =>
        (measurable_demag h).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
      exact Eventually.of_forall fun k => norm_demag_mul_le w k h hh
    · filter_upwards [ae_ne_zero] with k hk
      have h1 : Tendsto (fun h => demag k h * w k) atTop (𝓝 (1 * w k)) :=
        (tendsto_demag_atTop hk).mul tendsto_const_nhds
      rwa [one_mul] at h1

end MicromagneticDynamicsLaw.Multiplier
