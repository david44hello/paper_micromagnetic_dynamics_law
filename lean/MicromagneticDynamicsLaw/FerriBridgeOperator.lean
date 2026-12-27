-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeCore

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- A bounded extension off the unit sphere used only to construct an
everywhere-defined continuous map on pairs of L² representatives. -/
def radial (m : V) := (max 1 ‖m‖)⁻¹ • m

theorem continuous_radial : Continuous radial := by
  unfold radial
  exact (continuous_const.max continuous_norm).inv₀
    (fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) |>.smul continuous_id

theorem radial_bound (m : V) : ‖radial m‖ ≤ 1 := by
  have hp : (0:ℝ) < max 1 ‖m‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [radial, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_le_iff₀ hp,
    mul_one]
  exact le_max_right _ _

theorem radial_unit {m : V} (h : ‖m‖ = 1) : radial m = m := by simp [radial,h]

variable {R : Reference ν} (T : Tails R)

def actionPoint (u w : Space ν) (p : ℝ × S) :=
  J (radial (R.wall u p)) (w p)

theorem action_bound (u w : Space ν) (p : ℝ × S) :
    ‖actionPoint (R := R) u w p‖ ≤ ‖w p‖ :=
  (Canting.cross_bound _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (radial_bound _))

theorem action_mem (T : Tails R) (u w : Space ν) :
    MemLp (actionPoint (R := R) u w) 2 (cyl ν) := by
  have hm : AEStronglyMeasurable (R.wall u) (cyl ν) :=
    T.meas.add (Lp.aestronglyMeasurable u)
  have hr := continuous_radial.comp_aestronglyMeasurable hm
  have hc := continuous_J.comp_aestronglyMeasurable (hr.prodMk (Lp.aestronglyMeasurable w))
  exact (Lp.memLp w).of_le hc (.of_forall (action_bound (R := R) u w))

def act (T : Tails R) (u w : Space ν) := (action_mem T u w).toLp _

theorem act_ae (u w : Space ν) :
    ∀ᵐ p ∂cyl ν, act T u w p = J (radial (R.wall u p)) (w p) :=
  (action_mem T u w).coeFn_toLp

theorem act_unit {u : Space ν} (h : OnSphere R u) (w : Space ν) :
    ∀ᵐ p ∂cyl ν, act T u w p = cross (R.wall u p) (w p) := by
  filter_upwards [act_ae T u w, h] with p hp hm
  rw [hp, radial_unit hm]
  rfl

theorem act_norm (u w : Space ν) : ‖act T u w‖ ≤ ‖w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [act_ae T u w] with p hp
  rw [hp]
  exact action_bound (R := R) u w p

theorem act_sub (u v w : Space ν) : act T u v - act T u w = act T u (v-w) := by
  apply Lp.ext
  filter_upwards [act_ae T u v, act_ae T u w, act_ae T u (v-w), Lp.coeFn_sub v w,
    Lp.coeFn_sub (act T u v) (act T u w)] with p hv hw h hp hq
  simp only [hv, hw, h, hp, hq, Pi.sub_apply, map_sub]

/-- Convergence in the magnetization argument by subsequence extraction
and dominated convergence. Only the second argument has to be square
integrable on the original, noncompact cylinder. -/
theorem continuous_act_left (w : Space ν) : Continuous (fun u => act T u w) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ms,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp hn).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let F (n : ℕ) := act T (ns (ms n)) w - act T u w
  have hi : Integrable (fun p => ‖w p‖^2) (cyl ν) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have hF (n : ℕ) : ∀ᵐ p ∂cyl ν, F n p =
      J (radial (R.wall (ns (ms n)) p)) (w p) - J (radial (R.wall u p)) (w p) := by
    filter_upwards [Lp.coeFn_sub (act T (ns (ms n)) w) (act T u w), act_ae T (ns (ms n)) w,
      act_ae T u w] with p hp hq hr
    simp only [F, hp, Pi.sub_apply, hq, hr]
  have hb (n : ℕ) : ∀ᵐ p ∂cyl ν, ‖‖F n p‖^2‖ ≤ 4 * ‖w p‖^2 := by
    filter_upwards [hF n] with p hp
    rw [hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h₀ := (norm_sub_le _ _).trans
      (add_le_add (action_bound (R := R) (ns (ms n)) w p) (action_bound (R := R) u w p))
    exact (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans_eq (by ring)
  have hl : ∀ᵐ p ∂cyl ν, Tendsto (fun n => ‖F n p‖^2) atTop (𝓝 0) := by
    filter_upwards [he, ae_all_iff.mpr hF] with p hp hq
    have hm := continuous_radial.continuousAt.tendsto.comp (hp.const_add (R.r p))
    have hj := continuous_J.continuousAt.tendsto.comp (hm.prodMk_nhds
      (tendsto_const_nhds (x := w p)))
    have hx := ((hj.sub_const (J (radial (R.wall u p)) (w p))).norm.pow 2)
    simp only [hq]
    simpa [Function.comp_def, Reference.wall] using hx
  have ht := tendsto_integral_of_dominated_convergence _
    (fun n => (Lp.aestronglyMeasurable (F n)).norm.pow 2) (hi.const_mul 4) hb hl
  change Tendsto (fun n => ∫ p, ‖F n p‖^2 ∂cyl ν) atTop
    (𝓝 (∫ _ : ℝ × S, (0:ℝ) ∂cyl ν)) at ht
  simp only [← norm_formula, integral_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

theorem continuous_act : Continuous (fun z : Space ν × Space ν => act T z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h : Tendsto (fun p : Space ν × Space ν => act T p.1 (p.2-z.2)) (𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => ‖p.2-z.2‖) (fun p => act_norm T p.1 (p.2-z.2)) ?_
    have h₀ : Continuous (fun p : Space ν × Space ν => ‖p.2-z.2‖) := by fun_prop
    simpa using (h₀.continuousAt (x := z)).tendsto
  have g := (continuous_act_left T z.2).continuousAt.tendsto.comp
    (continuous_fst.continuousAt (x := z)).tendsto
  simpa only [Function.comp_def, ← act_sub, sub_add_cancel, zero_add] using! h.add g

variable {u v : ℝ → Space ν} {b : ℝ}

theorem ac_mem (hu : AbsolutelyContinuousOnInterval u 0 b) : MemLp u 2 (window b) := by
  obtain ⟨B,hB⟩ := hu.exists_bound
  have sub : Set.Ioc 0 b ⊆ Set.uIcc 0 b := Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc
  have hm := (hu.continuousOn.mono sub).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  apply MemLp.of_bound hm B
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hB t (sub ht)

theorem act_mem {u v : ℝ → Space ν} {b : ℝ}
    (hu : MemLp u 2 (window b)) (hv : MemLp v 2 (window b)) :
    MemLp (fun t => act T (u t) (v t)) 2 (window b) :=
  by
    have hm := (continuous_act T).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
    exact hv.of_le hm (.of_forall fun t => act_norm T (u t) (v t))

end Bridge

end MicromagneticDynamicsLaw.Ferri
