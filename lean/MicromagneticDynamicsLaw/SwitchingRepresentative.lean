-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingSpace

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Filter Topology TopologicalSpace

variable {μ : Measure Vec}

/-- Every strongly measurable curve in the spatial Hilbert space has a
jointly measurable representative. The exceptional spatial set may depend on
the fixed time. A summably close approximation permits a single limit formula. -/
theorem joint_representative {p : ℝ → Field μ} (hp : StronglyMeasurable p) :
    ∃ P : ℝ × Vec → Vec, StronglyMeasurable P ∧ ∀ t, (fun x => P (t,x)) =ᵐ[μ] p t := by
  classical
  let _ : SeparableSpace (range p) := hp.isSeparable_range.separableSpace
  let _ : Nonempty (range p) := ⟨⟨p 0, mem_range_self 0⟩⟩
  let D (j : ℕ) := (denseSeq (range p) j).val
  let ε (n : ℕ) : ℝ := (1/2 : ℝ)^n
  have hex (n : ℕ) (t : ℝ) : ∃ j, dist (p t) (D j) < ε n :=
    (denseRange_denseSeq (range p)).exists_dist_lt ⟨p t, mem_range_self t⟩
      (show 0 < ε n by unfold ε; positivity)
  let idx (n : ℕ) (t : ℝ) := Nat.find (hex n t)
  let Q (n : ℕ) (w : ℝ × Vec) := D (idx n w.1) w.2
  have hQ (n : ℕ) : StronglyMeasurable (Q n) := by
    have hi : Measurable (idx n) := by
      apply measurable_find (hex n)
      intro j
      exact measurableSet_lt (hp.dist stronglyMeasurable_const).measurable measurable_const
    have hD : Measurable (fun w : ℕ × Vec => D w.1 w.2) :=
      measurable_from_prod_countable_right (fun j => (Lp.stronglyMeasurable (D j)).measurable)
    exact (hD.comp ((hi.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨fun w => limUnder atTop (fun n => Q n w), StronglyMeasurable.limUnder hQ, ?_⟩
  intro t
  let f (n : ℕ) := D (idx n t) - p t
  have hs : Summable (fun n => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num))
    intro n
    change ‖D (idx n t) - p t‖ ≤ ε n
    rw [← dist_eq_norm, dist_comm]
    exact (Nat.find_spec (hex n t)).le
  have ha := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)
  have hc : ∀ᵐ x ∂μ, ∀ n, f n x = Q n (t,x) - p t x :=
    ae_all_iff.mpr (fun n => Lp.coeFn_sub (D (idx n t)) (p t))
  filter_upwards [ha, hc] with x hx hx'
  apply Tendsto.limUnder_eq
  have ht := hx.summable.tendsto_atTop_zero.add_const (p t x)
  simpa only [hx', sub_add_cancel, zero_add] using ht

/-- Application to an a.e. strongly measurable field-valued time curve. -/
theorem joint_representative_ae {p : ℝ → Field μ} {ν : Measure ℝ}
    (hp : AEStronglyMeasurable p ν) :
    ∃ P : ℝ × Vec → Vec, StronglyMeasurable P ∧
      ∀ᵐ t ∂ν, (fun x => P (t,x)) =ᵐ[μ] p t := by
  obtain ⟨P, hP, he⟩ := joint_representative hp.stronglyMeasurable_mk
  refine ⟨P, hP, ?_⟩
  filter_upwards [hp.ae_eq_mk] with t ht
  rw [ht]
  exact he t

end MicromagneticDynamicsLaw.Switching
