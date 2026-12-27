-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedPosition
public import MicromagneticDynamicsLaw.FerriBridgeGraph

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


open scoped ENNReal

/-! The uniform L¹ bounds in L∞(0,T; A_DW) pass to the continuous
spatial L² representative by Fatou. In particular, the original DMI
density is integrable on every slice, including the two endpoints. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

def massBound (B : ℝ≥0∞) : Set (Space ν) :=
  {v | (∫⁻ y, ‖v y‖ₑ ∂Noether.cyl ν) ≤ B}

theorem closed_massBound (B : ℝ≥0∞) : IsClosed (massBound (ν := ν) B) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  let f (i : ℕ) (y : ℝ × S) := ‖u (n i) y‖ₑ
  have hm (i : ℕ) : Measurable (f i) := (Lp.stronglyMeasurable _).measurable.eNorm
  have he : (fun y => ‖v y‖ₑ) =ᵐ[Noether.cyl ν] fun y => liminf (fun i => f i y) atTop :=
    hn.mono fun _ hy => hy.eNorm.liminf_eq.symm
  change (∫⁻ y, ‖v y‖ₑ ∂Noether.cyl ν) ≤ B
  rw [lintegral_congr_ae he]
  exact (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le
    (Eventually.frequently (Eventually.of_forall fun i => hu (n i))))

def UniformL1 (f : ℝ → Space ν) (T : ℝ) : Prop :=
  ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ᵐ t ∂times T, f t ∈ massBound B

theorem UniformL1.all {u : ℝ → Space ν} {T : ℝ}
    (h : UniformL1 u T) (ht : 0 < T) (hac : AbsolutelyContinuousOnInterval u 0 T) :
    ∀ t ∈ Icc 0 T, Integrable (u t) (Noether.cyl ν) := by
  obtain ⟨B,hB,h⟩ := h
  let C := massBound (ν := ν) B
  have hn : C.Nonempty := by
    refine ⟨0, ?_⟩
    change (∫⁻ y, ‖(0 : Space ν) y‖ₑ ∂Noether.cyl ν) ≤ B
    rw [lintegral_congr_ae (show (fun y => ‖(0 : Space ν) y‖ₑ) =ᵐ[Noether.cyl ν]
        fun _ => (0 : ℝ≥0∞) from ?_), lintegral_zero]
    · exact bot_le
    · filter_upwards [Lp.coeFn_zero (E := Vec) (p := 2) (μ := Noether.cyl ν)] with y hy
      change (0 : Space ν) y = (0 : Vec) at hy
      rw [hy]
      simp
  have hz : (fun t => Metric.infDist (u t) C) =ᵐ[volume.restrict (Icc 0 T)] fun _ => (0:ℝ) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact h.mono fun _ hu => Metric.infDist_zero_of_mem hu
  have hc := hac.continuousOn
  rw [uIcc_of_le ht.le] at hc
  have he := Measure.eqOn_Icc_of_ae_eq volume ht.ne hz
    ((Metric.continuous_infDist_pt C).comp_continuousOn hc) continuousOn_const
  intro t hti
  have hm : u t ∈ C := ((closed_massBound B).mem_iff_infDist_zero hn).mpr (he hti)
  exact ⟨Lp.aestronglyMeasurable _, lt_of_le_of_lt hm hB⟩

end MicromagneticDynamicsLaw.Pinned
