-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingFubini

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Filter Topology TopologicalSpace

variable {μ : Measure Vec} {u : Motion μ} {T : ℝ}

/-- Vector-valued primitives are absolutely continuous by comparison with
the scalar primitive of the norm. -/
theorem ac_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} (hv : IntervalIntegrable v volume 0 T) (c : E) :
    AbsolutelyContinuousOnInterval (fun t => c + ∫ r in (0 : ℝ)..t, v r) 0 T := by
  have hg := hv.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  refine squeeze_zero' ?_ ?_ hg
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with I hI
  apply Finset.sum_le_sum
  intro i hi
  have ha := hv.mono_set (uIcc_subset_uIcc left_mem_uIcc (hI.1 i hi).1)
  have hb := hv.mono_set (uIcc_subset_uIcc left_mem_uIcc (hI.1 i hi).2)
  rw [dist_add_left, dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left ha hb,
    intervalIntegral.integral_interval_sub_left ha.norm hb.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- The representative from the initial trace and the time primitive. -/
def slice (u : Motion μ) (P : ℝ × Vec → Vec) (x : Vec) (t : ℝ) :=
  u.m 0 x + ∫ r in (0 : ℝ)..t, P (r,x)

/-- A single absolutely continuous spin with square-integrable time derivative. -/
structure SpinCurve (m p : ℝ → Vec) (T : ℝ) : Prop where
  time_pos : 0 < T
  ac : AbsolutelyContinuousOnInterval m 0 T
  velocity : ∀ᵐ t ∂window T, HasDerivAt m (p t) t
  unit : ∀ t ∈ Icc 0 T, ‖m t‖ = 1
  action : Integrable (fun t => ‖p t‖ ^ 2) (window T)

variable [IsFiniteMeasure μ] {P : ℝ × Vec → Vec}

namespace Represents

theorem slice_eq (rep : Represents u T P) (h : SpherePath u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂μ, slice u P x t = u.m t x := by
  filter_upwards [rep.increment h ht, Lp.coeFn_sub (u.m t) (u.m 0)] with x he hs
  rw [slice, intervalIntegral.integral_of_le ht.1, he, hs, Pi.sub_apply, add_sub_cancel]

lemma interval_ae (rep : Represents u T P) (h : SpherePath u T) :
    ∀ᵐ x ∂μ, IntervalIntegrable (fun r => P (r,x)) volume 0 T := by
  filter_upwards [(rep.integrable h).prod_left_ae] with x hx
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h.time_pos.le).mpr hx

lemma ac_ae (rep : Represents u T P) (h : SpherePath u T) :
    ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (slice u P x) 0 T := by
  filter_upwards [rep.interval_ae h] with x hx
  exact ac_primitive hx (u.m 0 x)

lemma velocity_ae (rep : Represents u T P) (h : SpherePath u T) :
    ∀ᵐ x ∂μ, ∀ᵐ t ∂window T, HasDerivAt (slice u P x) (P (t,x)) t := by
  filter_upwards [rep.interval_ae h] with x hx
  filter_upwards [ae_restrict_of_ae hx.ae_hasDerivAt_integral,
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hm
  have hmem : t ∈ uIcc 0 T := by
    rw [uIcc_of_le h.time_pos.le]; exact Ioc_subset_Icc_self hm
  exact (ht hmem 0 left_mem_uIcc).const_add (u.m 0 x)

/-- A countable dense set and continuity give a common full-measure spatial
set of spins satisfying the constraint at every time. -/
theorem unit_ae (rep : Represents u T P) (h : SpherePath u T) :
    ∀ᵐ x ∂μ, ∀ t ∈ Icc 0 T, ‖slice u P x t‖ = 1 := by
  let _ : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr h.time_pos.le⟩⟩
  let d := denseSeq (Icc 0 T)
  have hu : ∀ᵐ x ∂μ, ∀ n, ‖slice u P x (d n)‖ = 1 := by
    rw [ae_all_iff]
    intro n
    filter_upwards [rep.slice_eq h (d n).property, h.unit _ (d n).property] with x he hx
    rwa [he]
  filter_upwards [rep.ac_ae h, hu] with x hx he
  have hc := hx.continuousOn
  rw [uIcc_of_le h.time_pos.le] at hc
  have eqn : (fun r : Icc 0 T => ‖slice u P x r‖) = fun _ => (1 : ℝ) :=
    (denseRange_denseSeq (Icc 0 T)).equalizer hc.norm.domRestrict continuous_const (funext he)
  exact fun t ht => congrFun eqn ⟨t,ht⟩

/-- Time-Sobolev slicing for the sphere-valued path, including endpoint
traces, with the very same velocity used in the product action. -/
theorem slicing (rep : Represents u T P) (h : SpherePath u T) :
    ∀ᵐ x ∂μ, SpinCurve (slice u P x) (fun r => P (r,x)) T ∧
      slice u P x 0 = u.m 0 x ∧ slice u P x T = u.m T x := by
  filter_upwards [rep.ac_ae h, rep.velocity_ae h, rep.unit_ae h, (rep.square h).prod_left_ae,
    rep.slice_eq h (left_mem_Icc.mpr h.time_pos.le),
    rep.slice_eq h (right_mem_Icc.mpr h.time_pos.le)] with x ha hv hu hi h0 hT
  exact ⟨⟨h.time_pos, ha, hv, hu, hi⟩, h0, hT⟩

end Represents

end MicromagneticDynamicsLaw.Switching
