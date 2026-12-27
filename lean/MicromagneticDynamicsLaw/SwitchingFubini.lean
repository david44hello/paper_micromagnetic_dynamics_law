-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingRotation
public import MicromagneticDynamicsLaw.SwitchingRepresentative

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Filter Topology

variable {μ : Measure Vec} {u : Motion μ} {T α γ s : ℝ}

/-- Kinematic assumptions for part (a), independent of force and internal energy.
The time representative is absolutely continuous with the given L² velocity. -/
structure SpherePath (u : Motion μ) (T : ℝ) : Prop where
  time_pos : 0 < T
  path : AbsolutelyContinuousOnInterval u.m 0 T
  velocity : ∀ᵐ t ∂window T, HasDerivAt u.m (u.p t) t
  velocity_sq : MemLp u.p 2 (window T)
  unit : ∀ t ∈ Icc 0 T, UnitField (u.m t)

lemma Strong.spherePath [IsFiniteMeasure μ] (sol : Strong u T α γ s) : SpherePath u T :=
  ⟨sol.time_pos, sol.path, sol.velocity, sol.velocity_sq, sol.unit_all⟩

/-- Jointly measurable velocity in time-first coordinates, with its prescribed
spatial L² classes at almost every time. -/
structure Represents (u : Motion μ) (T : ℝ) (P : ℝ × Vec → Vec) : Prop where
  measurable : StronglyMeasurable P
  slices : ∀ᵐ t ∂window T, (fun x => P (t,x)) =ᵐ[μ] u.p t

theorem SpherePath.representative (h : SpherePath u T) : ∃ P, Represents u T P := by
  obtain ⟨P, hm, hs⟩ := joint_representative_ae h.velocity_sq.aestronglyMeasurable
  exact ⟨P, hm, hs⟩

/-- Scalar testing of the Hilbert-valued primitive formula. -/
theorem SpherePath.test (h : SpherePath u T) {t : ℝ} (ht : t ∈ Icc 0 T) (e : Field μ) :
    (∫ r in Ioc 0 t, ⟪e, u.p r⟫) = ⟪e, u.m t - u.m 0⟫ := by
  let g (r : ℝ) := ⟪e, u.m r⟫
  have hac : AbsolutelyContinuousOnInterval g 0 t := by
    have hc : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le h.time_pos.le]
      exact Icc_subset_Icc_right ht.2
    exact (innerSL ℝ e).lipschitzWith.comp_absolutelyContinuousOnInterval (h.path.mono hc)
  have hw : window t ≤ window T := Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have he : (fun r => ⟪e, u.p r⟫) =ᵐ[window t] deriv g := by
    filter_upwards [ae_mono hw h.velocity] with r hr
    exact ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt r hr).deriv.symm
  rw [integral_congr_ae he, ← intervalIntegral.integral_of_le ht.1,
    hac.integral_deriv_eq_sub, inner_sub_right]

namespace Represents

variable {P : ℝ × Vec → Vec}

lemma norm_ae (rep : Represents u T P) :
    (fun t => ∫ x, ‖P (t,x)‖ ^ 2 ∂μ) =ᵐ[window T] fun t => ‖u.p t‖ ^ 2 := by
  filter_upwards [rep.slices] with t ht
  rw [norm_sq_integral]
  exact integral_congr_ae (ht.fun_comp (fun v : Vec => ‖v‖ ^ 2))

variable [IsFiniteMeasure μ]

theorem square (rep : Represents u T P) (h : SpherePath u T) :
    Integrable (fun w => ‖P w‖ ^ 2) ((window T).prod μ) := by
  apply (integrable_prod_iff (rep.measurable.norm.pow 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [rep.slices] with t ht
    have hp := (Lp.memLp (u.p t)).ae_eq ht.symm
    exact (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  · have hp := (memLp_two_iff_integrable_sq_norm h.velocity_sq.aestronglyMeasurable).mp h.velocity_sq
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using hp.congr rep.norm_ae.symm

lemma integrable (rep : Represents u T P) (h : SpherePath u T) :
    Integrable P ((window T).prod μ) :=
  ((memLp_two_iff_integrable_sq_norm rep.measurable.aestronglyMeasurable).mpr
    (rep.square h)).integrable (by norm_num)

/-- Fubini identifies the spatial integral of pointwise time actions with
the time integral of the spatial Hilbert norms. -/
theorem action_eq (rep : Represents u T P) (h : SpherePath u T) :
    (∫ x, ∫ t in Ioc 0 T, ‖P (t,x)‖ ^ 2 ∂volume ∂μ) = u.action T := by
  rw [← integral_integral_swap (f := fun t x => ‖P (t,x)‖ ^ 2) (rep.square h)]
  exact integral_congr_ae rep.norm_ae

theorem action_prod (rep : Represents u T P) (h : SpherePath u T) :
    (∫ w, ‖P w‖ ^ 2 ∂(window T).prod μ) = u.action T := by
  rw [integral_prod _ (rep.square h)]
  exact integral_congr_ae rep.norm_ae

/-- For every fixed time, identify the integral of the joint representative
as the spatial increment. The proof tests against all spatial indicators. -/
theorem increment (rep : Represents u T P) (h : SpherePath u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fun x => ∫ r in Ioc 0 t, P (r,x)) =ᵐ[μ] (u.m t - u.m 0 : Field μ) := by
  have hw : window t ≤ window T := Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hip : Integrable P ((window t).prod μ) :=
    (rep.integrable h).mono_measure (Measure.prod_mono hw le_rfl)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hip.integral_prod_right
    ((Lp.memLp _).integrable (by norm_num)) ?_
  intro S hS hfin
  have his : Integrable P ((window t).prod (μ.restrict S)) :=
    hip.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_integral_swap (f := fun r x => P (r,x)) his]
  apply ext_inner_left ℝ
  intro c
  rw [← integral_inner his.integral_prod_left, ← L2.inner_indicatorConstLp_eq_inner_setIntegral
    ℝ hS hfin.ne, ← h.test ht]
  apply integral_congr_ae
  filter_upwards [ae_mono hw rep.slices] with r hr
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral]
  rw [integral_congr_ae (ae_restrict_of_ae hr)]

end Represents

end MicromagneticDynamicsLaw.Switching
