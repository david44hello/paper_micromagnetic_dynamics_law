-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingDissipation

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Filter Topology

variable {μ : Measure Vec} {u : Motion μ} {T α γ s : ℝ}

/-- Joint measurability of a Bochner integral with measurable time limits. -/
lemma moving_integral {X : Type*} [MeasurableSpace X]
    {f : X × ℝ → Vec} (hf : StronglyMeasurable f)
    {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    StronglyMeasurable (fun x => ∫ t in Ioc (a x) (b x), f (x,t)) := by
  let S := {w : X × ℝ | a w.1 < w.2 ∧ w.2 ≤ b w.1}
  have hs : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have h : (fun x => ∫ t in Ioc (a x) (b x), f (x,t)) =
      (fun x => ∫ t, S.indicator f (x,t)) := by
    funext x
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioc (a x) (b x)
    · rw [indicator_of_mem ht, indicator_of_mem (show (x,t) ∈ S from ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show (x,t) ∉ S from ht)]
  rw [h]
  exact (hf.indicator hs).integral_prod_right'

variable {P : ℝ × Vec → Vec}

/-- The absolute-continuity representative is itself jointly measurable. -/
theorem Represents.slice_measurable (rep : Represents u T P) :
    StronglyMeasurable (fun w : ℝ × Vec => slice u P w.2 w.1) := by
  have hp : StronglyMeasurable (fun w : (ℝ × Vec) × ℝ => P (w.2,w.1.2)) :=
    rep.measurable.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact ((Lp.stronglyMeasurable (u.m 0)).comp_measurable measurable_snd).add
    ((moving_integral hp (measurable_const (a := (0 : ℝ))) measurable_fst).sub
      (moving_integral hp measurable_fst (measurable_const (a := (0 : ℝ)))))

namespace SpherePath

/-- The path recovers its values, including the final trace, by integration
of the Bochner velocity in the spatial Hilbert space. -/
theorem integral_velocity (h : SpherePath u T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    u.m t = u.m 0 + ∫ r in Ioc 0 t, u.p r := by
  have hw : window t ≤ window T := Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hp : Integrable u.p (window t) := (h.velocity_sq.mono_measure hw).integrable (by norm_num)
  apply ext_inner_left ℝ
  intro e
  rw [inner_add_right, ← integral_inner hp, h.test ht, inner_sub_right]
  ring

/-- Conversely the integral representative of a W¹,² path suffices, without
assuming absolute continuity or its derivative as separate inputs. -/
theorem of_integral (ht : 0 < T) (hp : MemLp u.p 2 (window T))
    (hm : ∀ t ∈ Icc 0 T, UnitField (u.m t))
    (he : ∀ t ∈ Icc 0 T, u.m t = u.m 0 + ∫ r in Ioc 0 t, u.p r) : SpherePath u T := by
  have hi : IntervalIntegrable u.p volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hp.integrable (by norm_num))
  let f (t : ℝ) := u.m 0 + ∫ r in (0 : ℝ)..t, u.p r
  have hfe : EqOn f u.m (Icc 0 T) := by
    intro t h
    unfold f
    rw [intervalIntegral.integral_of_le h.1, ← he t h]
  refine ⟨ht, (ac_primitive hi (u.m 0)).congr ?_, ?_, hp, hm⟩
  · rw [uIcc_of_le ht.le]
    exact hfe
  · filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem (μ := volume) measurableSet_Ioc, (countable_singleton T).ae_notMem (window T)]
      with t hd h hn
    have hm' : t ∈ uIcc 0 T := by rw [uIcc_of_le ht.le]; exact Ioc_subset_Icc_self h
    have hf : HasDerivAt f (u.p t) t := (hd hm' 0 left_mem_uIcc).const_add (u.m 0)
    apply hf.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds h.1 (lt_of_le_of_ne h.2 hn)] with r hr
    exact (hfe hr).symm

variable [IsFiniteMeasure μ]

/-- A.e. velocity tangency follows from the sphere constraint and time regularity.
Fubini transfers the pointwise time-curve derivative identity back to spatial fields. -/
theorem tangent (h : SpherePath u T) : ∀ᵐ t ∂window T, Tangent (u.m t) (u.p t) := by
  obtain ⟨P, rep⟩ := h.representative
  have hxy : ∀ᵐ x ∂μ, ∀ᵐ t ∂window T, ⟪P (t,x), slice u P x t⟫ = 0 := by
    filter_upwards [rep.slicing h] with x hx
    exact hx.1.tangent
  have hmeas : MeasurableSet {w : ℝ × Vec | ⟪P (w.1,w.2), slice u P w.2 w.1⟫ = 0} :=
    measurableSet_eq_fun (rep.measurable.inner rep.slice_measurable).measurable measurable_const
  have hyx : ∀ᵐ t ∂window T, ∀ᵐ x ∂μ, ⟪P (t,x), slice u P x t⟫ = 0 :=
    (Measure.ae_ae_comm hmeas).mpr hxy
  filter_upwards [hyx, rep.slices, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t he hp ht
  filter_upwards [he, hp, rep.slice_eq h (Ioc_subset_Icc_self ht)] with x hx hy hz
  rwa [hy, hz] at hx

/-- Construct the strong variational solution from the actual pointwise
force equation, eliminating the separate velocity-tangency premise. -/
theorem strong_of_force (h : SpherePath u T) (hv : 0 < V μ) (ha : 0 < α)
    (hg : 0 < γ) (hs : 0 < s) (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂μ,
      γ • perp (u.m t x) (u.B t x) =
        cross (u.m t x) (u.p t x) - u.h t x + α • u.p t x)
    (he : AbsolutelyContinuousOnInterval u.E 0 T)
    (hc : ∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t) :
    Strong u T α γ s := by
  refine ⟨h.time_pos, ha, hg, hs, hv, h.path, h.velocity, h.velocity_sq, hb, ?_, he, hc⟩
  filter_upwards [hf, h.tangent, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hf' hp ht
  exact LLG.of_ae (h.unit t (Ioc_subset_Icc_self ht)) hp hf'

end SpherePath

end MicromagneticDynamicsLaw.Switching
