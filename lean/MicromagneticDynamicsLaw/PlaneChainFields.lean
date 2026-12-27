-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainVariation
public import MicromagneticDynamicsLaw.StressEnergy

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Stress

/-! # Configuration regularity of the reference-subtracted L² field

On either geometry the space-time bound on the time partial suffices for
the Bochner increment formula. No L¹ time derivative is needed here.
-/

variable {F : Film} {B ref : Vec} {t : ℝ}

/-- A value chart using the L² class of the excess magnetization. -/
def values (F : Film) (ref : Vec) : Chart F (Field F.μ) where
  encode := excess F ref
  value := ContinuousLinearMap.id ℝ _

theorem deviation_mem (h : Localization F B ref) (ht : 0 ≤ t) :
    MemLp (deviation F t ref) 2 F.μ := by
  rcases F.domain with ⟨hs,_⟩|⟨A,hs,_⟩
  · exact deviation_square ht (h.excess hs t ht)
  · apply square_compact (show IsCompact F.S from hs ▸ A.compact F.h)
    intro p hp
    exact (((F.regular ht (F.sub hp)).continuousAt.comp (f := fun p => (t,p))
      (by fun_prop)).sub continuousAt_const).continuousWithinAt

theorem values_ae (h : Localization F B ref) (ht : 0 ≤ t) :
    ∀ᵐ p ∂F.μ, (values F ref).path t p = F.m (t,p) - ref := by
  have hm := deviation_mem h ht
  change ∀ᵐ p ∂F.μ, excess F ref (fun p => F.m (t,p)) p = _
  rw [excess_eq hm]
  exact hm.coeFn_toLp

theorem values_represents (h : Localization F B ref) : (values F ref).Represents ref := by
  intro t ht v r
  change ∀ᵐ p ∂F.μ, excess F ref (shift F.m t v r) p = _
  have hm : MemLp (fun p => shift F.m t v r p - ref) 2 F.μ := by
    simp_rw [move_shift]
    rcases F.domain with ⟨hs,_⟩|⟨A,hs,_⟩
    · exact (deviation_mem h ht.le).comp_measurePreserving (move_mp hs _)
    · apply square_compact (show IsCompact F.S from hs ▸ A.compact F.h)
      intro p hp
      exact (((F.regular ht.le (move_mem (F.sub hp) (r • v))).continuousAt.comp
        (f := fun q => (t,move (r • v) q))
        (show ContinuousAt (fun q => (t,move (r • v) q)) p by simp only [move_apply]; fun_prop)
        ).sub continuousAt_const).continuousWithinAt
  rw [excess_eq hm]
  exact hm.coeFn_toLp

theorem values_translation_slab (h : Localization F B ref) (hs : F.S = slab F.h)
    (ht : 0 < t) {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    HasDerivAt ((values F ref).orbit t v) (F.field t (axis v) (axis_mem hv)) 0 := by
  have hm := deviation_mem h ht.le
  apply (deviation_derivative hs ht.le hm hv).congr_of_eventuallyEq
  filter_upwards with r
  apply Lp.ext
  filter_upwards [values_represents h t ht v r, pull_rep hs (r • v) hm.coeFn_toLp]
    with p h₁ h₂
  exact h₁.trans (by rw [move_shift, h₂]; rfl)

theorem velocity_integrable (F : Film) (ht : 0 < t) :
    IntervalIntegrable F.p volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    ((F.field_square ht (v := T) (by simp)).integrable (by norm_num))

/-- Testing the time increment against arbitrary L² fields and using Fubini
gives the Bochner primitive with the correct initial and terminal traces. -/
theorem values_increment (h : Localization F B ref) (ht : 0 ≤ t) :
    (values F ref).path t = (∫ s in (0:ℝ)..t, F.p s) + (values F ref).path 0 := by
  rcases ht.eq_or_lt with he|ht
  · simp [← he]
  rw [← sub_eq_iff_eq_add]
  apply ext_inner_left ℝ
  intro z
  let g := fun q : Event => ⟪z q.2,D T F.m q⟫
  have hi : Integrable g (F.spaceTimeMeasure t) :=
    inner_integrable ((Lp.memLp z).comp_snd _) (F.spaceTime ht (v := T) (by simp))
  have he : (∫ s in (0:ℝ)..t, ⟪z,F.p s⟫) = ∫ s in Icc 0 t, ∫ p, g (s,p) ∂F.μ := by
    rw [intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun _ hs =>
      Flow.pin_pair hs.1 z (v := T) (by simp)
  change ⟪z,_⟫ = (innerSL ℝ z) _
  rw [← (innerSL ℝ z).intervalIntegral_comp_comm (velocity_integrable F ht)]
  change ⟪z,_⟫ = ∫ s in (0:ℝ)..t, ⟪z,F.p s⟫
  rw [he, ← integral_prod _ hi, integral_prod_symm _ hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((values F ref).path t) ((values F ref).path 0),
    values_ae h ht.le, values_ae h le_rfl, ae_restrict_mem F.measurable] with p hd h₁ h₂ hp
  rw [hd,Pi.sub_apply,h₁,h₂,inner_sub_right]
  exact (F.rate_integral (z p) ref le_rfl ht.le hp).symm

theorem values_ac (h : Localization F B ref) {r : ℝ} (hr : 0 < r) :
    AbsolutelyContinuousOnInterval (values F ref).path 0 r := by
  have hv := velocity_integrable F hr
  have hg := hv.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have ha : AbsolutelyContinuousOnInterval
      (fun t => (∫ s in (0:ℝ)..t, F.p s) + (values F ref).path 0) 0 r := by
    refine squeeze_zero' ?_ ?_ hg
    · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
    rw [eventually_inf_principal]
    filter_upwards with I hI
    apply Finset.sum_le_sum
    intro i hi
    have hu := hv.mono_set (uIcc_subset_uIcc left_mem_uIcc (hI.1 i hi).1)
    have hw := hv.mono_set (uIcc_subset_uIcc left_mem_uIcc (hI.1 i hi).2)
    rw [dist_add_right,dist_eq_norm,Real.dist_eq,intervalIntegral.integral_interval_sub_left hu hw,
      intervalIntegral.integral_interval_sub_left hu.norm hw.norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  apply ha.congr
  rw [uIcc_of_le hr.le]
  exact fun _ ht => (values_increment h ht.1).symm

theorem values_time (h : Localization F B ref) :
    ∀ᵐ t, 0 < t → HasDerivAt (values F ref).path (F.p t) t := by
  apply ae_positive
  intro r hr
  rw [ae_restrict_iff' measurableSet_Icc]
  have hl : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [(velocity_integrable F hr).ae_hasDerivAt_integral,hl] with t hd hn ht
  have hu : t ∈ uIcc 0 r := by rw [uIcc_of_le hr.le]; exact ht
  apply ((hd hu 0 left_mem_uIcc).add_const ((values F ref).path 0)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (lt_of_le_of_ne ht.1 hn.symm)] with s hs
  exact values_increment h hs.le

theorem values_motion_slab (h : Localization F B ref) (hs : F.S = slab F.h) :
    (values F ref).Motion := by
  refine ⟨fun _ ht _ hv => (values_translation_slab h hs ht hv).differentiableAt, ?_,
    fun _ hr => values_ac h hr⟩
  filter_upwards [values_time h] with t hd ht using (hd ht).differentiableAt

namespace Chart
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Adjoin extra coordinates, for instance the three weak gradient columns.
The projected value still reads precisely the field perturbation. -/
def graph (C : Chart F E) (J : (Space → Vec) → G) : Chart F (E × G) where
  encode m := (C.encode m,J m)
  value := C.value.comp (ContinuousLinearMap.fst ℝ E G)

theorem Represents.graph {C : Chart F E} (h : C.Represents ref) (J : (Space → Vec) → G) :
    (C.graph J).Represents ref := h

theorem Motion.graph {C : Chart F E} (h : C.Motion) (J : (Space → Vec) → G)
    (hx : ∀ t, 0 < t → ∀ v, v ∈ ({ex,ey} : Set Dynamics.Plane) →
      DifferentiableAt ℝ (fun r => J (shift F.m t v r)) 0)
    (ht : ∀ᵐ t, 0 < t → DifferentiableAt ℝ (fun s => J (profile F s)) t)
    (ha : ∀ r, 0 < r → AbsolutelyContinuousOnInterval (fun s => J (profile F s)) 0 r) :
    (C.graph J).Motion := by
  refine ⟨fun t h₁ v hv => (h.spatial t h₁ v hv).prodMk (hx t h₁ v hv),?_,?_⟩
  · filter_upwards [h.temporal,ht] with t h₁ h₂ h₃ using (h₁ h₃).prodMk (h₂ h₃)
  · intro r hr
    have a := (ContinuousLinearMap.inl ℝ E G).lipschitzWith.comp_absolutelyContinuousOnInterval
      (h.ac r hr)
    have b := (ContinuousLinearMap.inr ℝ E G).lipschitzWith.comp_absolutelyContinuousOnInterval
      (ha r hr)
    apply (a.add b).congr
    intro s _
    exact Prod.ext (add_zero (C.path s)) (zero_add (J (profile F s)))

end Chart

end MicromagneticDynamicsLaw.PlaneChain
