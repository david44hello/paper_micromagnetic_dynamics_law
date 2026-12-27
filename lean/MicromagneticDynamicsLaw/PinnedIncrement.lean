-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedPeriodic

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! Finite time increments. The instantaneous pinning chain rule is
only needed a.e. For endpoint increments we also use v1's differentiability
along the path. Continuity suffices at the two endpoints. -/

variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {Jt : Noether.TestSpace ν}
  {D : Drive ν} {m : Motion ν} {pin : ℝ → Space ν} {U : ℝ → ℝ} {T : ℝ}

/-- Turn a.e. work into increments on every subinterval of an AC path. -/
theorem increment_of_ac {E w : ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval E 0 T)
    (he : ∀ᵐ t ∂times T, HasDerivAt E (w t) t)
    {a b : ℝ} (h₀ : 0 ≤ a) (hab : a ≤ b) (hT : b ≤ T) :
    (∫ t in a..b, w t) = E b - E a := by
  have ha' : AbsolutelyContinuousOnInterval E a b := by
    apply ha.mono
    rw [uIcc_of_le hab, uIcc_of_le (h₀.trans (hab.trans hT))]
    exact Icc_subset_Icc h₀ hT
  rw [← ha'.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  have h : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt E (w t) t :=
    ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc h₀ hT)) he
  exact h.mono fun _ ht => ht.deriv.symm

namespace Solution

variable (h : Solution F Jt D m pin U T) (bg : Background F)
include h bg

/-- Absolute continuity of the pinning energy is a consequence, using
integrability of the scalar pinning power from the tested LLG. -/
theorem pin_ac (hc : ContinuousOn U (Icc 0 T)) (hd : DifferentiableOn ℝ U (Ioo 0 T)) :
    AbsolutelyContinuousOnInterval U 0 T := by
  have hi : IntegrableOn (deriv U) (Ioc 0 T) :=
    (h.pin_power_integrable bg).congr (h.slices.mono fun _ ht => ht.pinning.deriv.symm)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.positive.le).mpr hi
  have hu : AbsolutelyContinuousOnInterval (fun _ => U 0) 0 T :=
    (LipschitzWith.const (U 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply ((hi'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add hu).congr
  rw [uIcc_of_le h.positive.le]
  intro t ht
  have hftc : (∫ r in (0:ℝ)..t, deriv U r) = U t - U 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hc.mono (Icc_subset_Icc le_rfl ht.2))
    · intro r hr
      have hr' : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
      exact (hd.differentiableAt (isOpen_Ioo.mem_nhds hr')).hasDerivAt
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hi.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  simp only [Pi.add_apply, hftc, sub_add_cancel]

theorem pin_ac_of_differentiable (hd : DifferentiableOn ℝ U (Icc 0 T)) :
    AbsolutelyContinuousOnInterval U 0 T :=
  h.pin_ac bg hd.continuousOn (hd.mono Ioo_subset_Icc_self)

theorem pin_increment (hd : DifferentiableOn ℝ U (Icc 0 T))
    {a b : ℝ} (h₀ : 0 ≤ a) (hab : a ≤ b) (hT : b ≤ T) :
    (∫ t in a..b, pinPower m pin t) = U b - U a :=
  increment_of_ac (h.pin_ac_of_differentiable bg hd)
    (h.slices.mono fun _ ht => ht.pinning) h₀ hab hT

theorem energy_increment (hd : DifferentiableOn ℝ U (Icc 0 T))
    {a b : ℝ} (h₀ : 0 ≤ a) (hab : a ≤ b) (hT : b ≤ T) :
    (∫ t in a..b, powerRate D F.R m t) = energy F m U b - energy F m U a :=
  increment_of_ac (E := energy F m U) (h.ac_internal.add (h.pin_ac_of_differentiable bg hd))
    ((h.instantaneous bg).mono fun _ ht => ht.power) h₀ hab hT

end Solution

end MicromagneticDynamicsLaw.Pinned
