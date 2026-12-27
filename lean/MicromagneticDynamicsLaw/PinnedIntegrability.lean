-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedWindow

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! The separate scalar pinning force and power are integrable in time.
This does not require a Bochner time norm for the pinning variation or
an absolute-continuity assumption on the pinning energy. -/

variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {Jt : Noether.TestSpace ν}
  {D : Drive ν} {m : Motion ν} {pin : ℝ → Space ν} {U : ℝ → ℝ} {t T : ℝ}

def pinForce (m : Motion ν) (pin : ℝ → Space ν) (t : ℝ) := -⟪pin t, m.g t 0⟫
def pinPower (m : Motion ν) (pin : ℝ → Space ν) (t : ℝ) := ⟪pin t, m.p t⟫
def spinForce (D : Drive ν) (R : Noether.Reference ν) (m : Motion ν) (t : ℝ) :=
  D.sotForce (R.wall (m.u t)) (m.g t 0)

def powerRate (D : Drive ν) (R : Noether.Reference ν) (m : Motion ν) (t : ℝ) :=
  D.load * speed m t + spinPower D R m t - D.α * D.s * dissipation m t -
    D.s * D.u * phase R m t + D.β * D.s * D.u * correlation m t

def internalEnergy (F : Noether.Film ν K) (m : Motion ν) (t : ℝ) :=
  F.energy (m.u t) (m.g t)

namespace Solution
variable (h : Solution F Jt D m pin U T)
include h

theorem ac_internal :
    AbsolutelyContinuousOnInterval (internalEnergy F m) 0 T :=
  F.ac h.ac.value h.ac.gradient (by rw [uIcc_of_le h.positive.le]; exact h.sphere)

theorem speed_integrable : Integrable (speed m) (times T) := by
  have hc : AbsolutelyContinuousOnInterval (fun t => F.T.core + m.u t) 0 T :=
    (isometry_add_left F.T.core).lipschitzWith.comp_absolutelyContinuousOnInterval h.ac.value
  have hr : MemLp (fun t => DMI.generator (F.T.core + m.u t)) 2 (times T) :=
    Ferri.Bridge.ac_mem (DMI.generator.lipschitzWith.comp_absolutelyContinuousOnInterval hc)
  have hz := Ferri.Bridge.act_mem F.T (Ferri.Bridge.ac_mem h.ac.value) hr
  apply ((Ferri.inner_integrable hz h.velocity).div_const (2 * area ν)).congr
  have hi : ∀ᵐ t ∂times T, t ∈ Ioo 0 T := by
    rw [times, Ferri.window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h.slices, hi] with t ht hti
  obtain ⟨_,hd,_⟩ := ht.temporal
  have hs := Eventually.mono (Icc_mem_nhds hti.1 hti.2) h.sphere
  have hp := Noether.tangent_of_deriv hd.value hs
  rw [action_eq F.T ht.sphere]
  exact congrArg (fun r => r / (2 * area ν)) ((DMI.axis F.T ht.sphere).axial_pair (m.p t) hp)

theorem spin_integrable :
    Integrable (spinForce D F.R m) (times T) ∧ Integrable (spinPower D F.R m) (times T) := by
  have hw : MemLp (fun _ : ℝ => D.weighted) 2 (times T) := by
    unfold times Ferri.window
    exact memLp_const _
  have ha := (Ferri.Bridge.act_mem F.T (Ferri.Bridge.ac_mem h.ac.value) hw).const_smul
    (D.s * D.γ)
  constructor
  · apply (Ferri.inner_integrable ha (Ferri.Bridge.ac_mem (h.ac.gradient 0))).congr
    filter_upwards [h.slices] with t ht
    simp only [Pi.smul_apply, action_eq F.T ht.sphere]
    exact D.sot_force (DMI.spin F.T ht.sphere) _
  · apply (Ferri.inner_integrable ha h.velocity).neg.congr
    filter_upwards [h.slices] with t ht
    simp only [Pi.smul_apply, Pi.neg_apply, action_eq F.T ht.sphere]
    exact D.sot_power (DMI.spin F.T ht.sphere) _

variable (bg : Background F)
include bg

theorem pin_force_integrable : Integrable (pinForce m pin) (times T) := by
  have hi := h.finite bg
  have hc : Integrable (fun _ : ℝ => D.load) (times T) := by
    unfold times Ferri.window
    exact integrable_const _
  apply (((hc.add (hi.dx.const_mul (D.β * D.s * D.u))).add
    h.spin_integrable.1).sub hi.net).congr
  filter_upwards with t
  simp only [netForce, Drive.net, spinForce, stiffness, pinForce,
    Pi.add_apply, Pi.sub_apply, sub_sub_cancel]

theorem power_integrable : Integrable (powerRate D F.R m) (times T) := by
  have hi := h.finite bg
  exact ((((h.speed_integrable.const_mul D.load).add h.spin_integrable.2).sub
    (hi.dt.const_mul (D.α * D.s))).sub (hi.top.const_mul (D.s * D.u))).add
    (hi.corr.const_mul (D.β * D.s * D.u))

theorem rate_ae :
    (fun t => powerRate D F.R m t - pinPower m pin t) =ᵐ[times T]
      deriv (internalEnergy F m) := by
  have eq : energy F m U - U = internalEnergy F m := by
    funext r
    simp [energy,internalEnergy]
  filter_upwards [h.slices,h.instantaneous bg] with t ht hb
  have hd := hb.power.sub ht.pinning
  rw [eq] at hd
  exact hd.deriv.symm

theorem pin_power_integrable : Integrable (pinPower m pin) (times T) := by
  have hi : Integrable (deriv (internalEnergy F m)) (times T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h.positive.le).mp
      h.ac_internal.intervalIntegrable_deriv
  apply ((h.power_integrable bg).sub hi).congr
  filter_upwards [h.rate_ae bg] with t ht
  simp only [Pi.sub_apply, ← ht, sub_sub_cancel]

/-- The pinning power appears as work. No fundamental theorem of
calculus is applied to the pinning energy under its a.e. chain rule. -/
theorem integrated_power :
    (∫ t, (powerRate D F.R m t - pinPower m pin t) ∂times T) =
      internalEnergy F m T - internalEnergy F m 0 := by
  rw [integral_congr_ae (h.rate_ae bg), times, Ferri.window,
    ← intervalIntegral.integral_of_le h.positive.le, h.ac_internal.integral_deriv_eq_sub]

end Solution

end MicromagneticDynamicsLaw.Pinned
