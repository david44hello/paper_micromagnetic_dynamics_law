-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingForce

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Lebesgue measure on the switching interval. -/
abbrev window (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

/-- Cauchy-Schwarz for two scalar functions on a measure space. -/
theorem integral_CS {X : Type*} [MeasurableSpace X] {ν : Measure X} {a b : X → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    (∫ t, a t * b t ∂ν) ^ 2 ≤ (∫ t, a t ^ 2 ∂ν) * (∫ t, b t ^ 2 ∂ν) := by
  have pair : ∀ (f g : X → ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν),
      ⟪hf.toLp f, hg.toLp g⟫ = ∫ t, f t * g t ∂ν := by
    intro f g hf hg
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t he he'
    simp [he, he', mul_comm]
  have hc := real_inner_mul_inner_self_le (ha.toLp a) (hb.toLp b)
  rw [pair a b ha hb, pair a a ha ha, pair b b hb hb] at hc
  simpa only [sq] using hc

/-- Weighted temporal Cauchy-Schwarz. The rate vanishes wherever the weight is
zero, so the factorization remains exact there. -/
theorem weighted_CS {T : ℝ} {A D w : ℝ → ℝ}
    (ha : MemLp A 2 (window T)) (hd : AEMeasurable D (window T))
    (hw : AEMeasurable w (window T))
    (hw0 : ∀ᵐ t ∂window T, 0 ≤ w t) (hw1 : ∀ᵐ t ∂window T, w t ≤ 1)
    (hz : ∀ᵐ t ∂window T, w t = 0 → D t = 0)
    (hi : Integrable (fun t => D t ^ 2 / w t) (window T)) :
    (∫ t in Ioc 0 T, A t * D t) ^ 2 ≤
      (∫ t in Ioc 0 T, A t ^ 2 * w t) * ∫ t in Ioc 0 T, D t ^ 2 / w t := by
  let f (t : ℝ) := A t * Real.sqrt (w t)
  let g (t : ℝ) := D t / Real.sqrt (w t)
  have hf : (fun t => f t ^ 2) =ᵐ[window T] fun t => A t ^ 2 * w t := by
    filter_upwards [hw0] with t ht
    simp only [f, mul_pow, Real.sq_sqrt ht]
  have hg : (fun t => g t ^ 2) =ᵐ[window T] fun t => D t ^ 2 / w t := by
    filter_upwards [hw0] with t ht
    simp only [g, div_pow, Real.sq_sqrt ht]
  have hfg : (fun t => f t * g t) =ᵐ[window T] fun t => A t * D t := by
    filter_upwards [hw0, hz] with t ht ht'
    rcases ht.eq_or_lt with h | h
    · simp [f, g, ht' h.symm]
    · simp only [f, g, mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne']
  have hf2 : MemLp f 2 (window T) := by
    refine (memLp_two_iff_integrable_sq
      (ha.aemeasurable.mul hw.sqrt).aestronglyMeasurable).2 ?_
    refine ha.integrable_sq.mono_nonneg
      ((ha.aemeasurable.pow_const 2).mul hw).aestronglyMeasurable ?_ ?_ |>.congr hf.symm
    · filter_upwards [hw0] with t ht
      exact mul_nonneg (sq_nonneg _) ht
    · filter_upwards [hw1] with t ht
      exact mul_le_of_le_one_right (sq_nonneg _) ht
  have hg2 : MemLp g 2 (window T) :=
    (memLp_two_iff_integrable_sq (hd.div hw.sqrt).aestronglyMeasurable).2 (hi.congr hg.symm)
  have hc := integral_CS hf2 hg2
  rwa [integral_congr_ae hf, integral_congr_ae hg, integral_congr_ae hfg] at hc

variable {μ : Measure Vec}

/-- Time-dependent spatial fields and the scalar internal energy. -/
structure Motion (μ : Measure Vec) where
  m : ℝ → Field μ
  p : ℝ → Field μ
  h : ℝ → Field μ
  B : ℝ → Field μ
  E : ℝ → ℝ

/-- Strong-solution inputs used below. The energy chain rule is the variational
identity tested on the velocity, before time integration. -/
structure Strong (u : Motion μ) (T α γ s : ℝ) : Prop where
  time_pos : 0 < T
  damping_pos : 0 < α
  gyro_pos : 0 < γ
  spin_pos : 0 < s
  volume_pos : 0 < V μ
  path : AbsolutelyContinuousOnInterval u.m 0 T
  velocity : ∀ᵐ t ∂window T, HasDerivAt u.m (u.p t) t
  velocity_sq : MemLp u.p 2 (window T)
  field_sq : MemLp u.B 2 (window T)
  equation : ∀ᵐ t ∂window T, LLG α γ (u.m t) (u.p t) (u.h t) (u.B t)
  energy : AbsolutelyContinuousOnInterval u.E 0 T
  chain : ∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t

namespace Motion

def action (u : Motion μ) (T : ℝ) := ∫ t in Ioc 0 T, ‖u.p t‖ ^ 2

def exposure (u : Motion μ) (T : ℝ) := ∫ t in Ioc 0 T, ‖u.B t‖ ^ 2

def rms (u : Motion μ) (T : ℝ) := Real.sqrt (u.exposure T / (V μ * T))

lemma rms_integral (u : Motion μ) (T : ℝ) :
    u.rms T = Real.sqrt ((∫ t in Ioc 0 T, ∫ x, ‖u.B t x‖ ^ 2 ∂μ) / (V μ * T)) := by
  simp only [rms, exposure, norm_sq_integral]

variable [IsFiniteMeasure μ]

def M (u : Motion μ) (z : Vec) (t : ℝ) := mean z (u.m t)

def D (u : Motion μ) (z : Vec) (t : ℝ) := mean z (u.p t)

def weight (u : Motion μ) (z : Vec) (t : ℝ) := 1 - u.M z t ^ 2

def delta (u : Motion μ) (z : Vec) (T : ℝ) :=
  |Real.arccos (u.M z T) - Real.arccos (u.M z 0)|

def polarAction (u : Motion μ) (z : Vec) (T : ℝ) :=
  ∫ t in Ioc 0 T, u.D z t ^ 2 / u.weight z t

/-- The angular length input, with the zero-denominator convention at the poles. -/
def Angular (u : Motion μ) (z : Vec) (T : ℝ) : Prop :=
  (Real.arccos (u.M z T) - Real.arccos (u.M z 0)) ^ 2 ≤
    T * ∫ t in Ioc 0 T, u.D z t ^ 2 / (1 - u.M z t ^ 2)

def Symmetric (u : Motion μ) {z : Vec} (hz : ‖z‖ = 1) (T : ℝ) : Prop :=
  ∀ᵐ t ∂window T, SpinSymm hz (u.m t) (u.h t)

def Axial (u : Motion μ) (z : Vec) (A : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ᵐ t ∂window T, u.B t = A t • uniform μ z

end Motion

namespace Strong

variable {u : Motion μ} {T α γ s : ℝ} (sol : Strong u T α γ s)

include sol

lemma action_integrable : Integrable (fun t => ‖u.p t‖ ^ 2) (window T) :=
  (memLp_two_iff_integrable_sq_norm sol.velocity_sq.aestronglyMeasurable).1 sol.velocity_sq

lemma exposure_integrable : Integrable (fun t => ‖u.B t‖ ^ 2) (window T) :=
  (memLp_two_iff_integrable_sq_norm sol.field_sq.aestronglyMeasurable).1 sol.field_sq

lemma energy_ae : (fun t => -⟪u.h t, u.p t⟫) =ᵐ[window T] fun t => deriv u.E t / s := by
  filter_upwards [sol.chain] with t ht
  rw [ht.deriv, mul_div_cancel_left₀ _ sol.spin_pos.ne']

lemma energy_integrable : Integrable (fun t => -⟪u.h t, u.p t⟫) (window T) := by
  have hd : Integrable (deriv u.E) (window T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le sol.time_pos.le).1
      sol.energy.intervalIntegrable_deriv
  exact (hd.div_const s).congr sol.energy_ae.symm

theorem energy_integral :
    (∫ t in Ioc 0 T, -⟪u.h t, u.p t⟫) = (u.E T - u.E 0) / s := by
  rw [integral_congr_ae sol.energy_ae, integral_div,
    ← intervalIntegral.integral_of_le sol.time_pos.le, sol.energy.integral_deriv_eq_sub]

variable [IsFiniteMeasure μ]

lemma mean_ac (z : Vec) : AbsolutelyContinuousOnInterval (u.M z) 0 T := by
  let L := (V μ)⁻¹ • innerSL ℝ (uniform μ z)
  change AbsolutelyContinuousOnInterval (fun t => mean z (u.m t)) 0 T
  simpa [L, Function.comp_def, mean, div_eq_inv_mul] using
    L.lipschitzWith.comp_absolutelyContinuousOnInterval sol.path

lemma mean_velocity (z : Vec) : ∀ᵐ t ∂window T, HasDerivAt (u.M z) (u.D z t) t := by
  filter_upwards [sol.velocity] with t ht
  exact mean_deriv ht z

lemma D_meas (z : Vec) : AEMeasurable (u.D z) (window T) := by
  have hc : Continuous (fun v : Field μ => mean z v) := by unfold mean; fun_prop
  exact (hc.comp_aestronglyMeasurable sol.velocity_sq.aestronglyMeasurable).aemeasurable

lemma weight_meas (z : Vec) : AEMeasurable (u.weight z) (window T) := by
  have hc := (sol.mean_ac z).continuousOn
  rw [uIcc_of_le sol.time_pos.le] at hc
  have hm : AEMeasurable (u.M z) (window T) :=
    (hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  exact aemeasurable_const.sub (hm.pow_const 2)

variable {z : Vec} (hz : ‖z‖ = 1)
include hz

lemma weight_pos_ae : ∀ᵐ t ∂window T, 0 ≤ u.weight z t := by
  filter_upwards [sol.equation] with t ht
  exact weight_nonneg sol.volume_pos ht.unit hz

lemma rate_nonneg : ∀ᵐ t ∂window T, 0 ≤ rate z (u.m t) (u.p t) := by
  filter_upwards [sol.weight_pos_ae hz] with t ht
  exact div_nonneg (sq_nonneg _) ht

lemma rate_integrable :
    Integrable (fun t => rate z (u.m t) (u.p t)) (window T) := by
  refine (sol.action_integrable.div_const (V μ)).mono_nonneg
    (((sol.D_meas z).pow_const 2).div (sol.weight_meas z)).aestronglyMeasurable
    (sol.rate_nonneg hz) ?_
  filter_upwards [sol.equation] with t ht
  apply (le_div_iff₀' sol.volume_pos).2
  exact kinetic_rate hz sol.volume_pos ht.unit ht.tangent

end Strong

end MicromagneticDynamicsLaw.Switching
