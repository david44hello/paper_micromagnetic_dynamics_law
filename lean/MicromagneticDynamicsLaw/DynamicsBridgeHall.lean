-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Dynamics
public import MicromagneticDynamicsLaw.Planar
public import MicromagneticDynamicsLaw.Skyrmion
public import MicromagneticDynamicsLaw.DynamicsBridgeGilbert

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

namespace Bridge
open Skyrmion

/-! ## Force and power with pinning and nonadiabatic torques -/

section

namespace Flow

variable {F : Film} (L : Flow F)

/-- Pinning force uses minus the first variation tested against spatial derivatives. -/
def pinForce (F : Film) (t : ℝ) (pin : Field F.μ) : Dynamics.Plane :=
  (-⟪pin,F.x t⟫, -⟪pin,F.y t⟫)

def sotForce (t : ℝ) : Dynamics.Plane := (⟪L.sot t,F.x t⟫, ⟪L.sot t,F.y t⟫)

def sotPower (t : ℝ) := -⟪L.sot t,F.p t⟫

theorem sot_pair {t : ℝ} (ht : 0 ≤ t) {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    ⟪L.sot t,F.field t v hv⟫ =
      -(L.s*L.γ) * ∫ p, L.d p * ⟪L.pol,J (F.m (t,p)) (D v F.m (t,p))⟫ ∂F.μ := by
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [F.coe t v hv,L.sot_ae t] with p hv' hs
  rw [hv',hs,real_inner_smul_left,J_skew,real_inner_comm L.pol]
  simp only [Film.spin,clock_eq ht]
  ring

theorem sot_power_integral {t : ℝ} (ht : 0 ≤ t) :
    L.sotPower t =
      -(L.s*L.γ) * ∫ p, L.d p * ⟪J (F.m (t,p)) L.pol,D T F.m (t,p)⟫ ∂F.μ := by
  rw [sotPower,L2.inner_def, ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [F.coe t T (by simp),L.sot_ae t] with p hv hs
  rw [Film.p,hv,hs,real_inner_smul_left]
  simp only [Film.spin,clock_eq ht]
  ring

theorem pin_pair {t : ℝ} (ht : 0 ≤ t) (pin : Field F.μ)
    {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    ⟪pin,F.field t v hv⟫ = ∫ p, ⟪pin p,D v F.m (t,p)⟫ ∂F.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.coe t v hv] with p he
  rw [he,clock_eq ht]

/-- First-variation data at one time, with arbitrary nonadiabaticity, localized torque,
pinning and instantaneous uniform applied field. -/
structure SpatialTest (t : ℝ) (pin : Field F.μ) : Prop where
  positive : 0 < t
  inputs : ∃ (I : (Space → Vec) → ℝ) (B ref : Vec),
    L.Translation I B pin t ∧ F.AtTime B ref t

theorem tests_at {t : ℝ} {pin : Field F.μ} (H : L.SpatialTest t pin) :
    ⟪L.gradient t - pin,F.x t⟫ = 0 ∧ ⟪L.gradient t - pin,F.y t⟫ = 0 := by
  obtain ⟨_,_,_,he,hc⟩ := H.inputs
  exact L.spatial H.positive he hc

/-- Instantaneous planar balance and the tested total variation, before using
the energy chain rule. -/
theorem balance {t : ℝ} {pin : Field F.μ} (H : L.SpatialTest t pin) :
    L.s • (F.gram t).P + (L.s * gyro F.Q F.h) • eps L.u +
      (L.α * L.s) • (F.gram t).C =
      (L.β * L.s) • (F.frame t).D.act L.u + L.sotForce t - pinForce F t pin ∧
    ⟪L.gradient t,F.p t⟫ + L.α * L.s * (F.gram t).Dt + L.s * dot L.u (F.gram t).P -
      L.β * L.s * dot L.u (F.gram t).C = L.sotPower t := by
  obtain ⟨hx,hy⟩ := L.tests_at H
  have he := L.force pin H.positive
  unfold advect at he
  obtain ⟨ex',ep⟩ := (F.spin t).planar_tests _ _ _ _ _ _ _ _ _ _ _ _ he hx (by simp)
  rw [add_comm (L.u.1 • F.x t)] at he
  have ey' := ((F.spin t).planar_tests (F.y t) (F.x t) _ _ _ _ _ _ _ _ _ _ he hy (by simp)).1
  rw [(F.spin t).skew (F.y t) (F.x t), real_inner_comm (F.x t) (F.y t)] at ey'
  rw [← F.gyro_eq H.positive.le]
  simp only [inner_sub_left,inner_zero_left,add_zero] at ex' ey' ep
  simp only [Film.gram, Film.frame, Film.instant, Instant.frame, Frame.gram, Frame.g, Frame.D,
    eps, dot, Tensor.act, sotForce,pinForce,sotPower,real_inner_self_eq_norm_sq]
  constructor
  · apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
      linarith only [ex']
    · simp only [Prod.snd_add,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
      linarith only [ey']
  · linarith only [ep]

end Flow

namespace Flow
variable {F : Film} (L : Flow F)

/-- Chain rule along the time curve of the physical configuration.
No Zeeman derivative is included in the assumed first variations. -/
theorem power {t : ℝ} {pin : Field F.μ} {I U : (Space → Vec) → ℝ} {B ref : Vec}
    (ht : 0 < t) (hs : L.Translation I B pin t) (hc : F.AtTime B ref t)
    (hi : Integrable (F.work B T t) F.μ)
    (hI : HasDerivAt (internal F I)
      (∫ p, ⟪L.internalGradient B pin t p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t)
    (hU : HasDerivAt (internal F U)
      (∫ p, ⟪pin p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t) :
    HasDerivAt (fun r => internal F I r + internal F U r)
      (L.sotPower t + F.power B t - L.α * L.s * (F.gram t).Dt -
        L.s * dot L.u (F.gram t).P + L.β * L.s * dot L.u (F.gram t).C) t := by
  have he (g : Space → Vec) :
      (∫ p, ⟪g p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) = ∫ p, ⟪g p,D T F.m (t,p)⟫ ∂F.μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem F.measurable] with p hp
    rw [(F.time_derivative ht.le hp).deriv]
  have hp := (L.balance (pin := pin) (t := t) ⟨ht,I,B,ref,hs,hc⟩).2
  apply (hI.add hU).congr_deriv
  rw [he,he,← pin_pair ht.le pin (v := T) (by simp)]
  change L.test B pin t T + ⟪pin,F.p t⟫ = _
  rw [L.test_eq ht B pin (v := T) (by simp) hi,inner_sub_left]
  unfold Film.power
  unfold Film.p at hp ⊢
  linarith only [hp]

end Flow

end

/-! ## Rigid motion and principal-axis forces -/

section

namespace Film
variable (F : Film)

/-- Local rigid translation means the spin is constant on paths (t+r,z,x+r v₁,y+r v₂). -/
def Translates (t : ℝ) (v : Dynamics.Plane) : Prop :=
  ∀ p ∈ F.S, ∀ᶠ r : ℝ in 𝓝 0, F.m ((t,p) + r • (T + v.1 • X + v.2 • Y)) = F.m (t,p)

theorem rigid {t : ℝ} (ht : 0 < t) {v : Dynamics.Plane} (H : F.Translates t v) :
    F.p t = (F.frame t).rigid v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg (v.1 • F.x t + v.2 • F.y t),
    Lp.coeFn_add (v.1 • F.x t) (v.2 • F.y t),Lp.coeFn_smul v.1 (F.x t),Lp.coeFn_smul v.2 (F.y t),
    F.coe t X (by simp), F.coe t Y (by simp),F.coe t T (by simp),ae_restrict_mem F.measurable]
    with p hn ha h1 h2 hx hy hp hS
  let w := T + v.1 • X + v.2 • Y
  let l := fun r : ℝ => (t,p) + r • w
  have h0 : l 0 = (t,p) := by simp [l]
  have hl : HasDerivAt l w 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (t,p))
  have hf : DifferentiableAt ℝ F.m (l 0) := h0.symm ▸
    (F.regular ht.le (F.sub hS)).differentiableAt (by norm_num)
  have hd := (hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl).unique
    ((hasDerivAt_const (0:ℝ) (F.m (t,p))).congr_of_eventuallyEq (H p hS))
  rw [h0] at hd
  change F.p t p = (-(v.1 • F.x t + v.2 • F.y t) : Field F.μ) p
  rw [hn,Pi.neg_apply,ha,Pi.add_apply,h1,h2,Pi.smul_apply,Pi.smul_apply]
  simp only [Film.x,Film.y,Film.p,hx,hy,hp,clock_eq ht.le,D]
  rw [← add_eq_zero_iff_eq_neg, ← add_assoc]
  simpa only [w,map_add,map_smul] using hd

theorem rigid_velocity {t : ℝ} (ht : 0 < t) {v : Dynamics.Plane} (H : F.Translates t v)
    (hq : F.Q ≠ 0) : velocity F.m F.μ F.h F.Q t = v := by
  rw [← F.velocity_eq ht.le hq,gram,F.rigid ht H]
  exact (F.frame t).rigid_velocity v (by rw [F.gyro_eq ht.le]; exact gyro_ne hq F.hh)

end Film

namespace Flow
variable {F : Film} (L : Flow F)

/-- Total planar driving force divided by spin density, including both STT terms. -/
def drive (t : ℝ) (pin : Field F.μ) : Dynamics.Plane :=
  L.β • (F.frame t).D.act L.u + L.s⁻¹ • (L.sotForce t - pinForce F t pin) -
    gyro F.Q F.h • eps L.u

theorem forced {t : ℝ} {pin : Field F.μ} (hs : 0 < L.s) (H : L.SpatialTest t pin) :
    (F.gram t).P + L.α • (F.gram t).C = L.drive t pin := by
  apply (smul_right_injective (M := Dynamics.Plane) hs.ne')
  have he := (L.balance H).1
  dsimp only
  rw [drive,smul_add,smul_smul,smul_sub,smul_add,smul_smul,smul_smul,smul_smul,
    mul_inv_cancel₀ hs.ne',one_smul,mul_comm L.s L.α,mul_comm L.s L.β]
  rw [← add_sub_assoc]
  calc
    _ = L.s • (F.gram t).P + (L.s*gyro F.Q F.h) • eps L.u +
      (L.α * L.s) • (F.gram t).C - (L.s*gyro F.Q F.h) • eps L.u := by abel
    _ = _ := by rw [he]

theorem rigid_force {t : ℝ} {pin : Field F.μ} (hs : 0 < L.s) (H : L.SpatialTest t pin)
    {v : Dynamics.Plane} (hv : F.Translates t v) :
    Skyrmion.Force (F.frame t).D L.α (gyro F.Q F.h) v (L.drive t pin) := by
  rw [← F.gyro_eq H.positive.le,← Frame.rigid_force_iff,← F.rigid H.positive hv]
  exact L.forced hs H

theorem neutral_drift {t : ℝ} {pin : Field F.μ} (hs : 0 < L.s) (H : L.SpatialTest t pin)
    {v : Dynamics.Plane} (hv : F.Translates t v) (hq : F.Q = 0)
    (hD : (F.frame t).D.Pos) (hd : (F.frame t).D.xy = 0) (hα : 0 < L.α) :
    let f := L.drive t pin
    let D := (F.frame t).D
    (F.gram t).P = 0 ∧ v = (f.1 / (L.α * D.xx), f.2 / (L.α * D.yy)) ∧
      (cross f v ≠ 0 ↔ D.xx ≠ D.yy ∧ f.1 ≠ 0 ∧ f.2 ≠ 0) := by
  have hg : gyro F.Q F.h = 0 := by simp [gyro,hq]
  have he := L.rigid_force hs H hv
  rw [hg] at he
  refine ⟨?_, Skyrmion.neutral_drift hD hd hα he⟩
  rw [Film.gram,F.rigid H.positive hv,Frame.gram_rigid]
  simp [F.gyro_eq H.positive.le,hg]

/-- Two rigid motions, possibly on different measure spaces, with equal charge,
thickness, damping and dissipation tensor. The applied forces are in principal axes. -/
theorem hall {G : Film} (K : Flow G) {t r : ℝ} {pin : Field F.μ} {pin' : Field G.μ}
    (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest t pin) (H' : K.SpatialTest r pin') {v w : Dynamics.Plane}
    (hv : F.Translates t v) (hw : G.Translates r w)
    (hq : F.Q ≠ 0) (hQ : G.Q = F.Q) (hh : G.h = F.h)
    (hD : (G.frame r).D = (F.frame t).D) (hd : (F.frame t).D.xy = 0)
    {f₁ f₂ : ℝ} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h₁ : L.drive t pin = (f₁,0)) (h₂ : K.drive r pin' = (0,f₂)) :
    hallMean v w = 4 * Real.pi * |F.Q| * F.h / (L.α * Real.sqrt (F.frame t).D.det) ∧
    hallMean v w ≤ 1 / L.α ∧
    (hallMean v w = 1 / L.α ↔ (F.frame t).D.det = (gyro F.Q F.h)^2) := by
  have hv' := L.rigid_force hs H hv
  have hw' := K.rigid_force hs' H' hw
  rw [h₁,← F.gyro_eq H.positive.le] at hv'
  rw [h₂,hD,hQ,hh,ha,← F.gyro_eq H.positive.le] at hw'
  exact ((F.frame t).psd (F.p t)).hall hα F.hh hq (F.gyro_eq H.positive.le) hd hf₁ hf₂ hv' hw'

end Flow

namespace Flow
variable {F : Film} (L : Flow F)

/-- For zero STT only the spin-orbit and pinning contributions remain in the drive. -/
theorem zero_stt (h : L.u = 0) (t : ℝ) (pin : Field F.μ) :
    L.drive t pin = L.s⁻¹ • (L.sotForce t - pinForce F t pin) := by
  ext <;> simp [drive,h,Tensor.act,eps]

theorem neutral_axes {G : Film} (K : Flow G) {t r : ℝ} {pin : Field F.μ} {pin' : Field G.μ}
    (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest t pin) (H' : K.SpatialTest r pin') {v w : Dynamics.Plane}
    (hv : F.Translates t v) (hw : G.Translates r w)
    (hq : F.Q = 0) (hQ : G.Q = 0) (hp : (F.frame t).D.Pos)
    (hD : (G.frame r).D = (F.frame t).D) (hd : (F.frame t).D.xy = 0)
    {f₁ f₂ : ℝ} (h₁ : L.drive t pin = (f₁,0)) (h₂ : K.drive r pin' = (0,f₂)) :
    firstAngle v = 0 ∧ secondAngle w = 0 := by
  have hv' := L.rigid_force hs H hv
  have hw' := K.rigid_force hs' H' hw
  rw [h₁,show gyro F.Q F.h = 0 by simp [gyro,hq]] at hv'
  rw [h₂,hD,ha,show gyro G.Q G.h = 0 by simp [gyro,hQ]] at hw'
  exact neutral_angles hp hd hα hv' hw'

end Flow

end

end Bridge

end MicromagneticDynamicsLaw.Dynamics
