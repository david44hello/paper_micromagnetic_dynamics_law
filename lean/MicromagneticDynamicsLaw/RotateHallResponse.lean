-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.RotateHallSlice

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.RotateHall

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics hiding Plane Spin
open Dynamics.Bridge Skyrmion

/-- Instantaneous Gilbert equation for the derivatives of the smooth map.
The SOT profile is spatially weighted. There is no time continuation
requirement on the field or the equation. -/
structure Response (F : Slice) where
  s : ℝ
  γ : ℝ
  α : ℝ
  β : ℝ
  u : Dynamics.Plane
  pol : Vec
  d : Space → ℝ
  hd : MemLp d 2 F.μ
  H : Space → Vec
  equation : ∀ᵐ p ∂F.μ,
    Gilbert (F.m (F.t,p)) (D T F.m (F.t,p))
      (u.1 • D X F.m (F.t,p) + u.2 • D Y F.m (F.t,p)) (H p) pol α β γ (d p)

namespace Response
variable {F : Slice} (L : Response F)

def advect := L.u.1 • F.x + L.u.2 • F.y

theorem advect_ae :
    ∀ᵐ p ∂F.μ, L.advect p = L.u.1 • D X F.m (F.t,p) + L.u.2 • D Y F.m (F.t,p) := by
  filter_upwards [Lp.coeFn_add (L.u.1 • F.x) (L.u.2 • F.y), Lp.coeFn_smul L.u.1 F.x,
    Lp.coeFn_smul L.u.2 F.y, F.coe X (by simp), F.coe Y (by simp)] with p h h1 h2 hx hy
  simp only [advect,h,Pi.add_apply,h1,h2,Pi.smul_apply,Slice.x,Slice.y,hx,hy]

theorem advect_tangent : F.spin.Tangent L.advect := by
  filter_upwards [Lp.coeFn_add (L.u.1 • F.x) (L.u.2 • F.y), Lp.coeFn_smul L.u.1 F.x,
    Lp.coeFn_smul L.u.2 F.y, F.tangent_field X (by simp), F.tangent_field Y (by simp)]
    with p h h1 h2 hx hy
  rw [advect,h,Pi.add_apply,h1,h2,Pi.smul_apply,Pi.smul_apply,inner_add_right,
    real_inner_smul_right,real_inner_smul_right]
  change ⟪_,F.x p⟫ = 0 at hx
  change ⟪_,F.y p⟫ = 0 at hy
  rw [hx,hy,mul_zero,mul_zero,add_zero]

theorem weighted_mem : MemLp (fun p => L.d p • L.pol) 2 F.μ := by
  have h := L.hd.norm.mul_const ‖L.pol‖
  refine h.of_le (L.hd.aestronglyMeasurable.smul aestronglyMeasurable_const) ?_
  filter_upwards with p
  rw [norm_smul,norm_mul, norm_norm,norm_norm]

def weighted : Field F.μ := L.weighted_mem.toLp _
def sot := (L.s * L.γ) • F.spin.turn L.weighted

theorem sot_ae :
    ∀ᵐ p ∂F.μ, L.sot p = (L.s * (L.γ * L.d p)) • J (F.spin.m p) L.pol := by
  have hw : ∀ᵐ p ∂F.μ, L.weighted p = L.d p • L.pol := L.weighted_mem.coeFn_toLp
  filter_upwards [hw, F.spin.turn_ae L.weighted,
    Lp.coeFn_smul (L.s * L.γ) (F.spin.turn L.weighted)] with p h h1 h2
  rw [sot,h2,Pi.smul_apply,h1,h,map_smul,smul_smul,mul_assoc]

theorem sot_zero (h : L.d = 0) : L.sot = 0 := by
  apply Lp.ext
  have he : ∀ᵐ p ∂F.μ, (0 : Field F.μ) p = 0 := Lp.coeFn_zero _ _ _
  filter_upwards [L.sot_ae, he] with p hp hz
  exact (show L.sot p = 0 by simp [hp,h]).trans hz.symm

/-- The Gilbert force form supplies an L² representative of the total variation.
No square integrability of the unprojected effective field is needed. -/
def total : Field F.μ :=
  -(L.s • (F.spin.turn F.p + L.α • F.p +
    (F.spin.turn L.advect + L.β • L.advect))) - L.sot

def effectiveVariation (p : Space) : Vec :=
  -(L.s*L.γ) • MicromagneticDynamicsLaw.tangent (F.m (F.t,p)) (L.H p)

theorem total_ae :
    ∀ᵐ p ∂F.μ, L.total p = L.effectiveVariation p := by
  let q := F.spin
  let v := F.p
  let a := L.advect
  let l := q.turn v + L.α • v
  let r := q.turn a + L.β • a
  filter_upwards [Lp.coeFn_sub (-(L.s • (l+r))) L.sot, Lp.coeFn_neg (L.s • (l+r)),
    Lp.coeFn_smul L.s (l+r), Lp.coeFn_add l r, Lp.coeFn_add (q.turn v) (L.α • v),
    Lp.coeFn_add (q.turn a) (L.β • a), Lp.coeFn_smul L.α v, Lp.coeFn_smul L.β a,
    q.turn_ae v,q.turn_ae a,L.sot_ae,L.advect_ae,F.coe T (by simp),
    L.equation,q.unit,F.tangent_field T (by simp),L.advect_tangent]
    with p e1 e2 e3 e4 e5 e6 e7 e8 ev ea hj ha hv hg hu ht' ha'
  have heq : Gilbert (q.m p) (v p) (a p) (L.H p) L.pol L.α L.β L.γ (L.d p) := by
    change Gilbert (F.m (F.t,p)) (F.field T _ p) (L.advect p) _ _ _ _ _ _
    rw [hv,ha]
    exact hg
  have h := force_form _ _ _ _ _ _ _ _ _ hu ht' ha' heq
  change (-(L.s • (l+r)) - L.sot : Field F.μ) p = _
  change l p = _ at e5
  change r p = _ at e6
  rw [e1,Pi.sub_apply,e2,Pi.neg_apply,e3,Pi.smul_apply,e4,Pi.add_apply,e5,e6,
    Pi.add_apply,Pi.add_apply,e7,e8,Pi.smul_apply,Pi.smul_apply,ev,ea,hj]
  change -(L.s • (J (q.m p) (v p) + L.α • v p + (J (q.m p) (a p) + L.β • a p))) - _ = _
  change J (q.m p) (v p) + L.α • v p + (J (q.m p) (a p) + L.β • a p) = _ at h
  rw [h,smul_sub,smul_smul,smul_smul,neg_sub,sub_right_comm,sub_self,zero_sub]
  simp [effectiveVariation,q,Slice.spin]


theorem force (pin : Field F.μ) :
    F.spin.Force F.p L.advect (L.total - pin) pin 0 L.sot L.α L.β L.s := by
  rw [MicromagneticDynamicsLaw.Spin.Force, total]
  abel

/-- Tangent variation after subtracting pinning and removing the applied Zeeman term. -/
def internalGradient (B : Vec) (pin : Field F.μ) (p : Space) :=
  L.effectiveVariation p - pin p + MicromagneticDynamicsLaw.tangent (F.m (F.t,p)) B

def test (B : Vec) (pin : Field F.μ) (v : Event) :=
  ∫ p, ⟪L.internalGradient B pin p,D v F.m (F.t,p)⟫ ∂F.μ

theorem test_eq (B : Vec) (pin : Field F.μ)
    {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) (hi : Integrable (F.work B v) F.μ) :
    L.test B pin v =
      ⟪L.total - pin, F.field v hv⟫ + ∫ p, F.work B v p ∂F.μ := by
  rw [L2.inner_def, ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) hi]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (L.total) pin, L.total_ae, F.coe v hv,
    ae_restrict_mem F.measurable] with p hs he hd hp
  rw [hs, Pi.sub_apply,he,hd,internalGradient,inner_add_left,
    tangent_pair _ _ _ (F.tangent (F.sub hp) v)]
  rfl

/-- Translation invariance and the physical first variation are tested on the actual
curves r ↦ m(t,z,x+r v₁,y+r v₂). No L² force test is assumed. -/
structure Translation (I : (Space → Vec) → ℝ) (B : Vec) (pin : Field F.μ) : Prop where
  invariant : ∀ v r, I (shift F.m F.t v r) = I (fun p => F.m (F.t,p))
  first : ∀ v, v ∈ ({ex,ey} : Set Dynamics.Plane) →
    HasDerivAt (fun r => I (shift F.m F.t v r))
      (∫ p, ⟪L.internalGradient B pin p, deriv (fun r => shift F.m F.t v r p) 0⟫ ∂F.μ) 0

theorem test_zero {B : Vec} {pin : Field F.μ}
    {I : (Space → Vec) → ℝ} (h : L.Translation I B pin)
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    L.test B pin (axis v) = 0 := by
  have he := (h.first v hv).unique ((hasDerivAt_const (0:ℝ) (I (fun p => F.m (F.t,p)))).congr_of_eventuallyEq
      (Eventually.of_forall (h.invariant v)))
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [(F.shift_derivative v (F.sub hp)).deriv]

theorem spatial {B ref : Vec} {pin : Field F.μ}
    {I : (Space → Vec) → ℝ} (h : L.Translation I B pin) (c : F.Control B ref) :
    ⟪L.total - pin,F.x⟫ = 0 ∧ ⟪L.total - pin,F.y⟫ = 0 := by
  have hX : L.test B pin X = 0 := L.test_zero h (v := ex) (by simp)
  have hY : L.test B pin Y = 0 := L.test_zero h (v := ey) (by simp)
  obtain ⟨hx,hy⟩ := F.field_cancellation c
  rw [L.test_eq B pin (v := X) (by simp) c.dx, hx,add_zero] at hX
  rw [L.test_eq B pin (v := Y) (by simp) c.dy, hy,add_zero] at hY
  exact ⟨hX,hY⟩

/-- Invariance and the shift variation, with spatial uniform-field control. -/
def SpatialTest (pin : Field F.μ) : Prop :=
  ∃ (I : (Space → Vec) → ℝ) (B ref : Vec), L.Translation I B pin ∧ F.Control B ref

def pinForce (F : Slice) (pin : Field F.μ) : Plane := (-⟪pin,F.x⟫, -⟪pin,F.y⟫)

def sotForce : Plane := (⟪L.sot,F.x⟫, ⟪L.sot,F.y⟫)

def sotPower := -⟪L.sot,F.p⟫

/-- Instantaneous planar balance and the tested total variation, before using
the energy chain rule. -/
theorem balance {pin : Field F.μ} (H : L.SpatialTest pin) :
    L.s • F.gram.P + (L.s * gyro F.Q F.h) • eps L.u +
      (L.α * L.s) • F.gram.C =
      (L.β * L.s) • F.frame.D.act L.u + L.sotForce - pinForce F pin ∧
    ⟪L.total,F.p⟫ + L.α * L.s * F.gram.Dt + L.s * dot L.u F.gram.P -
      L.β * L.s * dot L.u F.gram.C = L.sotPower := by
  obtain ⟨_, _, _, h, c⟩ := H
  obtain ⟨hx,hy⟩ := L.spatial h c
  have he := L.force pin
  unfold advect at he
  obtain ⟨ex',ep⟩ := F.spin.planar_tests _ _ _ _ _ _ _ _ _ _ _ _ he hx (by simp)
  rw [add_comm (L.u.1 • F.x)] at he
  have ey' := (F.spin.planar_tests F.y F.x _ _ _ _ _ _ _ _ _ _ he hy (by simp)).1
  rw [F.spin.skew F.y F.x, real_inner_comm F.x F.y] at ey'
  rw [← F.gyro_eq]
  simp only [inner_sub_left,inner_zero_left,add_zero] at ex' ey' ep
  simp only [Slice.gram, Slice.frame, Slice.instant, Instant.frame, Frame.gram, Frame.g, Frame.D,
    eps, dot, Tensor.act, sotForce,pinForce,sotPower,real_inner_self_eq_norm_sq]
  constructor
  · apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
      linarith only [ex']
    · simp only [Prod.snd_add,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
      linarith only [ey']
  · linarith only [ep]

/-- Total planar driving force divided by spin density, including both STT terms. -/
def drive (pin : Field F.μ) : Dynamics.Plane :=
  L.β • F.frame.D.act L.u + L.s⁻¹ • (L.sotForce - pinForce F pin) -
    gyro F.Q F.h • eps L.u

theorem forced {pin : Field F.μ} (hs : 0 < L.s) (H : L.SpatialTest pin) :
    F.gram.P + L.α • F.gram.C = L.drive pin := by
  apply (smul_right_injective (M := Dynamics.Plane) hs.ne')
  have he := (L.balance H).1
  dsimp only
  rw [drive,smul_add,smul_smul,smul_sub,smul_add,smul_smul,smul_smul,smul_smul,
    mul_inv_cancel₀ hs.ne',one_smul,mul_comm L.s L.α,mul_comm L.s L.β]
  rw [← add_sub_assoc]
  calc
    _ = L.s • F.gram.P + (L.s*gyro F.Q F.h) • eps L.u +
      (L.α * L.s) • F.gram.C - (L.s*gyro F.Q F.h) • eps L.u := by abel
    _ = _ := by rw [he]

theorem rigid_force {pin : Field F.μ} (hs : 0 < L.s) (H : L.SpatialTest pin)
    {v : Dynamics.Plane} (hv : F.Rigid v) :
    Skyrmion.Force F.frame.D L.α (gyro F.Q F.h) v (L.drive pin) := by
  rw [← F.gyro_eq,← Frame.rigid_force_iff,← F.rigid hv]
  exact L.forced hs H


/-- A zero deformation correlation suffices to close the force equation at
the unfolded guiding velocity when the texture is charged. -/
theorem guiding_force {pin : Field F.μ} (hs : 0 < L.s) (H : L.SpatialTest pin)
    (hQ : F.Q ≠ 0) (hc : F.gram.C = F.frame.D.act F.guiding) :
    Force F.frame.D L.α (gyro F.Q F.h) F.guiding (L.drive pin) := by
  have e := L.forced hs H
  have hf : F.gram.P = -F.frame.g • eps F.guiding := F.flux hQ
  rw [hc, hf, F.gyro_eq, neg_smul, add_comm, ← sub_eq_add_neg] at e
  exact e

end Response

end MicromagneticDynamicsLaw.RotateHall
