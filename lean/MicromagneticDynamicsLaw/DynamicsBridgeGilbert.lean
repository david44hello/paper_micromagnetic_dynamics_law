-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Dynamics
public import MicromagneticDynamicsLaw.Planar
public import MicromagneticDynamicsLaw.Skyrmion
public import MicromagneticDynamicsLaw.DynamicsBridgeZeeman

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

namespace Bridge
open Skyrmion

/-! ## From the pointwise Gilbert equation to a tangent variation -/

section

/-- Pointwise Gilbert dynamics. The effective field includes applied and pinning fields.
The damping-like amplitude is spatially localized. -/
structure Flow (F : Film) where
  s : ℝ
  γ : ℝ
  α : ℝ
  β : ℝ
  u : Dynamics.Plane
  pol : Vec
  d : Space → ℝ
  hd : MemLp d 2 F.μ
  H : Event → Vec
  equation : ∀ t : ℝ, 0 < t → ∀ᵐ p ∂F.μ,
    Gilbert (F.m (t,p)) (D T F.m (t,p))
      (u.1 • D X F.m (t,p) + u.2 • D Y F.m (t,p)) (H (t,p)) pol α β γ (d p)

namespace Flow
variable {F : Film} (L : Flow F)

def advect (t : ℝ) := L.u.1 • F.x t + L.u.2 • F.y t

theorem advect_ae {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ p ∂F.μ, L.advect t p = L.u.1 • D X F.m (t,p) + L.u.2 • D Y F.m (t,p) := by
  filter_upwards [Lp.coeFn_add (L.u.1 • F.x t) (L.u.2 • F.y t), Lp.coeFn_smul L.u.1 (F.x t),
    Lp.coeFn_smul L.u.2 (F.y t), F.coe t X (by simp), F.coe t Y (by simp)] with p h h1 h2 hx hy
  simp only [advect,h,Pi.add_apply,h1,h2,Pi.smul_apply,Film.x,Film.y,hx,hy,clock_eq ht]

theorem advect_tangent (t : ℝ) : (F.spin t).Tangent (L.advect t) := by
  filter_upwards [Lp.coeFn_add (L.u.1 • F.x t) (L.u.2 • F.y t), Lp.coeFn_smul L.u.1 (F.x t),
    Lp.coeFn_smul L.u.2 (F.y t), F.tangent_field t X (by simp), F.tangent_field t Y (by simp)]
    with p h h1 h2 hx hy
  rw [advect,h,Pi.add_apply,h1,h2,Pi.smul_apply,Pi.smul_apply,inner_add_right,
    real_inner_smul_right,real_inner_smul_right]
  change ⟪_,F.x t p⟫ = 0 at hx
  change ⟪_,F.y t p⟫ = 0 at hy
  rw [hx,hy,mul_zero,mul_zero,add_zero]

theorem weighted_mem : MemLp (fun p => L.d p • L.pol) 2 F.μ := by
  have h := L.hd.norm.mul_const ‖L.pol‖
  refine h.of_le (L.hd.aestronglyMeasurable.smul aestronglyMeasurable_const) ?_
  filter_upwards with p
  rw [norm_smul,norm_mul, norm_norm,norm_norm]

def weighted : Field F.μ := L.weighted_mem.toLp _
def sot (t : ℝ) := (L.s * L.γ) • (F.spin t).turn L.weighted

theorem sot_ae (t : ℝ) :
    ∀ᵐ p ∂F.μ, L.sot t p = (L.s * (L.γ * L.d p)) • J ((F.spin t).m p) L.pol := by
  have hw : ∀ᵐ p ∂F.μ, L.weighted p = L.d p • L.pol := L.weighted_mem.coeFn_toLp
  filter_upwards [hw, (F.spin t).turn_ae L.weighted,
    Lp.coeFn_smul (L.s * L.γ) ((F.spin t).turn L.weighted)] with p h h1 h2
  rw [sot,h2,Pi.smul_apply,h1,h,map_smul,smul_smul,mul_assoc]

theorem sot_zero (h : L.d = 0) (t : ℝ) : L.sot t = 0 := by
  apply Lp.ext
  have he : ∀ᵐ p ∂F.μ, (0 : Field F.μ) p = 0 := Lp.coeFn_zero _ _ _
  filter_upwards [L.sot_ae t, he] with p hp hz
  exact (show L.sot t p = 0 by simp [hp,h]).trans hz.symm

/-- The Gilbert force form supplies an L² representative of the total variation.
No square integrability of the unprojected effective field is needed. -/
def total (t : ℝ) : Field F.μ :=
  -(L.s • ((F.spin t).turn (F.p t) + L.α • F.p t +
    ((F.spin t).turn (L.advect t) + L.β • L.advect t))) - L.sot t

def effectiveVariation (t : ℝ) (p : Space) : Vec :=
  -(L.s*L.γ) • MicromagneticDynamicsLaw.tangent (F.m (t,p)) (L.H (t,p))

theorem total_ae {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂F.μ, L.total t p = L.effectiveVariation t p := by
  let q := F.spin t
  let v := F.p t
  let a := L.advect t
  let l := q.turn v + L.α • v
  let r := q.turn a + L.β • a
  filter_upwards [Lp.coeFn_sub (-(L.s • (l+r))) (L.sot t), Lp.coeFn_neg (L.s • (l+r)),
    Lp.coeFn_smul L.s (l+r), Lp.coeFn_add l r, Lp.coeFn_add (q.turn v) (L.α • v),
    Lp.coeFn_add (q.turn a) (L.β • a), Lp.coeFn_smul L.α v, Lp.coeFn_smul L.β a,
    q.turn_ae v,q.turn_ae a,L.sot_ae t,L.advect_ae ht.le,F.coe t T (by simp),
    L.equation t ht,q.unit,F.tangent_field t T (by simp),L.advect_tangent t]
    with p e1 e2 e3 e4 e5 e6 e7 e8 ev ea hj ha hv hg hu ht' ha'
  have heq : Gilbert (q.m p) (v p) (a p) (L.H (t,p)) L.pol L.α L.β L.γ (L.d p) := by
    change Gilbert (F.m (clock t,p)) (F.field t T _ p) (L.advect t p) _ _ _ _ _ _
    rw [hv,ha,clock_eq ht.le]
    exact hg
  have h := force_form _ _ _ _ _ _ _ _ _ hu ht' ha' heq
  change (-(L.s • (l+r)) - L.sot t : Field F.μ) p = _
  change l p = _ at e5
  change r p = _ at e6
  rw [e1,Pi.sub_apply,e2,Pi.neg_apply,e3,Pi.smul_apply,e4,Pi.add_apply,e5,e6,
    Pi.add_apply,Pi.add_apply,e7,e8,Pi.smul_apply,Pi.smul_apply,ev,ea,hj]
  change -(L.s • (J (q.m p) (v p) + L.α • v p + (J (q.m p) (a p) + L.β • a p))) - _ = _
  change J (q.m p) (v p) + L.α • v p + (J (q.m p) (a p) + L.β • a p) = _ at h
  rw [h,smul_sub,smul_smul,smul_smul,neg_sub,sub_right_comm,sub_self,zero_sub]
  simp [effectiveVariation,q,Film.spin,clock_eq ht.le]

theorem effective_mem {t : ℝ} (ht : 0 < t) : MemLp (L.effectiveVariation t) 2 F.μ :=
  (Lp.memLp (L.total t)).ae_eq (L.total_ae ht)

def gradient (t : ℝ) : Field F.μ :=
  if ht : 0 < t then (L.effective_mem ht).toLp _ else 0

theorem gradient_ae {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂F.μ, L.gradient t p = L.effectiveVariation t p := by
  rw [gradient,dite_eq_left ht]
  exact (L.effective_mem ht).coeFn_toLp

theorem gradient_eq {t : ℝ} (ht : 0 < t) : L.gradient t = L.total t :=
  by
    apply Lp.ext
    filter_upwards [L.gradient_ae ht,L.total_ae ht] with p hg he using hg.trans he.symm

def instant (t : ℝ) := F.instant t (L.gradient t)

theorem force (pin : Field F.μ) {t : ℝ} (ht : 0 < t) :
    (F.spin t).Force (F.p t) (L.advect t) (L.gradient t - pin) pin 0 (L.sot t)
      L.α L.β L.s := by
  rw [MicromagneticDynamicsLaw.Spin.Force,L.gradient_eq ht,total]
  abel

theorem current (hβ : L.β = 0) (hd : L.d = 0) {t : ℝ} (ht : 0 < t) :
    (L.instant t).current L.α L.s L.u := by
  change L.s • ((F.spin t).turn (F.p t) + L.α • F.p t +
    ((F.spin t).turn (L.advect t) + (0:ℝ) • L.advect t)) = -L.gradient t - 0 + 0 - 0
  simpa only [MicromagneticDynamicsLaw.Spin.Force,sub_zero,hβ,L.sot_zero hd] using L.force 0 ht

end Flow

end

/-! ## First variations on spatial orbits -/

section

namespace Flow
variable {F : Film} (L : Flow F)

/-- Tangent variation after subtracting pinning and removing the applied Zeeman term. -/
def internalGradient (B : Vec) (pin : Field F.μ) (t : ℝ) (p : Space) :=
  L.effectiveVariation t p - pin p + MicromagneticDynamicsLaw.tangent (F.m (t,p)) B

def test (B : Vec) (pin : Field F.μ) (t : ℝ) (v : Event) :=
  ∫ p, ⟪L.internalGradient B pin t p,D v F.m (t,p)⟫ ∂F.μ

theorem test_eq {t : ℝ} (ht : 0 < t) (B : Vec) (pin : Field F.μ)
    {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) (hi : Integrable (F.work B v t) F.μ) :
    L.test B pin t v =
      ⟪L.gradient t - pin, F.field t v hv⟫ + ∫ p, F.work B v t p ∂F.μ := by
  rw [L2.inner_def, ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) hi]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (L.gradient t) pin, L.gradient_ae ht, F.coe t v hv,
    ae_restrict_mem F.measurable] with p hs he hd hp
  rw [hs, Pi.sub_apply,he,hd,clock_eq ht.le,internalGradient,inner_add_left,
    tangent_pair _ _ _ (F.tangent ht.le (F.sub hp) v)]
  rfl

/-- Translation invariance and the physical first variation are tested on the actual
curves r ↦ m(t,z,x+r v₁,y+r v₂). No L² force test is assumed. -/
structure Translation (I : (Space → Vec) → ℝ) (B : Vec) (pin : Field F.μ) (t : ℝ) : Prop where
  invariant : ∀ v r, I (shift F.m t v r) = I (fun p => F.m (t,p))
  first : ∀ v, v ∈ ({ex,ey} : Set Dynamics.Plane) →
    HasDerivAt (fun r => I (shift F.m t v r))
      (∫ p, ⟪L.internalGradient B pin t p, deriv (fun r => shift F.m t v r p) 0⟫ ∂F.μ) 0

theorem test_zero {t : ℝ} (ht : 0 < t) {B : Vec} {pin : Field F.μ}
    {I : (Space → Vec) → ℝ} (h : L.Translation I B pin t)
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    L.test B pin t (axis v) = 0 := by
  have he := (h.first v hv).unique ((hasDerivAt_const (0:ℝ) (I (fun p => F.m (t,p)))).congr_of_eventuallyEq
      (Eventually.of_forall (h.invariant v)))
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [(F.shift_derivative ht.le v (F.sub hp)).deriv]

theorem spatial {t : ℝ} (ht : 0 < t) {B ref : Vec} {pin : Field F.μ}
    {I : (Space → Vec) → ℝ} (h : L.Translation I B pin t) (c : F.AtTime B ref t) :
    ⟪L.gradient t - pin,F.x t⟫ = 0 ∧ ⟪L.gradient t - pin,F.y t⟫ = 0 := by
  have hX : L.test B pin t X = 0 := L.test_zero ht h (v := ex) (by simp)
  have hY : L.test B pin t Y = 0 := L.test_zero ht h (v := ey) (by simp)
  obtain ⟨hx,hy⟩ := F.field_cancellation c ht.le
  rw [L.test_eq ht B pin (v := X) (by simp) c.dx, hx,add_zero] at hX
  rw [L.test_eq ht B pin (v := Y) (by simp) c.dy, hy,add_zero] at hY
  exact ⟨hX,hY⟩

end Flow

end

/-! ## Unpinned dynamics and the total energy chain rule -/

section

/-- From a statement on each finite time interval to one exceptional null set. -/
theorem ae_positive {P : ℝ → Prop}
    (h : ∀ r : ℝ, 0 < r → ∀ᵐ t ∂volume.restrict (Icc 0 r), P t) :
    ∀ᵐ t, 0 < t → P t := by
  have hh (n : ℕ) : ∀ᵐ t, t ∈ Icc 0 ((n:ℝ)+1) → P t :=
    (ae_restrict_iff' measurableSet_Icc).mp (h _ (by positivity))
  filter_upwards [ae_all_iff.mpr hh] with t ht h0
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨h0.le,by linarith⟩

/-- A differentiable internal energy with integrable derivative is absolutely continuous.
Only continuity is needed at the initial endpoint. -/
theorem ac_energy {I : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h0 : ContinuousAt I 0)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ I t)
    (hi : IntegrableOn (deriv I) (Ioc 0 r)) : AbsolutelyContinuousOnInterval I 0 r := by
  have hc : ContinuousOn I (Icc 0 r) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · exact h ▸ h0.continuousWithinAt
    · exact (hd _ h).continuousAt.continuousWithinAt
  apply Motion.ac (V := deriv I)
  refine ⟨hr.le,(intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr hi,?_⟩
  intro s t hs hst ht
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hc.mono (Icc_subset_Icc hs ht)) (fun x hx => (hd x (hs.trans_lt hx.1)).hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (hi.mono_set (Ioc_subset_Ioc hs ht)))

namespace Flow
variable {F : Film} (L : Flow F)

def internal (F : Film) (I : (Space → Vec) → ℝ) (t : ℝ) := I (fun p => F.m (t,p))

def energy (F : Film) (I : (Space → Vec) → ℝ) (B ref : Vec) (t : ℝ) :=
  internal F I t + F.zeeman B ref t

/-- Along the solution use the first variation where its pairing is integrable.
For time regularity one can use classical differentiability, or the AC energy chain rule. -/
structure Adiabatic (I : (Space → Vec) → ℝ) (B ref : Vec) : Prop where
  spin : 0 < L.s
  beta : L.β = 0
  dl : L.d = 0
  field : F.Control B ref
  shifts : ∀ t, 0 < t → L.Translation I B 0 t
  regular : (ContinuousAt (internal F I) 0 ∧
    ∀ t, 0 < t → DifferentiableAt ℝ (internal F I) t) ∨
    (∀ r, 0 < r → AbsolutelyContinuousOnInterval (internal F I) 0 r)
  variation : ∀ᵐ t, 0 < t → Integrable (F.work B T t) F.μ →
    HasDerivAt (internal F I)
      (∫ p, ⟪L.internalGradient B 0 t p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t

namespace Adiabatic
variable {L} {I : (Space → Vec) → ℝ} {B ref : Vec}

theorem tests (H : L.Adiabatic I B ref) {t : ℝ} (ht : 0 < t) :
    ⟪L.gradient t,F.x t⟫ = 0 ∧ ⟪L.gradient t,F.y t⟫ = 0 := by
  simpa only [sub_zero] using L.spatial ht (H.shifts t ht) (H.field.atTime ht.le)

theorem internal_ae (H : L.Adiabatic I B ref) :
    ∀ᵐ t, 0 < t → HasDerivAt (internal F I)
      (⟪L.gradient t,F.p t⟫ + F.power B t) t := by
  have he : ∀ᵐ t, 0 < t → Integrable (F.work B T t) F.μ :=
    ae_positive fun r hr => (H.field.time r hr).prod_right_ae
  filter_upwards [H.variation,he] with t hv hi ht
  have heq : (∫ p, ⟪L.internalGradient B 0 t p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ)
      = L.test B 0 t T := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem F.measurable] with p hp
    rw [(F.time_derivative ht.le hp).deriv]
  have hd := hv ht (hi ht)
  rw [heq,L.test_eq ht B 0 (v := T) (by simp) (hi ht),sub_zero] at hd
  exact hd

theorem total_ae (H : L.Adiabatic I B ref) :
    ∀ᵐ t, 0 < t → HasDerivAt (energy F I B ref) ⟪L.gradient t,F.p t⟫ t := by
  have hz : ∀ᵐ t, 0 < t → HasDerivAt (F.zeeman B ref) (-F.power B t) t :=
    ae_positive fun r hr =>
      (F.zeeman_motion B ref hr H.field.projection (H.field.time r hr)).ae_derivative
  filter_upwards [H.internal_ae,hz] with t hi he ht
  have hd := (hi ht).add (he ht)
  rw [add_neg_cancel_right] at hd
  exact hd

theorem internal_ac (H : L.Adiabatic I B ref) {r : ℝ} (hr : 0 < r) :
    AbsolutelyContinuousOnInterval (internal F I) 0 r := by
  rcases H.regular with ⟨h0,hd⟩|hac
  · have hw : Gram.WindowIntegrable F.gram r := (F.square r hr).window
    have hP : IntegrableOn (F.power B) (Ioc 0 r) :=
      (H.field.time r hr).integral_prod_left.mono_measure
        (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
    have hi := ((hw.dt.const_mul L.α).add
      ((hw.px.const_mul L.u.1).add (hw.py.const_mul L.u.2))).const_mul L.s
    apply ac_energy hr h0 hd
    apply (hi.neg.add hP).congr
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [H.internal_ae] with t ht hmem
    have p := ((L.instant t).tested L.α L.s L.u H.spin (L.current H.beta H.dl hmem.1)
      (H.tests hmem.1).1 (H.tests hmem.1).2).2
    rw [(ht hmem.1).deriv]
    exact congrArg (· + F.power B t) (eq_neg_of_add_eq_zero_left p).symm
  · exact hac r hr

/-- The finite-window translation and total power laws now have no balance premises. -/
theorem pure (H : L.Adiabatic I B ref) :
    Gram.PureDrive F.gram (energy F I B ref) L.α L.s L.u :=
  driven_windows L.instant _ _ _ _ H.spin (fun _ ht => L.current H.beta H.dl ht)
    (fun _ ht => H.tests ht)
    (fun r hr => (H.internal_ac hr).add
      (F.zeeman_motion B ref hr H.field.projection (H.field.time r hr)).ac) H.total_ae

end Adiabatic
end Flow

end

end Bridge

end MicromagneticDynamicsLaw.Dynamics
