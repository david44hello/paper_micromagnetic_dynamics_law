-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.RotateHallResponse

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.RotateHall

open Skyrmion
open Dynamics.Bridge

/-- Rescaling either drive by a positive spin density preserves the signed
angles, the forward sign and all of the Hall conclusions. -/
theorem HallLaw.rescale {D : Tensor} {α Q h d₁ d₂ a b : ℝ} {f k v w : Plane}
    (hl : HallLaw D α Q h d₁ d₂ f k v w) (ha : 0 < a) (hb : 0 < b) :
    HallLaw D α Q h d₁ d₂ (a • f) (b • k) v w := by
  have ed (c : ℝ) (x y : Plane) : dot (c • x) y = c * dot x y := by
    simp [dot, smul_eq_mul]
    ring
  have ea (c : ℝ) (hc : 0 < c) (x y : Plane) : angle (c • x) y = angle x y := by
    have ec : cross (c • x) y = c * cross x y := by
      simp [cross, smul_eq_mul]
      ring
    rw [angle, ec, ed, mul_div_mul_left _ _ hc.ne']
    rfl
  have em : mean (a • f) (b • k) v w = mean f k v w := by
    rw [mean, ea a ha, ea b hb]
    rfl
  refine ⟨hl.positive, hl.product, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ed, ed]
    exact ⟨mul_pos ha hl.forward.1, mul_pos hb hl.forward.2⟩
  · rw [ea a ha, hl.first]
  · rw [ea b hb, hl.second]
  · rw [em, hl.identity]
  · rw [em]; exact hl.bound
  · rw [em]; exact hl.equality
  · rw [ea a ha]; exact hl.excess
  · rw [ea b hb]; exact hl.soft
  · rw [ea a ha, ea b hb]; exact hl.isotropic

namespace Response

open MeasureTheory
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics hiding Plane Spin

variable {F : Slice} (L : Response F)

/-- The SOT force minus the pinning force, before dividing by the spin density. -/
def net (pin : Field F.μ) : Plane := L.sotForce - pinForce F pin

def forceIntegral (pin : Field F.μ) (e : Event) : ℝ :=
  -(L.s * L.γ) * (∫ p, L.d p * ⟪L.pol, J (F.m (F.t,p)) (D e F.m (F.t,p))⟫ ∂F.μ) +
    ∫ p, ⟪pin p, D e F.m (F.t,p)⟫ ∂F.μ

theorem net_eq (pin : Field F.μ) :
    L.net pin = (L.forceIntegral pin X, L.forceIntegral pin Y) := by
  have e (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) :
      ⟪L.sot, F.field v hv⟫ - -⟪pin, F.field v hv⟫ = L.forceIntegral pin v := by
    rw [sub_neg_eq_add, forceIntegral, L2.inner_def, L2.inner_def, ← integral_const_mul]
    congr 1
    · apply integral_congr_ae
      filter_upwards [F.coe v hv, L.sot_ae] with p he hs
      rw [he, hs, real_inner_smul_left, J_skew, real_inner_comm L.pol]
      simp only [Slice.spin]
      ring
    · apply integral_congr_ae
      filter_upwards [F.coe v hv] with p he
      rw [he]
  exact Prod.ext (e X (by simp)) (e Y (by simp))

theorem zero_stt {pin : Field F.μ} (hu : L.u = 0) :
    L.drive pin = L.s⁻¹ • L.net pin := by
  ext <;> simp [drive, hu, Tensor.act, eps, net]

theorem net_scale {pin : Field F.μ} (hs : 0 < L.s) (hu : L.u = 0) :
    L.s • L.drive pin = L.net pin := by
  rw [L.zero_stt hu, smul_inv_smul₀ hs.ne']

end Response

namespace OnWindow

variable {F G : Slice} {L : Response F} {K : Response G}
  {pin : Field F.μ} {pin' : Field G.μ} {v w : Plane} {d₁ d₂ : ℝ}

/-- Two charged films with common tensor, damping, charge and thickness.
The tested forces themselves are orthogonal eigenvectors of the common
tensor. The velocities are unfolded flux integrals on each original domain. -/
theorem signed_hall (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest pin) (H' : K.SpatialTest pin')
    (hQ : F.Q ≠ 0) (hQ' : G.Q = F.Q) (hh : G.h = F.h)
    (hD : G.frame.D = F.frame.D)
    (hc : F.gram.C = F.frame.D.act F.guiding)
    (hc' : G.gram.C = G.frame.D.act G.guiding)
    (hf : L.drive pin ≠ 0) (hk : K.drive pin' ≠ 0)
    (ho : dot (L.drive pin) (K.drive pin') = 0)
    (h₁ : F.frame.D.act (L.drive pin) = d₁ • L.drive pin)
    (h₂ : F.frame.D.act (K.drive pin') = d₂ • K.drive pin') :
    HallLaw F.frame.D L.α F.Q F.h d₁ d₂ (L.drive pin) (K.drive pin')
      F.guiding G.guiding := by
  have hv := L.guiding_force hs H hQ hc
  have hw := K.guiding_force hs' H' (hQ'.symm ▸ hQ) hc'
  rw [hD, ha, hQ', hh] at hw
  rw [← F.gyro_eq] at hv hw
  exact RotateHall.signed_hall (F.frame.psd F.p) hα F.smooth.thickness hQ
    F.gyro_eq hf hk ho h₁ h₂ hv hw

/-- Rigid motions give the same conclusions for the translation
velocities, without separate hypotheses on the measured correlations. -/
theorem rigid_hall (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest pin) (H' : K.SpatialTest pin')
    (hv : F.Rigid v) (hw : G.Rigid w)
    (hQ : F.Q ≠ 0) (hQ' : G.Q = F.Q) (hh : G.h = F.h)
    (hD : G.frame.D = F.frame.D)
    (hf : L.drive pin ≠ 0) (hk : K.drive pin' ≠ 0)
    (ho : dot (L.drive pin) (K.drive pin') = 0)
    (h₁ : F.frame.D.act (L.drive pin) = d₁ • L.drive pin)
    (h₂ : F.frame.D.act (K.drive pin') = d₂ • K.drive pin') :
    F.guiding = v ∧ G.guiding = w ∧
    HallLaw F.frame.D L.α F.Q F.h d₁ d₂ (L.drive pin) (K.drive pin') v w := by
  refine ⟨F.rigid_velocity hv hQ, G.rigid_velocity hw (hQ'.symm ▸ hQ), ?_⟩
  have he := L.rigid_force hs H hv
  have he' := K.rigid_force hs' H' hw
  rw [hD, ha, hQ', hh] at he'
  rw [← F.gyro_eq] at he he'
  exact RotateHall.signed_hall (F.frame.psd F.p) hα F.smooth.thickness hQ
    F.gyro_eq hf hk ho h₁ h₂ he he'

/-- For neutral rigid motion, nonsingularity alone ensures positivity of
the dissipation tensor. The Magnus force vanishes in the original coordinates. -/
theorem neutral_drift (hs : 0 < L.s) (hα : 0 < L.α) (H : L.SpatialTest pin)
    (hv : F.Rigid v) (hQ : F.Q = 0) (hd : F.frame.D.det ≠ 0) :
    Dynamics.Ptop F.m F.μ F.t = 0 ∧ NeutralLaw F.frame.D L.α (L.drive pin) v := by
  have hz : gyro F.Q F.h = 0 := by simp [gyro, hQ]
  have he := L.rigid_force hs H hv
  rw [hz] at he
  refine ⟨?_, neutral (pos_of_nonsingular (F.frame.psd F.p) hd) hα he⟩
  rw [← F.P_eq, Slice.gram, F.rigid hv, Frame.gram_rigid]
  simp [F.gyro_eq, hz]

/-- Both neutral angles vanish on eigenvector drives. The two mobilities
and even the eigenframes may differ, provided the drives are principal
for their own tensors. -/
theorem neutral_axes (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : 0 < K.α)
    (H : L.SpatialTest pin) (H' : K.SpatialTest pin')
    (hv : F.Rigid v) (hw : G.Rigid w)
    (hQ : F.Q = 0) (hQ' : G.Q = 0)
    (hd : F.frame.D.det ≠ 0) (hd' : G.frame.D.det ≠ 0)
    (hf : L.drive pin ≠ 0) (hk : K.drive pin' ≠ 0)
    (h₁ : F.frame.D.act (L.drive pin) = d₁ • L.drive pin)
    (h₂ : G.frame.D.act (K.drive pin') = d₂ • K.drive pin') :
    angle (L.drive pin) v = 0 ∧ angle (K.drive pin') w = 0 :=
  ⟨(neutral_drift hs hα H hv hQ hd).2.axis hf _ h₁,
    (neutral_drift hs' ha H' hw hQ' hd').2.axis hk _ h₂⟩

/-- The original signed-angle functions applied to the two *components*
of the unfolded guiding velocities in a common positive principal frame.
No axis is required to be a period. -/
theorem principal_hall (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest pin) (H' : K.SpatialTest pin')
    (hQ : F.Q ≠ 0) (hQ' : G.Q = F.Q) (hh : G.h = F.h)
    (hD : G.frame.D = F.frame.D)
    (hc : F.gram.C = F.frame.D.act F.guiding) (hc' : G.gram.C = G.frame.D.act G.guiding)
    (U : Axes) (hU : U.Principal F.frame.D)
    {a b : ℝ} (ha' : a ≠ 0) (hb : b ≠ 0)
    (hf : L.drive pin = a • U.e₁) (hk : K.drive pin' = b • U.e₂) :
    let V := U.coords F.guiding
    let W := U.coords G.guiding
    let A := U.tensor F.frame.D
    V.1 ≠ 0 ∧ W.2 ≠ 0 ∧
    Real.tan (firstAngle V) = -gyro F.Q F.h / (L.α * A.yy) ∧
    Real.tan (secondAngle W) = -gyro F.Q F.h / (L.α * A.xx) ∧
    hallMean V W = 4 * Real.pi * |F.Q| * F.h / (L.α * Real.sqrt F.frame.D.det) ∧
    hallMean V W ≤ 1 / L.α ∧
    (hallMean V W = 1 / L.α ↔ F.frame.D.det = (gyro F.Q F.h)^2) ∧
    (1 / L.α < |Real.tan (firstAngle V)| ↔ A.yy < 4 * Real.pi * |F.Q| * F.h) ∧
    (A.xx = A.yy → |Real.tan (firstAngle V)| ≤ 1 / L.α ∧
      |Real.tan (secondAngle W)| ≤ 1 / L.α) := by
  have hv := L.guiding_force hs H hQ hc
  have hw := K.guiding_force hs' H' (hQ'.symm ▸ hQ) hc'
  rw [hD, ha, hQ', hh] at hw
  rw [← F.gyro_eq] at hv hw
  have hl := hall_of_frame U hU (F.frame.psd F.p) hα F.smooth.thickness hQ
    F.gyro_eq ha' hb hf hk hv hw
  have ht : (U.tensor F.frame.D).Pos :=
    U.pos ((F.frame.psd F.p).pos
      (show F.frame.g ≠ 0 from F.gyro_eq.symm ▸ gyro_ne hQ F.smooth.thickness))
  have he := U.force_iff.mp hv
  have he' := U.force_iff.mp hw
  rw [hf, U.coords_first] at he
  rw [hk, U.coords_second] at he'
  dsimp only
  rw [← U.angle_first ha' hf, ← U.angle_second hb hk, ← U.mean_coords ha' hb hf hk]
  exact ⟨(he.first hα ht hU ha').1, (he'.second hα ht hU hb).1,
    hl.first, hl.second, hl.identity, hl.bound, hl.equality, hl.excess, hl.isotropic⟩

/-- Neutral drift for the same two principal tests, expressed in the
oriented frame. Each transverse velocity component vanishes. -/
theorem principal_neutral (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : 0 < K.α)
    (H : L.SpatialTest pin) (H' : K.SpatialTest pin')
    (hv : F.Rigid v) (hw : G.Rigid w) (hQ : F.Q = 0) (hQ' : G.Q = 0)
    (hd : F.frame.D.det ≠ 0) (hD : G.frame.D = F.frame.D)
    (U : Axes) (hU : U.Principal F.frame.D) {a b : ℝ}
    (hf : L.drive pin = a • U.e₁) (hk : K.drive pin' = b • U.e₂) :
    U.coords v = (a / (L.α * (U.tensor F.frame.D).xx), 0) ∧
    U.coords w = (0, b / (K.α * (U.tensor F.frame.D).yy)) ∧
    (a ≠ 0 → firstAngle (U.coords v) = 0) ∧ (b ≠ 0 → secondAngle (U.coords w) = 0) := by
  have hV := ((neutral_drift hs hα H hv hQ hd).2.components U hU).1
  have hd' : G.frame.D.det ≠ 0 := by rw [hD]; exact hd
  have hU' : U.Principal G.frame.D := by rw [hD]; exact hU
  have hW := ((neutral_drift hs' ha H' hw hQ' hd').2.components U hU').1
  rw [hf, U.coords_first] at hV
  rw [hk, U.coords_second, hD] at hW
  simp [hV, hW, firstAngle, secondAngle]

/-- Pure nonadiabatic spin transfer without pinning or SOT. The neutral
translation follows the current even when the current is oblique. -/
theorem neutral_stt (hs : 0 < L.s) (hα : 0 < L.α) (H : L.SpatialTest 0)
    (hv : F.Rigid v) (hQ : F.Q = 0) (hd : F.frame.D.det ≠ 0) (hd' : L.d = 0) :
    v = (L.β / L.α) • L.u := by
  have hi := (neutral_drift hs hα H hv hQ hd).2.inverse
  have he : L.drive 0 = L.β • F.frame.D.act L.u := by
    ext <;> simp [Response.drive, Response.sotForce, Response.pinForce, L.sot_zero hd', gyro, hQ]
  rw [hi, he]
  have e : F.frame.D.adj.act (L.β • F.frame.D.act L.u) = (L.β * F.frame.D.det) • L.u := by
    ext <;> simp [Tensor.act, Tensor.adj, Tensor.det, smul_eq_mul] <;> ring
  rw [e, smul_smul, show (L.α * F.frame.D.det)⁻¹ * (L.β * F.frame.D.det) = L.β / L.α
    by field_simp]

/-- The in-plane force form with no spin-transfer current. Here both
eigenvector hypotheses and the angle measurements use the forces themselves,
even when the two spin densities differ. -/
theorem external_hall (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest pin) (H' : K.SpatialTest pin') (hu : L.u = 0) (hu' : K.u = 0)
    (hQ : F.Q ≠ 0) (hQ' : G.Q = F.Q) (hh : G.h = F.h) (hD : G.frame.D = F.frame.D)
    (hc : F.gram.C = F.frame.D.act F.guiding) (hc' : G.gram.C = G.frame.D.act G.guiding)
    (hf : L.net pin ≠ 0) (hk : K.net pin' ≠ 0)
    (ho : dot (L.net pin) (K.net pin') = 0)
    (h₁ : F.frame.D.act (L.net pin) = d₁ • L.net pin)
    (h₂ : F.frame.D.act (K.net pin') = d₂ • K.net pin') :
    HallLaw F.frame.D L.α F.Q F.h d₁ d₂ (L.net pin) (K.net pin') F.guiding G.guiding := by
  have he (A : Tensor) (f : Plane) (a d : ℝ) (h : A.act f = d • f) :
      A.act (a • f) = d • (a • f) := by
    rw [show A.act (a • f) = a • A.act f by ext <;> simp [Tensor.act, smul_eq_mul] <;> ring,
      h, smul_comm]
  have h₁' : F.frame.D.act (L.drive pin) = d₁ • L.drive pin := by
    rw [L.zero_stt hu]
    exact he _ _ _ _ h₁
  have h₂' : F.frame.D.act (K.drive pin') = d₂ • K.drive pin' := by
    rw [K.zero_stt hu']
    exact he _ _ _ _ h₂
  have hf' : L.drive pin ≠ 0 := by rw [L.zero_stt hu]; exact smul_ne_zero (inv_ne_zero hs.ne') hf
  have hk' : K.drive pin' ≠ 0 := by rw [K.zero_stt hu']; exact smul_ne_zero (inv_ne_zero hs'.ne') hk
  have ho' : dot (L.drive pin) (K.drive pin') = 0 := by
    rw [L.zero_stt hu, K.zero_stt hu', ← mul_zero (L.s⁻¹ * K.s⁻¹), ← ho]
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h := (signed_hall hs hs' hα ha H H' hQ hQ' hh hD hc hc' hf' hk' ho' h₁' h₂').rescale hs hs'
  rw [L.net_scale hs hu, K.net_scale hs' hu'] at h
  exact h

/-- A single principal drive. The transverse eigenvalue is the trace
minus the longitudinal eigenvalue, so no second experiment is needed. -/
theorem one_axis (hs : 0 < L.s) (hα : 0 < L.α) (H : L.SpatialTest pin)
    (hQ : F.Q ≠ 0) (hc : F.gram.C = F.frame.D.act F.guiding)
    (hf : L.drive pin ≠ 0) (he : F.frame.D.act (L.drive pin) = d₁ • L.drive pin) :
    let d := F.frame.D.xx + F.frame.D.yy - d₁
    let θ := angle (L.drive pin) F.guiding
    0 < d ∧ d₁ * d = F.frame.D.det ∧ 0 < dot (L.drive pin) F.guiding ∧
    Real.tan θ = -gyro F.Q F.h / (L.α * d) ∧
    (1 / L.α < |Real.tan θ| ↔ d < 4 * Real.pi * |F.Q| * F.h) ∧
    (|Real.tan θ| = 1 / L.α ↔ d = 4 * Real.pi * |F.Q| * F.h) ∧
    (d₁ = d → |Real.tan θ| ≤ 1 / L.α) := by
  let D := F.frame.D
  let f := L.drive pin
  let d := D.xx + D.yy - d₁
  have h₂ : D.act (eps f) = d • eps f := by
    have e : D.act (eps f) = (D.xx + D.yy) • eps f - eps (D.act f) := by
      ext <;> simp [Tensor.act, eps, smul_eq_mul] <;> ring
    rw [e, show D.act f = d₁ • f from he]
    ext <;> simp [d, eps, smul_eq_mul] <;> ring
  obtain ⟨U, a, ha, h⟩ := Axes.along hf
  have hk : eps f = (-a) • U.e₂ := by
    unfold f
    rw [h]
    ext <;> simp [Axes.e₁, Axes.e₂, eps, smul_eq_mul]
  have hu : U.Principal D := by
    apply U.principal_of_multiple ha.ne' h
    change cross f (D.act f) = 0
    rw [show D.act f = d₁ • f from he]
    simp [cross, smul_eq_mul]
    ring
  obtain ⟨hx, hy⟩ := U.eigenvalues ha.ne' (neg_ne_zero.mpr ha.ne') h hk he h₂
  have hp := F.frame.psd F.p
  have hg : F.frame.g ≠ 0 := F.gyro_eq.symm ▸ gyro_ne hQ F.smooth.thickness
  have hD : D.Pos := hp.pos hg
  have ht := U.pos hD
  have hv := L.guiding_force hs H hQ hc
  have hpos := longitudinal_pos hD hα hf hv
  rw [← F.gyro_eq] at hv
  have hv' := U.force_iff.mp hv
  rw [h, U.coords_first] at hv'
  have hprod := U.eigenvalues_det hu
  change (U.tensor D).xx = d₁ at hx
  change (U.tensor D).yy = d at hy
  rw [hx, hy] at hprod
  have hd : 0 < d := hy ▸ ht.yy
  have htangent : Real.tan (angle f F.guiding) = -gyro F.Q F.h / (L.α * d) := by
    rw [U.angle_first ha.ne' h, (hv'.first hα ht hu ha.ne').2, F.gyro_eq]
    rw [← hy]
  refine ⟨hd, hprod, hpos, htangent, ?_, ?_, ?_⟩
  · rw [U.angle_first ha.ne' h, hv'.exceeds_iff hα ht hu ha.ne', F.gyro_eq,
      gyro_abs F.smooth.thickness]
    change (U.tensor D).yy < _ ↔ d < _
    rw [hy]
  · change |Real.tan (angle f F.guiding)| = _ ↔ d = _
    rw [htangent, abs_div, abs_neg, abs_of_pos (mul_pos hα hd), gyro_abs F.smooth.thickness,
      div_eq_div_iff (mul_pos hα hd).ne' hα.ne', one_mul, mul_comm _ L.α, mul_right_inj' hα.ne',
      eq_comm]
  · intro hi
    rw [U.angle_first ha.ne' h]
    have hi' : (U.tensor D).xx = (U.tensor D).yy := hx.trans (hi.trans hy.symm)
    exact (U.psd hp).isotropic hα ht hu hi' ha.ne' hv'

/-- For a scalar tensor every nonzero in-plane drive obeys the individual
Hall bound. The scalar can be recovered from the action on any unit vector. -/
theorem isotropic {d : ℝ} (hs : 0 < L.s) (hα : 0 < L.α) (H : L.SpatialTest pin)
    (hQ : F.Q ≠ 0) (hc : F.gram.C = F.frame.D.act F.guiding)
    (hf : L.drive pin ≠ 0) (hi : ∀ u, F.frame.D.act u = d • u) :
    |Real.tan (angle (L.drive pin) F.guiding)| ≤ 1 / L.α := by
  have hx := congrArg Prod.fst (hi (1, 0))
  have hy := congrArg Prod.snd (hi (0, 1))
  simp [Tensor.act] at hx hy
  exact (one_axis hs hα H hQ hc hf (hi _)).2.2.2.2.2.2 (by rw [hx, hy]; ring)

end OnWindow

namespace Slice

open MeasureTheory
open MicromagneticDynamicsLaw.Dynamics hiding Plane Spin

/-- Translation throughout the given window implies the instantaneous
rigidity used in the force law. The derivative comparison is relative to
the window, so it also applies at either endpoint. -/
theorem rigid_of_translation (F : Slice) {v : Plane}
    (h : ∀ᵐ p ∂F.μ, ∀ u ∈ Set.Icc 0 F.R,
      F.m ((F.t,p) + (u-F.t) • (T + v.1 • X + v.2 • Y)) = F.m (F.t,p)) :
    F.Rigid v := by
  filter_upwards [h, ae_restrict_mem F.measurable] with p hp hS
  let w := T + v.1 • X + v.2 • Y
  let l := fun u : ℝ => (F.t,p) + (u-F.t) • w
  have h₀ : l F.t = (F.t,p) := by simp [l]
  have hl : HasDerivAt l w F.t := by
    simpa [l] using ((((hasDerivAt_id' F.t).sub_const F.t).smul_const w).const_add (F.t,p))
  have hf : DifferentiableAt ℝ F.m (l F.t) := by
    rw [h₀]
    exact (F.regular (F.sub hS)).differentiableAt (by norm_num)
  have hd := hf.hasFDerivAt.comp_hasDerivAt F.t hl
  have hc : HasDerivWithinAt (F.m ∘ l) 0 (Set.Icc 0 F.R) F.t :=
    (hasDerivAt_const F.t (F.m (F.t,p))).hasDerivWithinAt.congr hp (hp _ F.time)
  have hu := uniqueDiffOn_Icc F.smooth.times _ F.time
  have he := (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hc.derivWithin hu)
  rw [h₀] at he
  rw [← add_eq_zero_iff_eq_neg, ← add_assoc]
  simpa only [w, D, map_add, map_smul] using he

/-- The Hall ceiling is attained exactly at the spatial first-order relation
between the two derivative fields, almost everywhere in the original domain. -/
def Saturates (F : Slice) : Prop :=
  ∀ᵐ p ∂F.μ, D Y F.m (F.t,p) =
    (F.frame.D.xy / F.frame.D.xx) • D X F.m (F.t,p) +
    (gyro F.Q F.h / F.frame.D.xx) • J (F.m (F.t,p)) (D X F.m (F.t,p))

theorem bp_iff (F : Slice) (hQ : F.Q ≠ 0) :
    F.frame.D.det = (gyro F.Q F.h)^2 ↔ F.Saturates := by
  have hg : F.frame.g ≠ 0 := F.gyro_eq.symm ▸ gyro_ne hQ F.smooth.thickness
  have hd : F.frame.D.Pos := (F.frame.psd F.p).pos hg
  have hx : F.frame.X ≠ 0 := real_inner_self_pos.mp hd.1
  rw [← F.gyro_eq, F.frame.bp_eq_iff hx, F.gyro_eq]
  let a := F.frame.D.xy / F.frame.D.xx
  let b := gyro F.Q F.h / F.frame.D.xx
  let Z := a • F.x + b • F.spin.turn F.x
  have he : ∀ᵐ p ∂F.μ, Z p = a • D X F.m (F.t,p) +
      b • J (F.m (F.t,p)) (D X F.m (F.t,p)) := by
    filter_upwards [Lp.coeFn_add (a • F.x) (b • F.spin.turn F.x), Lp.coeFn_smul a F.x,
      Lp.coeFn_smul b (F.spin.turn F.x), F.spin.turn_ae F.x, F.coe X (by simp)]
      with p e1 e2 e3 e4 e5
    unfold Z
    rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, e4]
    simp only [Slice.x, e5, Slice.spin]
  change F.y = Z ↔ _
  have hy : ∀ᵐ p ∂F.μ, F.y p = D Y F.m (F.t,p) := F.coe Y (by simp)
  constructor
  · intro h
    rw [h] at hy
    filter_upwards [hy, he] with p ey ez using ey.symm.trans ez
  · intro h
    apply Lp.ext
    filter_upwards [hy, he, h] with p ey ez e using ey.trans (e.trans ez.symm)

theorem hall_equality {F : Slice} {α d₁ d₂ : ℝ} {f k v w : Plane}
    (hQ : F.Q ≠ 0) (hl : HallLaw F.frame.D α F.Q F.h d₁ d₂ f k v w) :
    mean f k v w = 1 / α ↔ F.Saturates :=
  hl.equality.trans (F.bp_iff hQ)

end Slice

namespace OnFilm

variable {F G : Film} {L : Flow F} {K : Flow G} {t r : ℝ}
  {pin : Field F.μ} {pin' : Field G.μ} {v w : Plane} {d₁ d₂ : ℝ}

/-- The physical, seam-free guiding velocity, computed on the unmodified domain. -/
abbrev guiding (F : Film) (t : ℝ) : Plane := Dynamics.velocity F.m F.μ F.h F.Q t

/-- Vanishing deformation correlation is sufficient for the charged force
equation. No time-derivative rigidity is inferred from this assumption. -/
theorem guiding_force (hs : 0 < L.s) (H : L.SpatialTest t pin) (hQ : F.Q ≠ 0)
    (hc : (F.gram t).C = (F.frame t).D.act (guiding F t)) :
    Force (F.frame t).D L.α (gyro F.Q F.h) (guiding F t) (L.drive t pin) := by
  have hg : (F.gram t).g = gyro F.Q F.h := F.gyro_eq H.positive.le
  have hf := Gram.flux_velocity (A := F.gram t) (hg.symm ▸ gyro_ne hQ F.hh)
  unfold Gram.Flux at hf
  rw [hg, F.velocity_eq H.positive.le hQ] at hf
  have e := L.forced hs H
  rw [hc, hf, neg_smul, add_comm, ← sub_eq_add_neg] at e
  exact e

/-- Two charged films with common tensor, damping, charge and thickness.
The tested forces themselves are orthogonal eigenvectors of the common
tensor. The velocities are unfolded flux integrals on each original domain. -/
theorem signed_hall (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest t pin) (H' : K.SpatialTest r pin')
    (hQ : F.Q ≠ 0) (hQ' : G.Q = F.Q) (hh : G.h = F.h)
    (hD : (G.frame r).D = (F.frame t).D)
    (hc : (F.gram t).C = (F.frame t).D.act (guiding F t))
    (hc' : (G.gram r).C = (G.frame r).D.act (guiding G r))
    (hf : L.drive t pin ≠ 0) (hk : K.drive r pin' ≠ 0)
    (ho : dot (L.drive t pin) (K.drive r pin') = 0)
    (h₁ : (F.frame t).D.act (L.drive t pin) = d₁ • L.drive t pin)
    (h₂ : (F.frame t).D.act (K.drive r pin') = d₂ • K.drive r pin') :
    HallLaw (F.frame t).D L.α F.Q F.h d₁ d₂ (L.drive t pin) (K.drive r pin')
      (guiding F t) (guiding G r) := by
  have hv := guiding_force hs H hQ hc
  have hw := guiding_force hs' H' (hQ'.symm ▸ hQ) hc'
  rw [hD, ha, hQ', hh] at hw
  rw [← F.gyro_eq H.positive.le] at hv hw
  exact RotateHall.signed_hall ((F.frame t).psd (F.p t)) hα F.hh hQ
    (F.gyro_eq H.positive.le) hf hk ho h₁ h₂ hv hw

/-- Rigid translations give the same conclusions for the translation
velocities, without separate hypotheses on the measured correlations. -/
theorem rigid_hall (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : K.α = L.α)
    (H : L.SpatialTest t pin) (H' : K.SpatialTest r pin')
    (hv : F.Translates t v) (hw : G.Translates r w)
    (hQ : F.Q ≠ 0) (hQ' : G.Q = F.Q) (hh : G.h = F.h)
    (hD : (G.frame r).D = (F.frame t).D)
    (hf : L.drive t pin ≠ 0) (hk : K.drive r pin' ≠ 0)
    (ho : dot (L.drive t pin) (K.drive r pin') = 0)
    (h₁ : (F.frame t).D.act (L.drive t pin) = d₁ • L.drive t pin)
    (h₂ : (F.frame t).D.act (K.drive r pin') = d₂ • K.drive r pin') :
    guiding F t = v ∧ guiding G r = w ∧
    HallLaw (F.frame t).D L.α F.Q F.h d₁ d₂ (L.drive t pin) (K.drive r pin') v w := by
  refine ⟨F.rigid_velocity H.positive hv hQ, G.rigid_velocity H'.positive hw (hQ'.symm ▸ hQ), ?_⟩
  have he := L.rigid_force hs H hv
  have he' := K.rigid_force hs' H' hw
  rw [hD, ha, hQ', hh] at he'
  rw [← F.gyro_eq H.positive.le] at he he'
  exact RotateHall.signed_hall ((F.frame t).psd (F.p t)) hα F.hh hQ
    (F.gyro_eq H.positive.le) hf hk ho h₁ h₂ he he'

/-- For neutral rigid motion, nonsingularity alone ensures positivity of
the dissipation tensor. The Magnus force vanishes in the original coordinates. -/
theorem neutral_drift (hs : 0 < L.s) (hα : 0 < L.α) (H : L.SpatialTest t pin)
    (hv : F.Translates t v) (hQ : F.Q = 0) (hd : (F.frame t).D.det ≠ 0) :
    Dynamics.Ptop F.m F.μ t = 0 ∧ NeutralLaw (F.frame t).D L.α (L.drive t pin) v := by
  have hz : gyro F.Q F.h = 0 := by simp [gyro, hQ]
  have he := L.rigid_force hs H hv
  rw [hz] at he
  refine ⟨?_, neutral (pos_of_nonsingular ((F.frame t).psd (F.p t)) hd) hα he⟩
  rw [← F.P_eq H.positive.le, Film.gram, F.rigid H.positive hv, Frame.gram_rigid]
  simp [F.gyro_eq H.positive.le, hz]

/-- Both neutral angles vanish on eigenvector drives. The two mobilities
and even the eigenframes may differ, provided the drives are principal
for their own tensors. -/
theorem neutral_axes (hs : 0 < L.s) (hs' : 0 < K.s) (hα : 0 < L.α) (ha : 0 < K.α)
    (H : L.SpatialTest t pin) (H' : K.SpatialTest r pin')
    (hv : F.Translates t v) (hw : G.Translates r w)
    (hQ : F.Q = 0) (hQ' : G.Q = 0)
    (hd : (F.frame t).D.det ≠ 0) (hd' : (G.frame r).D.det ≠ 0)
    (hf : L.drive t pin ≠ 0) (hk : K.drive r pin' ≠ 0)
    (h₁ : (F.frame t).D.act (L.drive t pin) = d₁ • L.drive t pin)
    (h₂ : (G.frame r).D.act (K.drive r pin') = d₂ • K.drive r pin') :
    angle (L.drive t pin) v = 0 ∧ angle (K.drive r pin') w = 0 :=
  ⟨(neutral_drift hs hα H hv hQ hd).2.axis hf _ h₁,
    (neutral_drift hs' ha H' hw hQ' hd').2.axis hk _ h₂⟩

end OnFilm

end MicromagneticDynamicsLaw.RotateHall
