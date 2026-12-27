-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingSpace

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {μ : Measure Vec} {m p h B : Field μ} {α γ s : ℝ}

/-- Force-form LLG with zero current and pinning. Here B is μ₀ times the applied
field, γ is γₑ and h is the negative tangent internal gradient divided by s. -/
structure LLG (α γ : ℝ) (m p h B : Field μ) : Prop where
  unit : UnitField m
  tangent : Tangent m p
  force : γ • project unit B = J unit p - h + α • p

/-- Pointwise force balance suffices for the spatial Hilbert-space equation. -/
theorem LLG.of_ae (hm : UnitField m) (hp : Tangent m p)
    (hf : ∀ᵐ x ∂μ, γ • perp (m x) (B x) = cross (m x) (p x) - h x + α • p x) :
    LLG α γ m p h B := by
  refine ⟨hm, hp, ?_⟩
  apply Lp.ext
  filter_upwards [hf, project_ae hm B, J_ae hm p, Lp.coeFn_smul γ (project hm B),
    Lp.coeFn_smul α p, Lp.coeFn_add (J hm p - h) (α • p), Lp.coeFn_sub (J hm p) h]
    with x hx hb hj hl hp' hr hd
  simpa only [hl, hr, Pi.add_apply, hd, Pi.sub_apply, hp', Pi.smul_apply, hb, hj] using hx

/-- Power balance tested against the velocity. -/
theorem LLG.power (f : LLG α γ m p h B) :
    γ * ⟪B, p⟫ = α * ‖p‖ ^ 2 - ⟪h, p⟫ := by
  have e := congrArg (fun v => ⟪v, p⟫) f.force
  simp only [real_inner_smul_left, project_inner f.unit B f.tangent, inner_add_left,
    inner_sub_left, J_orthogonal, real_inner_self_eq_norm_sq] at e
  linarith

/-- Exact squared tangent-field identity, before any energy or symmetry assumptions. -/
theorem LLG.square (f : LLG α γ m p h B) :
    γ ^ 2 * ‖project f.unit B‖ ^ 2 =
      ‖J f.unit p - h‖ ^ 2 + α ^ 2 * ‖p‖ ^ 2 + 2 * α * (-⟪h, p⟫) := by
  calc
    _ = ‖γ • project f.unit B‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    _ = _ := by
      rw [f.force, norm_add_sq_real, real_inner_smul_right, inner_sub_left, J_orthogonal,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring

theorem LLG.square_le (f : LLG α γ m p h B) :
    ‖J f.unit p - h‖ ^ 2 + α ^ 2 * ‖p‖ ^ 2 + 2 * α * (-⟪h, p⟫) ≤ γ ^ 2 * ‖B‖ ^ 2 := by
  rw [← f.square]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (project_le f.unit B) 2) (sq_nonneg _)

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_sq_le (x y : E) : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_mul_norm] using real_inner_mul_inner_self_le x y

/-- Equal-length orthogonal test vectors, with no division by their Gram entry. -/
theorem two_bessel (x y u : E) (ho : ⟪x, y⟫ = 0) (hl : ‖y‖ ^ 2 = ‖x‖ ^ 2) :
    ⟪x, u⟫ ^ 2 + ⟪y, u⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
  have hc := inner_sq_le (⟪x, u⟫ • x + ⟪y, u⟫ • y) u
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right, ho, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hl] at hc
  by_cases he : ⟪x, u⟫ ^ 2 + ⟪y, u⟫ ^ 2 = 0
  · rw [he]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (by positivity) (Ne.symm he))
  linarith only [hc]

/-- One-dimensional projection with the Jensen denominator, also at zero weight. -/
theorem project_rate {v w d : ℝ} (hv : 0 < v) (x y : E)
    (hl : ‖x‖ ^ 2 ≤ v * w) (he : ⟪x, y⟫ = v * d) :
    v * (d ^ 2 / w) ≤ ‖y‖ ^ 2 := by
  have hw := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hl) hv
  rcases hw.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero, mul_zero]; positivity
  have hc := (inner_sq_le x y).trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  rw [he] at hc
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  apply le_of_mul_le_mul_left _ hv
  linarith only [hc]

end Hilbert

variable [IsFiniteMeasure μ] {z : Vec} (hz : ‖z‖ = 1)

/-- Sum of internal and applied azimuthal torques in energy units. -/
def torque (s γ : ℝ) (h B : Field μ) (e : Field μ) : ℝ :=
  -s * ⟪h, e⟫ - s * γ * ⟪B, e⟫

/-- Spin-U(1) invariance along the trajectory in its infinitesimal form. -/
def SpinSymm (m h : Field μ) : Prop := ⟪h, eta hz m⟫ = 0

/-- The polar rate squared, defined as zero at zero weight. -/
def rate (z : Vec) (m p : Field μ) : ℝ := mean z p ^ 2 / (1 - mean z m ^ 2)

include hz

theorem polar_bessel (hV : 0 < V μ) (hm : UnitField m) (hp : Tangent m p) :
    (V μ * mean z p) ^ 2 + ⟪p, eta hz m⟫ ^ 2 ≤
      V μ * (1 - mean z m ^ 2) * ‖p‖ ^ 2 := by
  have ho : ⟪project hm (uniform μ z), eta hz m⟫ = 0 := by
    rw [project_inner hm _ (eta_tangent hz m), eta_axis]
  have hb := two_bessel _ _ p ho (eta_project_sq hm hz)
  rw [project_inner hm _ hp, mean_mul hV, real_inner_comm p (eta hz m)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (spatial_jensen hV hm hz) (sq_nonneg _))

theorem kinetic_rate (hV : 0 < V μ) (hm : UnitField m) (hp : Tangent m p) :
    V μ * rate z m p ≤ ‖p‖ ^ 2 := by
  refine project_rate hV _ _ (spatial_jensen hV hm hz) ?_
  rw [project_inner hm _ hp, mean_mul hV]

theorem velocity_at_pole (hV : 0 < V μ) (hm : UnitField m) (hp : Tangent m p)
    (hw : 1 - mean z m ^ 2 = 0) : mean z p = 0 := by
  have hb := polar_bessel hz hV hm hp
  rw [hw, mul_zero, zero_mul] at hb
  have he : V μ * mean z p = 0 := by nlinarith [sq_nonneg ⟪p, eta hz m⟫]
  exact (mul_eq_zero.mp he).resolve_left hV.ne'

theorem LLG.azimuth (f : LLG α γ m p h B) (hV : 0 < V μ) :
    γ * ⟪B, eta hz m⟫ =
      -(V μ * mean z p) - ⟪h, eta hz m⟫ + α * ⟪p, eta hz m⟫ := by
  have e := congrArg (fun v => ⟪v, eta hz m⟫) f.force
  simpa only [real_inner_smul_left, project_inner f.unit B (eta_tangent hz m),
    inner_add_left, inner_sub_left, J_eta f.unit f.tangent hz, mean_mul hV] using e

/-- Theorem 1.4(c)(i), including the torque of the applied vector field. -/
theorem LLG.escape (f : LLG α γ m p h B) (hV : 0 < V μ) (ha : 0 < α) (hs : 0 < s)
    (hint : |mean z m| < 1) :
    V μ * mean z p ^ 2 / (1 - mean z m ^ 2) +
      1 / α ^ 2 * ((V μ * mean z p - torque s γ h B (eta hz m) / s) ^ 2 /
      (V μ * (1 - mean z m ^ 2))) ≤ ‖p‖ ^ 2 := by
  have he : V μ * mean z p - torque s γ h B (eta hz m) / s = α * ⟪p, eta hz m⟫ := by
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff hs.ne', torque]
    linarith only [congrArg (fun v => s * v) (f.azimuth hz hV)]
  have hw : 0 < 1 - mean z m ^ 2 := by nlinarith [sq_abs (mean z m), abs_nonneg (mean z m)]
  rw [he]
  have eqn : V μ * mean z p ^ 2 / (1 - mean z m ^ 2) + 1 / α ^ 2 *
      ((α * ⟪p, eta hz m⟫) ^ 2 / (V μ * (1 - mean z m ^ 2))) =
      ((V μ * mean z p) ^ 2 + ⟪p, eta hz m⟫ ^ 2) / (V μ * (1 - mean z m ^ 2)) := by
    field_simp
  rw [eqn, div_le_iff₀ (mul_pos hV hw), mul_comm (‖p‖ ^ 2)]
  exact polar_bessel hz hV f.unit f.tangent

/-- Spin symmetry allows the second projection after subtracting the internal field. -/
theorem LLG.residual_rate (f : LLG α γ m p h B) (hV : 0 < V μ) (hi : SpinSymm hz m h) :
    V μ * rate z m p ≤ ‖J f.unit p - h‖ ^ 2 := by
  have hl : ‖eta hz m‖ ^ 2 ≤ V μ * (1 - mean z m ^ 2) :=
    (eta_project_sq f.unit hz).trans_le (spatial_jensen hV f.unit hz)
  have he : ⟪eta hz m, J f.unit p - h⟫ = V μ * (-mean z p) := by
    rw [real_inner_comm, inner_sub_left, J_eta f.unit f.tangent hz, mean_mul hV,
      show ⟪h, eta hz m⟫ = 0 from hi, sub_zero, mul_neg]
  simpa only [neg_sq, rate] using project_rate hV _ _ hl he

/-- Differential spin-U(1) estimate with the signed internal energy term retained. -/
theorem LLG.vector_rate (f : LLG α γ m p h B) (hV : 0 < V μ) (hi : SpinSymm hz m h) :
    (1 + α ^ 2) * V μ * rate z m p + 2 * α * (-⟪h, p⟫) ≤ γ ^ 2 * ‖B‖ ^ 2 := by
  linarith only [f.square_le, f.residual_rate hz hV hi,
    mul_le_mul_of_nonneg_left (kinetic_rate hz hV f.unit f.tangent) (sq_nonneg α)]

/-- The stronger kinetic bound for a scalar axial field A = μ₀ H_z.
It includes the polar times, and does not require nonzero azimuthal norm. -/
theorem LLG.axial_rate {A : ℝ} (f : LLG α γ m p h B)
    (hV : 0 < V μ) (ha : 0 < α) (hi : SpinSymm hz m h) (hB : B = A • uniform μ z) :
    (1 + α ^ 2) / α * V μ * rate z m p ≤ α * ‖p‖ ^ 2 := by
  have he := f.azimuth hz hV
  rw [hB, real_inner_smul_left, eta_axis, show ⟪h, eta hz m⟫ = 0 from hi] at he
  have hb := polar_bessel hz hV f.unit f.tangent
  have hsq : (α * ⟪p, eta hz m⟫) ^ 2 = (V μ * mean z p) ^ 2 := by
    congr 1; linarith only [he]
  rcases (weight_nonneg hV f.unit hz).eq_or_lt with hw | hw
  · rw [rate, ← hw, div_zero, mul_zero]
    positivity
  rw [rate]
  field_simp
  apply le_of_mul_le_mul_left _ hV
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg α), hsq]

end MicromagneticDynamicsLaw.Switching
