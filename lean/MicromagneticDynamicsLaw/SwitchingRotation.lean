-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingAngle
public import MicromagneticDynamicsLaw.SwitchingAxial

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {u : Motion μ} {T α γ s : ℝ} {z : Vec}

/-- The unit constraint extends to the endpoint traces in the spatial Hilbert space. -/
theorem Strong.unit_all (sol : Strong u T α γ s) : ∀ t ∈ Icc 0 T, UnitField (u.m t) := by
  have hl : LipschitzWith 1 (fun v : Vec => ‖v‖) := lipschitzWith_one_norm
  let N : Field μ → Lp ℝ 2 μ := hl.compLp norm_zero
  have hn : Continuous N := hl.continuous_compLp _
  have he : (N ∘ u.m) =ᵐ[volume.restrict (Icc 0 T)] fun _ => Lp.const 2 μ (1 : ℝ) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [sol.equation] with t ht
    apply Lp.ext
    exact (hl.coeFn_compLp norm_zero (u.m t)).trans
      (Filter.EventuallyEq.trans ht.unit (Lp.coeFn_const _ _ _).symm)
  have hc := sol.path.continuousOn
  rw [uIcc_of_le sol.time_pos.le] at hc
  have he' := Measure.eqOn_Icc_of_ae_eq volume sol.time_pos.ne he
    (hn.comp_continuousOn hc) continuousOn_const
  intro t ht
  have h : N (u.m t) = Lp.const 2 μ (1 : ℝ) := he' ht
  have h' : N (u.m t) =ᵐ[μ] fun x => ‖u.m t x‖ := hl.coeFn_compLp _ _
  rw [h] at h'
  exact h'.symm.trans (Lp.coeFn_const _ _ _)

variable (hz : ‖z‖ = 1)

/-- Rodrigues rotation of a spatial field about a fixed spin axis. -/
def rotate (m : Field μ) (φ : ℝ) : Field μ :=
  m + sin φ • eta hz m + (1 - cos φ) • eta hz (eta hz m)

lemma rotate_ae (m : Field μ) (φ : ℝ) :
    ∀ᵐ x ∂μ, rotate hz m φ x = m x + sin φ • cross z (m x) +
      (1 - cos φ) • cross z (cross z (m x)) := by
  filter_upwards [Lp.coeFn_add (m + sin φ • eta hz m) ((1 - cos φ) • eta hz (eta hz m)),
    Lp.coeFn_add m (sin φ • eta hz m), Lp.coeFn_smul (sin φ) (eta hz m),
    Lp.coeFn_smul (1 - cos φ) (eta hz (eta hz m)), eta_ae hz m, eta_ae hz (eta hz m)]
    with x ha hb hc hd he hf
  simp only [rotate, ha, Pi.add_apply, hb, hc, hd, Pi.smul_apply, hf, he]

lemma rotate_deriv (m : Field μ) : HasDerivAt (rotate hz m) (eta hz m) 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) m).add ((hasDerivAt_sin 0).smul_const (eta hz m))).add
    (((hasDerivAt_cos 0).const_sub 1).smul_const (eta hz (eta hz m)))
  simpa only [cos_zero, sin_zero, neg_zero, one_smul, zero_smul, zero_add, add_zero] using! hd

include hz in
lemma vector_rotation_norm (v : Vec) (φ : ℝ) :
    ‖v + sin φ • cross z v + (1 - cos φ) • cross z (cross z v)‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ⟪v, cross z (cross z v)⟫ = -‖cross z v‖ ^ 2 := by
    have e : ⟪v, cross z (cross z v)⟫ = ⟪cross z v, cross v z⟫ := by
      rw [inner_dot, inner_dot]
      exact (triple_product_permutation (WithLp.ofLp (cross z v)) v z).symm
    rw [e, ← real_inner_self_eq_norm_sq, cross_pair, cross_pair, real_inner_comm z v]
    ring
  have h2 : ‖cross z (cross z v)‖ ^ 2 = ‖cross z v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, cross_pair, cross_left, real_inner_self_eq_norm_sq,
      hz, real_inner_self_eq_norm_sq]
    ring
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, cross_right,
    cross_right, h1, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, h2]
  linear_combination ‖cross z v‖ ^ 2 * sin_sq_add_cos_sq φ

theorem rotate_unit {m : Field μ} (hm : UnitField m) (φ : ℝ) : UnitField (rotate hz m φ) := by
  filter_upwards [rotate_ae hz m φ, hm] with x he hx
  rw [he]
  refine Eq.trans ?_ hx
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg (m x))).mp
  exact vector_rotation_norm hz (m x) φ

/-- The energy trace and first variation under the actual spin rotation. -/
structure RotationLaw (u : Motion μ) (F : Field μ → ℝ) (T s : ℝ) : Prop where
  trace : ∀ t ∈ Icc 0 T, u.E t = F (u.m t)
  variation : ∀ᵐ t ∂window T,
    HasDerivAt (fun φ => F (rotate hz (u.m t) φ)) (-s * ⟪u.h t, eta hz (u.m t)⟫) 0

/-- Spin-U(1) invariance of an internal energy on the sphere constraint. -/
def Invariant (F : Field μ → ℝ) : Prop :=
  ∀ m : Field μ, UnitField m → ∀ φ, F (rotate hz m φ) = F m

def internalTorque (F : Field μ → ℝ) (m : Field μ) :=
  deriv (fun φ => F (rotate hz m φ)) 0

variable {F : Field μ → ℝ}

theorem symmetry (sol : Strong u T α γ s) (law : RotationLaw hz u F T s)
    (hi : Invariant hz F) : u.Symmetric hz T := by
  filter_upwards [sol.equation, law.variation] with t ht hd
  have hconst : (fun φ => F (rotate hz (u.m t) φ)) = fun _ => F (u.m t) :=
    funext (hi _ ht.unit)
  rw [hconst] at hd
  exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const _ _))).resolve_left
    (neg_ne_zero.mpr sol.spin_pos.ne')

/-- Theorem 1.4(c)(i) with the internal torque written as a first variation. -/
theorem escape_variation (sol : Strong u T α γ s) (law : RotationLaw hz u F T s) :
    ∀ᵐ t ∂window T, |u.M z t| < 1 →
      let τ := internalTorque hz F (u.m t) - s * γ * ⟪u.B t, eta hz (u.m t)⟫
      V μ * u.D z t ^ 2 / u.weight z t +
        1 / α ^ 2 * ((V μ * u.D z t - τ / s) ^ 2 / (V μ * u.weight z t)) ≤ ‖u.p t‖ ^ 2 := by
  filter_upwards [sol.escape hz, law.variation] with t he hd hint
  simp only [internalTorque, hd.deriv]
  exact he hint

end MicromagneticDynamicsLaw.Switching
