-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Profile

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f 0 x) (a b : ℝ) :
    f a = f b := by
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, _, hc⟩ :=
      exists_deriv_eq_slope f hab hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [(hf c).deriv] at hc
    have hne : b - a ≠ 0 := by linarith
    have hsub : f b - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ :=
      exists_deriv_eq_slope f hba hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [(hf c).deriv] at hc
    have hne : a - b ≠ 0 := by linarith
    have hsub : f a - f b = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

theorem profile_shape (m : ℝ → ℝ) (Δ : ℝ) (hΔ : 0 < Δ) (hb : ∀ x, |m x| < 1)
    (hd : ∀ x, HasDerivAt m (-(1 - m x ^ 2) / Δ) x) :
    ∃ c : ℝ, ∀ x, m x = -Real.tanh ((x - c) / Δ) := by
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  have hg : ∀ x, HasDerivAt (fun y => Real.exp (2 * y / Δ) * ((1 + m y) / (1 - m y))) 0 x := by
    intro x
    have hbx := abs_lt.mp (hb x)
    have h1m_pos : 0 < 1 - m x := by linarith
    have h1m_ne : 1 - m x ≠ 0 := h1m_pos.ne'
    have hlin : HasDerivAt (fun y => 2 * y / Δ) (2 * 1 / Δ) x :=
      ((hasDerivAt_id x).const_mul 2).div_const Δ
    have hexp := hlin.exp
    have hnum : HasDerivAt (fun y => 1 + m y) (-(1 - m x ^ 2) / Δ) x :=
      (hd x).const_add 1
    have hden : HasDerivAt (fun y => 1 - m y) (-(-(1 - m x ^ 2) / Δ)) x :=
      (hd x).const_sub 1
    have hquot := hnum.div hden h1m_ne
    have hprod := hexp.mul hquot
    convert hprod using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  let K : ℝ := (1 + m 0) / (1 - m 0)
  have hK_pos : 0 < K := by
    have hb0 := abs_lt.mp (hb 0)
    exact div_pos (by linarith) (by linarith)
  refine ⟨Δ * Real.log K / 2, fun x => ?_⟩
  have hbx := abs_lt.mp (hb x)
  have h1m_ne : 1 - m x ≠ 0 := by linarith
  have hconst := eq_of_hasDerivAt_zero hg x 0
  have h0_eq : Real.exp (2 * 0 / Δ) * ((1 + m 0) / (1 - m 0)) = K := by
    simp [K]
  rw [h0_eq] at hconst
  let u : ℝ := (x - Δ * Real.log K / 2) / Δ
  have hexp_eq : Real.exp (2 * x / Δ) = K * (Real.exp u * Real.exp u) := by
    have harg : 2 * x / Δ = Real.log K + (u + u) := by
      dsimp only [u]
      field_simp
      ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log hK_pos]
  rw [hexp_eq] at hconst
  have h1 : Real.exp u * Real.exp u * ((1 + m x) / (1 - m x)) = 1 := by
    have h2 : K * (Real.exp u * Real.exp u * ((1 + m x) / (1 - m x))) = K * 1 := by
      rw [← mul_assoc, mul_one]
      exact hconst
    exact mul_left_cancel₀ hK_pos.ne' h2
  have hmul : Real.exp u * Real.exp u * (1 + m x) = 1 - m x := by
    have h3 : Real.exp u * Real.exp u * ((1 + m x) / (1 - m x)) * (1 - m x) = 1 * (1 - m x) :=
      congrArg (· * (1 - m x)) h1
    rw [mul_assoc, div_mul_cancel₀ _ h1m_ne, one_mul] at h3
    exact h3
  have htanh : Real.tanh u = (Real.exp u * Real.exp u - 1) / (Real.exp u * Real.exp u + 1) := by
    have hE_pos : 0 < Real.exp u := Real.exp_pos u
    have hE_ne : Real.exp u ≠ 0 := hE_pos.ne'
    have hden1 : Real.exp u + (Real.exp u)⁻¹ ≠ 0 := by positivity
    have hden2 : (Real.exp u + (Real.exp u)⁻¹) / 2 ≠ 0 := by positivity
    have hden3 : Real.exp u * Real.exp u + 1 ≠ 0 := by positivity
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp
  change m x = -Real.tanh u
  rw [htanh]
  have hden3 : Real.exp u * Real.exp u + 1 ≠ 0 := by positivity
  rw [← neg_div, eq_div_iff hden3]
  have halg : m x * (Real.exp u * Real.exp u + 1) =
      Real.exp u * Real.exp u * (1 + m x) + m x - Real.exp u * Real.exp u := by
    ring
  rw [halg, hmul]
  ring

theorem rigid_transport (m : ℝ → ℝ → ℝ) (v : ℝ)
    (h : ∀ x t, HasDerivAt (fun s => m (x + v * s) s) 0 t) :
    ∀ x t, m x t = m (x - v * t) 0 := by
  intro x t
  have hconst := eq_of_hasDerivAt_zero (h (x - v * t)) t 0
  have h1 : x - v * t + v * t = x := by ring
  have h2 : x - v * t + v * 0 = x - v * t := by ring
  rw [h1, h2] at hconst
  exact hconst

end MicromagneticDynamicsLaw.Profile
