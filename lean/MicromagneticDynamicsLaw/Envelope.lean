-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Theorem2AllFieldWalker

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

open Theorem2

def envelope (α b t : ℝ) : ℝ :=
  if b ≤ α * t then b / α else
    (2 * t + α * b + Real.sqrt (α ^ 2 * b ^ 2 + 4 * α * b * t - 4 * α ^ 2 * t ^ 2)) /
      (2 * (1 + α ^ 2))

theorem continuous_envelope (α t : ℝ) (ha : 0 < α) (ht : 0 ≤ t) :
    Continuous (fun b => envelope α b t) := by
  unfold envelope
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  · intro b hb
    change b = α * t at hb
    subst b
    rw [envelope_continuous_at_walker α t ha ht, mul_div_cancel_left₀ _ ha.ne']


theorem upper_bound (α v τ b t : ℝ) (ha : 0 < α) (hb : 0 ≤ b)
    (ht : |τ| ≤ t) (hq : v ^ 2 + (v - τ) ^ 2 / α ^ 2 ≤ (b / α) * v) :
    0 ≤ v ∧ v ≤ envelope α b t := by
  have hv : 0 ≤ v := by
    by_contra! h
    have : (0 : ℝ) < v ^ 2 := sq_pos_of_ne_zero h.ne
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hb ha.le) h.le,
      div_nonneg (sq_nonneg (v - τ)) (sq_nonneg α)]
  have hpoly := (all_field_quadratic_equivalence _ _ _ _ ha).1 hq
  refine ⟨hv, ?_⟩
  unfold envelope
  split
  · exact below_walker_velocity_ceiling_nonneg _ _ _ _ ha hv hb hpoly
  · rename_i h
    exact above_walker_envelope_ceiling _ _ _ _ _ ha hv ((abs_nonneg _).trans ht)
      (lt_of_not_ge h) ht hpoly

theorem quadratic_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {v τ d b : ι → ℝ} {V R B α t : ℝ} (ha : 0 < α)
    (hv : Tendsto v l (𝓝 V)) (hr : Tendsto τ l (𝓝 R))
    (hd : Tendsto d l (𝓝 0)) (hb : Tendsto b l (𝓝 B))
    (hn : ∀ᶠ i in l, 0 ≤ b i) (ht : |R| ≤ t)
    (hq : ∀ᶠ i in l, v i ^ 2 + (v i - τ i) ^ 2 / α ^ 2 ≤ (b i / α) * (v i - d i)) :
    V ^ 2 + (V - R) ^ 2 / α ^ 2 ≤ (B / α) * V ∧ 0 ≤ V ∧ V ≤ envelope α B t := by
  have hc := le_of_tendsto_of_tendsto
    ((hv.pow 2).add (((hv.sub hr).pow 2).div_const (α ^ 2)))
    ((hb.div_const α).mul (hv.sub hd)) hq
  rw [sub_zero] at hc
  exact ⟨hc, upper_bound _ _ _ _ _ ha (ge_of_tendsto hb hn) ht hc⟩

def normalizedEnvelope (α ξ : ℝ) :=
  if ξ ≤ 1 then ξ else
    (2 + α ^ 2 * ξ + α * Real.sqrt (α ^ 2 * ξ ^ 2 + 4 * ξ - 4)) / (2 * (1 + α ^ 2))

theorem normalize (α ξ t : ℝ) (ha : 0 < α) (ht : 0 < t) :
    envelope α (α * t * ξ) t / t = normalizedEnvelope α ξ := by
  unfold envelope normalizedEnvelope
  simp only [show α * t * ξ ≤ α * t ↔ ξ ≤ 1 by
    simpa only [mul_one] using (show α * t * ξ ≤ α * t * 1 ↔ ξ ≤ 1 from mul_le_mul_iff_right₀ (mul_pos ha ht))]
  split
  · field_simp
  · rw [show α ^ 2 * (α * t * ξ) ^ 2 + 4 * α * (α * t * ξ) * t - 4 * α ^ 2 * t ^ 2 =
       (α * t) ^ 2 * (α ^ 2 * ξ ^ 2 + 4 * ξ - 4) by ring,
       Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos ha ht).le]
    field_simp

end MicromagneticDynamicsLaw
