-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.FiniteRoot

def allowed (α v₀ m δ : ℝ) : Set ℝ :=
  { v | ∃ τ : ℝ, |τ| ≤ m ∧ α ^ 2 * v ^ 2 + (v - τ) ^ 2 ≤ α * v₀ * (v - δ) }

def upper (α v₀ m δ : ℝ) : ℝ :=
  let r := (v₀ + Real.sqrt (v₀ ^ 2 - 4 * α * v₀ * δ)) / (2 * α)
  if r ≤ m then r else
    (2 * m + α * v₀ + Real.sqrt ((2 * m + α * v₀)^2 -
      4 * (1 + α^2) * (m^2 + α * v₀ * δ))) / (2 * (1 + α^2))

theorem attained_upper (α v₀ m δ : ℝ) (ha : 0 < α) (h0 : 0 < v₀) (hm : 0 ≤ m)
    (hne : (allowed α v₀ m δ).Nonempty) :
    IsGreatest (allowed α v₀ m δ) (upper α v₀ m δ) := by
  have mul_div_eq : ∀ (a b : ℝ), 0 < b → b * (a / b) = a := by
    intro a b hb
    have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hb)
    rw [div_eq_mul_inv]
    linear_combination a * hinv
  have le_div_of_mul_le : ∀ {a b c : ℝ}, 0 < c → c * a ≤ b → a ≤ b / c := by
    intro a b c hc h
    have hbc : c * (b / c) = b := mul_div_eq b c hc
    by_contra hlt
    have hmul : c * (b / c) < c * a := mul_lt_mul_of_pos_left (lt_of_not_ge hlt) hc
    linarith
  have mul_lt_of_lt_div : ∀ {a b c : ℝ}, 0 < c → a < b / c → c * a < b := by
    intro a b c hc h
    have hbc : c * (b / c) = b := mul_div_eq b c hc
    have hmul : c * a < c * (b / c) := mul_lt_mul_of_pos_left h hc
    linarith
  have le_of_sq_le_sq_nonneg : ∀ {x y : ℝ}, x ^ 2 ≤ y ^ 2 → 0 ≤ y → x ≤ y := by
    intro x y hsq hy
    by_contra hlt
    have hlt' : y < x := lt_of_not_ge hlt
    have h3 : 0 < (x - y) * (x + y) := mul_pos (by linarith) (by linarith)
    linarith [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring]
  have sq_sub_le : ∀ {v τ : ℝ}, m ≤ v → |τ| ≤ m → (v - m) ^ 2 ≤ (v - τ) ^ 2 := by
    intro v τ hmv hτ
    have hτm : τ ≤ m := le_trans (le_abs_self τ) hτ
    have hprod : 0 ≤ (m - τ) * ((v - m) + (v - τ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (m - τ) * ((v - m) + (v - τ)) = (v - τ) ^ 2 - (v - m) ^ 2 by ring]
  unfold upper
  dsimp only
  set D₁ : ℝ := v₀ ^ 2 - 4 * α * v₀ * δ
  set r : ℝ := (v₀ + Real.sqrt D₁) / (2 * α)
  have hsq1 : ∀ v : ℝ, 4 * (α ^ 2 * v ^ 2 - α * v₀ * (v - δ)) = (2 * α * v - v₀) ^ 2 - D₁ := by
    intro v
    dsimp only [D₁]
    ring
  have hall_sq : ∀ v ∈ allowed α v₀ m δ, (2 * α * v - v₀) ^ 2 ≤ D₁ := by
    intro v hv
    change ∃ τ : ℝ, |τ| ≤ m ∧ α ^ 2 * v ^ 2 + (v - τ) ^ 2 ≤ α * v₀ * (v - δ) at hv
    rcases hv with ⟨τ, _, hq⟩
    have hsq : 0 ≤ (v - τ) ^ 2 := sq_nonneg (v - τ)
    linarith [hsq1 v]
  rcases hne with ⟨v₁, hv₁⟩
  have hD₁ : 0 ≤ D₁ := le_trans (sq_nonneg (2 * α * v₁ - v₀)) (hall_sq v₁ hv₁)
  have hsqrt1_sq : Real.sqrt D₁ ^ 2 = D₁ := Real.sq_sqrt hD₁
  have hsqrt1_nonneg : 0 ≤ Real.sqrt D₁ := Real.sqrt_nonneg D₁
  have h2a_pos : (0 : ℝ) < 2 * α := by linarith
  have h2ar : 2 * α * r = v₀ + Real.sqrt D₁ := mul_div_eq (v₀ + Real.sqrt D₁) (2 * α) h2a_pos
  have hall_le_r : ∀ v ∈ allowed α v₀ m δ, v ≤ r := by
    intro v hv
    have hsq : (2 * α * v - v₀) ^ 2 ≤ Real.sqrt D₁ ^ 2 := by
      rw [hsqrt1_sq]
      exact hall_sq v hv
    have hle : 2 * α * v - v₀ ≤ Real.sqrt D₁ := le_of_sq_le_sq_nonneg hsq hsqrt1_nonneg
    exact le_div_of_mul_le h2a_pos (by linarith)
  by_cases hrm : r ≤ m
  · rw [ite_eq_left hrm]
    constructor
    · refine ⟨r, ?_, ?_⟩
      · have hr_nonneg : 0 ≤ r :=
          le_div_of_mul_le h2a_pos (by rw [mul_zero]; linarith : 2 * α * 0 ≤ v₀ + Real.sqrt D₁)
        rw [abs_of_nonneg hr_nonneg]
        exact hrm
      · have hr_eq : 4 * (α ^ 2 * r ^ 2 - α * v₀ * (r - δ)) = 0 := by
          rw [hsq1 r, h2ar]
          have hsub : v₀ + Real.sqrt D₁ - v₀ = Real.sqrt D₁ := by ring
          rw [hsub, hsqrt1_sq, sub_self]
        have hr_zero : α ^ 2 * r ^ 2 - α * v₀ * (r - δ) = 0 := by linarith
        have hrr : (r - r) ^ 2 = 0 := by ring
        linarith
    · intro v hv
      exact hall_le_r v hv
  · rw [ite_eq_right hrm]
    set D₂ : ℝ := (2 * m + α * v₀) ^ 2 - 4 * (1 + α ^ 2) * (m ^ 2 + α * v₀ * δ)
    set u : ℝ := (2 * m + α * v₀ + Real.sqrt D₂) / (2 * (1 + α ^ 2))
    have h1a_pos : (0 : ℝ) < 1 + α ^ 2 := by linarith [sq_nonneg α]
    have h2a2_pos : (0 : ℝ) < 2 * (1 + α ^ 2) := by linarith
    have hsq2 : ∀ v : ℝ,
        4 * (1 + α ^ 2) * (α ^ 2 * v ^ 2 + (v - m) ^ 2 - α * v₀ * (v - δ)) =
        (2 * (1 + α ^ 2) * v - (2 * m + α * v₀)) ^ 2 - D₂ := by
      intro v
      dsimp only [D₂]
      ring
    have hex_ge_m : ∃ v : ℝ, m ≤ v ∧ α ^ 2 * v ^ 2 + (v - m) ^ 2 ≤ α * v₀ * (v - δ) := by
      by_cases hmv₁ : m ≤ v₁
      · change ∃ τ : ℝ, |τ| ≤ m ∧ α ^ 2 * v₁ ^ 2 + (v₁ - τ) ^ 2 ≤ α * v₀ * (v₁ - δ) at hv₁
        rcases hv₁ with ⟨τ₁, hτ₁, hq₁⟩
        exact ⟨v₁, hmv₁, by linarith [sq_sub_le hmv₁ hτ₁]⟩
      · refine ⟨m, le_rfl, ?_⟩
        have hv₁m : v₁ ≤ m := le_of_lt (lt_of_not_ge hmv₁)
        have hmr : m < r := lt_of_not_ge hrm
        have h2am_lt : 2 * α * m < v₀ + Real.sqrt D₁ := mul_lt_of_lt_div h2a_pos hmr
        have hsq_v₁ : (-(2 * α * v₁ - v₀)) ^ 2 ≤ Real.sqrt D₁ ^ 2 := by
          rw [hsqrt1_sq]
          have hv₁_sq := hall_sq v₁ hv₁
          linarith [show (-(2 * α * v₁ - v₀)) ^ 2 = (2 * α * v₁ - v₀) ^ 2 by ring]
        have hneg_le : -(2 * α * v₁ - v₀) ≤ Real.sqrt D₁ :=
          le_of_sq_le_sq_nonneg hsq_v₁ hsqrt1_nonneg
        have h2av₁_le_m : 2 * α * v₁ ≤ 2 * α * m :=
          mul_le_mul_of_nonneg_left hv₁m (le_of_lt h2a_pos)
        have hprod : 0 ≤ (Real.sqrt D₁ - (2 * α * m - v₀)) *
            (Real.sqrt D₁ + (2 * α * m - v₀)) :=
          mul_nonneg (by linarith) (by linarith)
        have hm_sq : (2 * α * m - v₀) ^ 2 ≤ D₁ := by
          have hid : (Real.sqrt D₁ - (2 * α * m - v₀)) *
              (Real.sqrt D₁ + (2 * α * m - v₀)) =
              Real.sqrt D₁ ^ 2 - (2 * α * m - v₀) ^ 2 := by ring
          linarith [hid, hsqrt1_sq]
        have hmm : (m - m) ^ 2 = 0 := by ring
        linarith [hsq1 m]
    rcases hex_ge_m with ⟨v₂, hmv₂, hq₂⟩
    have h4p₂_nonpos : ∀ v : ℝ,
        α ^ 2 * v ^ 2 + (v - m) ^ 2 ≤ α * v₀ * (v - δ) →
        (2 * (1 + α ^ 2) * v - (2 * m + α * v₀)) ^ 2 ≤ D₂ := by
      intro v hv
      have hprod : 4 * (1 + α ^ 2) * (α ^ 2 * v ^ 2 + (v - m) ^ 2 - α * v₀ * (v - δ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith [hsq2 v]
    have hD₂ : 0 ≤ D₂ :=
      le_trans (sq_nonneg (2 * (1 + α ^ 2) * v₂ - (2 * m + α * v₀))) (h4p₂_nonpos v₂ hq₂)
    have hsqrt2_sq : Real.sqrt D₂ ^ 2 = D₂ := Real.sq_sqrt hD₂
    have hsqrt2_nonneg : 0 ≤ Real.sqrt D₂ := Real.sqrt_nonneg D₂
    have hp₂_le_u : ∀ v : ℝ,
        α ^ 2 * v ^ 2 + (v - m) ^ 2 ≤ α * v₀ * (v - δ) → v ≤ u := by
      intro v hv
      have hsq : (2 * (1 + α ^ 2) * v - (2 * m + α * v₀)) ^ 2 ≤ Real.sqrt D₂ ^ 2 := by
        rw [hsqrt2_sq]
        exact h4p₂_nonpos v hv
      have hle : 2 * (1 + α ^ 2) * v - (2 * m + α * v₀) ≤ Real.sqrt D₂ :=
        le_of_sq_le_sq_nonneg hsq hsqrt2_nonneg
      exact le_div_of_mul_le h2a2_pos (by linarith)
    have hmu : m ≤ u := le_trans hmv₂ (hp₂_le_u v₂ hq₂)
    have h2au : 2 * (1 + α ^ 2) * u = 2 * m + α * v₀ + Real.sqrt D₂ :=
      mul_div_eq (2 * m + α * v₀ + Real.sqrt D₂) (2 * (1 + α ^ 2)) h2a2_pos
    constructor
    · refine ⟨m, ?_, ?_⟩
      · rw [abs_of_nonneg hm]
      · have hu_eq :
            4 * (1 + α ^ 2) * (α ^ 2 * u ^ 2 + (u - m) ^ 2 - α * v₀ * (u - δ)) = 0 := by
          rw [hsq2 u, h2au]
          have hsub : 2 * m + α * v₀ + Real.sqrt D₂ - (2 * m + α * v₀) = Real.sqrt D₂ := by ring
          rw [hsub, hsqrt2_sq, sub_self]
        have h4a_ne : (4 * (1 + α ^ 2) : ℝ) ≠ 0 := ne_of_gt (by linarith)
        have hu_zero : α ^ 2 * u ^ 2 + (u - m) ^ 2 - α * v₀ * (u - δ) = 0 :=
          (mul_eq_zero.mp hu_eq).resolve_left h4a_ne
        linarith
    · intro v hv
      by_cases hmv : m ≤ v
      · change ∃ τ : ℝ, |τ| ≤ m ∧ α ^ 2 * v ^ 2 + (v - τ) ^ 2 ≤ α * v₀ * (v - δ) at hv
        rcases hv with ⟨τ, hτ, hq⟩
        exact hp₂_le_u v (by linarith [sq_sub_le hmv hτ])
      · exact le_trans (le_of_lt (lt_of_not_ge hmv)) hmu

end MicromagneticDynamicsLaw.FiniteRoot
