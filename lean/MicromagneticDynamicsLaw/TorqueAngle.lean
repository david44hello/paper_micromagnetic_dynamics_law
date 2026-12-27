-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.TorqueAngle

theorem torque_max (Di Db : ℝ) :
    IsGreatest (Set.range (fun φ : ℝ => -Di * Real.sin φ + Db * Real.cos φ))
      (Real.sqrt (Di^2 + Db^2)) := by
  constructor
  · by_cases h0 : Di = 0 ∧ Db = 0
    · rcases h0 with ⟨rfl, rfl⟩
      exact ⟨0, by simp⟩
    · have hpos : 0 < Di ^ 2 + Db ^ 2 := by
        by_cases hDi : Di = 0
        · have hDb : Db ≠ 0 := fun hDb => h0 ⟨hDi, hDb⟩
          have : 0 < Db ^ 2 := sq_pos_iff.mpr hDb
          linarith [sq_nonneg Di]
        · have : 0 < Di ^ 2 := sq_pos_iff.mpr hDi
          linarith [sq_nonneg Db]
      let r : ℝ := Real.sqrt (Di ^ 2 + Db ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_sq : r ^ 2 = Di ^ 2 + Db ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      have habs_Db : |Db| ≤ r := by
        calc
          |Db| = Real.sqrt (Db ^ 2) := by rw [Real.sqrt_sq_eq_abs]
          _ ≤ Real.sqrt (Di ^ 2 + Db ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Di])
      have hDb_bounds : -r ≤ Db ∧ Db ≤ r := abs_le.mp habs_Db
      have hc_le : Db / r ≤ 1 := by
        have h1 : 0 ≤ (r - Db) / r := div_nonneg (by linarith [hDb_bounds.2]) (le_of_lt hr_pos)
        have h2 : (r - Db) / r = 1 - Db / r := by rw [sub_div, div_self hr_ne]
        linarith
      have hc_ge : -1 ≤ Db / r := by
        have h1 : 0 ≤ (Db + r) / r := div_nonneg (by linarith [hDb_bounds.1]) (le_of_lt hr_pos)
        have h2 : (Db + r) / r = Db / r + 1 := by rw [add_div, div_self hr_ne]
        linarith
      let θ : ℝ := Real.arccos (Db / r)
      have hcos_θ : Real.cos θ = Db / r := Real.cos_arccos hc_ge hc_le
      have h1 : 1 - (Db / r) ^ 2 = (Di / r) ^ 2 := by
        have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
        calc
          1 - (Db / r) ^ 2 = r ^ 2 / r ^ 2 - Db ^ 2 / r ^ 2 := by
            rw [div_self hr2_ne, div_pow]
          _ = (r ^ 2 - Db ^ 2) / r ^ 2 := by rw [sub_div]
          _ = Di ^ 2 / r ^ 2 := by rw [hr_sq, add_sub_cancel_right]
          _ = (Di / r) ^ 2 := by rw [div_pow]
      have hsin_θ : Real.sin θ = |Di| / r := by
        change Real.sin (Real.arccos (Db / r)) = |Di| / r
        rw [Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
      by_cases hDi : 0 ≤ Di
      · refine ⟨-θ, ?_⟩
        have hsin : Real.sin (-θ) = -(Di / r) := by
          rw [Real.sin_neg, hsin_θ, abs_of_nonneg hDi]
        have hcos : Real.cos (-θ) = Db / r := by
          rw [Real.cos_neg, hcos_θ]
        calc
          -Di * Real.sin (-θ) + Db * Real.cos (-θ)
              = -Di * -(Di / r) + Db * (Db / r) := by rw [hsin, hcos]
          _ = (Di ^ 2 + Db ^ 2) / r := by simp only [div_eq_mul_inv]; ring
          _ = r ^ 2 / r := by rw [hr_sq]
          _ = r := (div_eq_iff hr_ne).mpr (by ring)
      · refine ⟨θ, ?_⟩
        have hsin : Real.sin θ = -Di / r := by
          rw [hsin_θ, abs_of_neg (not_le.mp hDi)]
        calc
          -Di * Real.sin θ + Db * Real.cos θ
              = -Di * (-Di / r) + Db * (Db / r) := by rw [hsin, hcos_θ]
          _ = (Di ^ 2 + Db ^ 2) / r := by simp only [div_eq_mul_inv]; ring
          _ = r ^ 2 / r := by rw [hr_sq]
          _ = r := (div_eq_iff hr_ne).mpr (by ring)
  · intro y hy
    rcases hy with ⟨φ, rfl⟩
    have hsq : (-Di * Real.sin φ + Db * Real.cos φ) ^ 2 +
        (Di * Real.cos φ + Db * Real.sin φ) ^ 2 = Di ^ 2 + Db ^ 2 := by
      calc
        (-Di * Real.sin φ + Db * Real.cos φ) ^ 2 + (Di * Real.cos φ + Db * Real.sin φ) ^ 2
            = (Di ^ 2 + Db ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
        _ = (Di ^ 2 + Db ^ 2) * 1 := by rw [Real.sin_sq_add_cos_sq]
        _ = Di ^ 2 + Db ^ 2 := by ring
    have hle : (-Di * Real.sin φ + Db * Real.cos φ) ^ 2 ≤ Di ^ 2 + Db ^ 2 := by
      linarith [sq_nonneg (Di * Real.cos φ + Db * Real.sin φ)]
    calc
      -Di * Real.sin φ + Db * Real.cos φ
          ≤ |-Di * Real.sin φ + Db * Real.cos φ| := le_abs_self _
      _ = Real.sqrt ((-Di * Real.sin φ + Db * Real.cos φ) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (Di ^ 2 + Db ^ 2) := Real.sqrt_le_sqrt hle

theorem torque_abs (Di Db φ : ℝ) :
    |-Di * Real.sin φ + Db * Real.cos φ| ≤ Real.sqrt (Di^2 + Db^2) := by
  have hsq : (-Di * Real.sin φ + Db * Real.cos φ) ^ 2 +
      (Di * Real.cos φ + Db * Real.sin φ) ^ 2 = Di ^ 2 + Db ^ 2 := by
    calc
      (-Di * Real.sin φ + Db * Real.cos φ) ^ 2 + (Di * Real.cos φ + Db * Real.sin φ) ^ 2
          = (Di ^ 2 + Db ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = (Di ^ 2 + Db ^ 2) * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = Di ^ 2 + Db ^ 2 := by ring
  have hle : (-Di * Real.sin φ + Db * Real.cos φ) ^ 2 ≤ Di ^ 2 + Db ^ 2 := by
    linarith [sq_nonneg (Di * Real.cos φ + Db * Real.sin φ)]
  calc
    |-Di * Real.sin φ + Db * Real.cos φ|
        = Real.sqrt ((-Di * Real.sin φ + Db * Real.cos φ) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (Di ^ 2 + Db ^ 2) := Real.sqrt_le_sqrt hle

end MicromagneticDynamicsLaw.TorqueAngle
