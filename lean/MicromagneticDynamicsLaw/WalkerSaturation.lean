-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Walker
public import MicromagneticDynamicsLaw.Mobility
public import MicromagneticDynamicsLaw.Envelope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Walker

open Real MicromagneticDynamicsLaw.Fourier

/-- The stiffness, width and phase-slip densities of the explicit family. -/
theorem densities (Δ α ω y a : ℝ) :
    let x := -(1/Δ) • meridian y a
    let p := velocity α ω y a
    ‖x‖ ^ 2 = sech y ^ 2 / Δ ^ 2 ∧
    1 - (wall y a 2)^2 = sech y ^ 2 ∧
    ⟪J (wall y a) x,p⟫ = ω * (sech y ^ 2 / Δ) ∧
    ⟪ez,p⟫ = (α * ω) * sech y ^ 2 := by
  dsimp only
  have he : ⟪eta y a, meridian y a⟫ = 0 := by
    rw [← rotate_eta, real_inner_comm, J_orth]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, meridian_sq]; ring
  · simp [wall, radial, ex, ey, ez, EuclideanSpace.single, sech_sq]
  · rw [velocity, map_smul, rotate_meridian, real_inner_smul_left, inner_neg_left,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, he,
      real_inner_self_eq_norm_sq, eta_sq]
    ring
  · simp [velocity, eta, meridian, lateral, radial, ex, ey, ez, EuclideanSpace.single,
      dot_eq]

/-- Per unit cross section, independent of the instantaneous shift and phase. -/
theorem integrated (Δ α ω c a : ℝ) (hd : 0 < Δ) :
    let m := fun x => wall ((x-c)/Δ) a
    let p := fun x => velocity α ω ((x-c)/Δ) a
    let u := fun x => -(1/Δ) • meridian ((x-c)/Δ) a
    (∫ x, ‖u x‖ ^ 2) = 2/Δ ∧
    (∫ x, (1 - (m x 2)^2)) = 2*Δ ∧
    (∫ x, ⟪J (m x) (u x), p x⟫) = 2*ω ∧
    (∫ x, ⟪ez,p x⟫) / 2 = α*ω*Δ := by
  have hmass : (∫ x, sech ((x-c)/Δ)^2) = 2*Δ := by
    simpa only [Fourier.envelope] using (integral_sub_right_eq_self (fun x => Fourier.envelope Δ x ^ 2) c).trans
      (envelope_sq_mass hd)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [fun y => (densities Δ α ω y a).1]
    rw [integral_div, hmass]
    field_simp
  · simp_rw [fun y => (densities Δ α ω y a).2.1]
    exact hmass
  · simp_rw [fun y => (densities Δ α ω y a).2.2.1]
    rw [integral_const_mul, integral_div, hmass, mul_div_cancel_right₀ _ hd.ne', mul_comm]
  · simp_rw [fun y => (densities Δ α ω y a).2.2.2]
    rw [integral_const_mul, hmass]
    ring

/-- The pure uniaxial Walker family realizes the common precessional
mobility floor and zero-capacity ceiling. -/
theorem endpoints (Δ α γ H s S : ℝ) (hd : 0 < Δ) (ha : 0 < α) (hg : 0 < γ)
    (hh : 0 < H) (hs : 0 < s) (hS : 0 < S) :
    let ω := γ * H / (1 + α^2)
    let F := 2*S*s*γ*H
    let v := α*ω*Δ
    let P := 2*S*ω
    let D := 2*S/Δ
    let b := γ*H*Δ
    s*P = F/(1+α^2) ∧ v = floorValue α s F D P ∧
    v = α/(1+α^2) * (F/(s*D)) ∧ v = envelope α b 0 := by
  dsimp only
  have h0 : 0 < 1 + α^2 := by positivity
  have h1 : s * (2 * S * (γ * H / (1 + α ^ 2))) = 2*S*s*γ*H / (1+α^2) := by ring
  have h2 : α * (γ * H / (1 + α ^ 2)) * Δ =
      α / (1 + α ^ 2) * (2 * S * s * γ * H / (s * (2 * S / Δ))) := by
    field_simp
  exact ⟨h1, by rw [floorValue, h1, sub_self]; simpa using h2, h2, by
    rw [MicromagneticDynamicsLaw.envelope, ite_eq_right (by rw [mul_zero]; exact not_le_of_gt (by positivity))]
    simp only [mul_zero, zero_add, add_zero, show (0:ℝ)^2 = 0 by norm_num, sub_zero]
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
    field_simp
    ring⟩

end MicromagneticDynamicsLaw.Walker
