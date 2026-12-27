-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidExample
public import MicromagneticDynamicsLaw.EllipsoidIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

open scoped ContDiff

/-! Theorem 1.4(c)(iv). The diagonal model is explicit. Applying it to a
magnetostatic field operator uses only its interior law on uniform spins. -/

variable {N : Demag} {Ω : Set Vec} {μ₀ Ms α γe T a b c : ℝ}
variable {Hd : (Vec → Vec) → Vec → Vec}

/-- The axial torque computed from the spatial stray-field pairing. -/
theorem UniformDemagLaw.torque_derivative (h : UniformDemagLaw Ω N Ms Hd)
    (hΩ : MeasurableSet Ω) (μ₀ : ℝ) {m : Vec} (hm : ‖m‖ = 1) :
    HasDerivAt (fun φ => demagEnergy Ω μ₀ Ms Hd (fun _ => rotate φ m))
      (torque N μ₀ Ms (volume.real Ω) m) 0 := by
  have he (φ : ℝ) := h.energy_eq hΩ μ₀ ((rotate_norm φ m).trans hm)
  simp_rw [he]
  exact Ellipsoid.torque_derivative N μ₀ Ms _ m

/-- All assertions here are conclusions for the displayed spin and field.
The field operator enters the Gilbert equation and the spatial energy pairing. -/
structure Reversal (N : Demag) (Ω : Set Vec) (μ₀ Ms α γe T : ℝ)
    (Hd : (Vec → Vec) → Vec → Vec) : Prop where
  duration : 0 < T
  smooth : ContDiff ℝ ∞ (spin T)
  derivative : ∀ t, HasDerivAt (spin T) (velocity T t) t
  unit : ∀ t, ‖spin T t‖ = 1
  start : spin T 0 = -pole
  finish : spin T T = pole
  polar : angleChange Ω T (uniform (spin T)) = π
  transverse : ∀ t, ⟪spin T t, pulse N Ms α (μ₀ * γe) T t⟫ = 0
  equation : ∀ t, ∀ x ∈ Ω,
    Gilbert (uniform (spin T) t x) (deriv (fun s => uniform (spin T) s x) t) 0
      (uniform (pulse N Ms α (μ₀ * γe) T) t x + Hd (uniform (spin T) t) x)
      0 α 0 (μ₀ * γe) 0
  energy_eq : demagEnergy Ω μ₀ Ms Hd (uniform (spin T) T) -
    demagEnergy Ω μ₀ Ms Hd (uniform (spin T) 0) = 0
  rotation_derivative :
    HasDerivAt (fun φ => demagEnergy Ω μ₀ Ms Hd (fun _ => rotate φ (spin T (T / 2))))
      (μ₀ * Ms ^ 2 * volume.real Ω * (N.Ny - N.Nx) / 2) 0
  symmetry_broken : ∃ φ, demagEnergy Ω μ₀ Ms Hd (fun _ => rotate φ (spin T (T / 2))) ≠
    demagEnergy Ω μ₀ Ms Hd (uniform (spin T) (T / 2))
  cost : impulse N Ω μ₀ Ms α γe T ^ 2 =
    (1 + α ^ 2) / γe ^ 2 * π ^ 2 - 2 * μ₀ * Ms * T / γe * (N.Ny - N.Nx) +
    (μ₀ * Ms * T) ^ 2 / 8 * ((N.Ny - N.Nx) ^ 2 + ((N.Nx + N.Ny) / 2 - N.Nz) ^ 2)
  lower : α / γe * angleChange Ω T (uniform (spin T)) < impulse N Ω μ₀ Ms α γe T
  upper : impulse N Ω μ₀ Ms α γe T < √(1 + α ^ 2) / γe * angleChange Ω T (uniform (spin T))

theorem UniformDemagLaw.reversal (h : UniformDemagLaw Ω N Ms Hd)
    (hΩ : MeasurableSet Ω) (hV : 0 < volume.real Ω) (hN : N.Nx < N.Ny)
    (hμ : 0 < μ₀) (hM : 0 < Ms) (hα : 0 < α) (hγ : 0 < γe) (hT : 0 < T)
    (ht : T < criticalTime N μ₀ Ms γe) : Reversal N Ω μ₀ Ms α γe T Hd := by
  refine ⟨hT, spin_smooth T, spin_derivative T, spin_unit T, spin_start T, spin_end hT,
    full_reversal hV hT, pulse_transverse N Ms α (μ₀ * γe) T,
    fun t _ hx => h.gilbert hμ hγ α T t hx, h.energy_change hΩ μ₀ hT, ?_, ?_,
    triaxial_cost N hV hμ hγ hT Ms α, ?_, ?_⟩
  · rw [← torque_half N μ₀ Ms (volume.real Ω) hT]
    exact h.torque_derivative hΩ μ₀ (spin_unit _ _)
  · obtain ⟨φ, hφ⟩ := breaks_symmetry hN hμ hM hV hT
    refine ⟨φ, ?_⟩
    unfold uniform
    rw [h.energy_eq hΩ μ₀ ((rotate_norm φ _).trans (spin_unit T (T / 2))),
      h.energy_eq hΩ μ₀ (spin_unit T (T / 2))]
    exact hφ
  · rw [full_reversal hV hT]
    exact above_dissipative N hV hμ hγ hT Ms hα.le
  · rw [full_reversal hV hT]
    exact (beats_iff hN hV hμ hM hγ hT α).mpr ht

/-- Pointwise extension of the diagonal model. Only its restriction to
uniform configurations is used. -/
def diagonalField (N : Demag) (Ms : ℝ) (m : Vec → Vec) (x : Vec) : Vec :=
  internal N Ms (m x)

theorem diagonal_law (Ω : Set Vec) (N : Demag) (Ms : ℝ) :
    UniformDemagLaw Ω N Ms (diagonalField N Ms) := fun _ _ _ _ => rfl

/-- Counterexample for every diagonal tensor with Ny > Nx on a body of
positive finite volume, for all sufficiently short positive traversal times. -/
theorem diagonal_counterexample (hΩ : MeasurableSet Ω) (hV : 0 < volume.real Ω)
    (hN : N.Nx < N.Ny) (hμ : 0 < μ₀) (hM : 0 < Ms) (hα : 0 < α) (hγ : 0 < γe) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), Reversal N Ω μ₀ Ms α γe T (diagonalField N Ms) := by
  filter_upwards [Ioo_mem_nhdsGT (criticalTime_pos hN hμ hM hγ)] with T hT
  exact (diagonal_law Ω N Ms).reversal hΩ hV hN hμ hM hα hγ hT.1 hT.2

/-- Ellipsoid with semiaxes a > b and c > 0. The external magnetostatic
input is precisely the uniform interior field law with the semiaxis integrals. -/
theorem ellipsoid_counterexample (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : b < a)
    (hμ : 0 < μ₀) (hM : 0 < Ms) (hα : 0 < α) (hγ : 0 < γe)
    (hfield : UniformDemagLaw (body a b c) (factors a b c) Ms Hd) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), Reversal (factors a b c) (body a b c) μ₀ Ms α γe T Hd := by
  have hN := factors_gap ha hb hc hab
  filter_upwards [Ioo_mem_nhdsGT (criticalTime_pos hN hμ hM hγ)] with T hT
  exact hfield.reversal (body_open a b c).measurableSet (body_volume_pos ha hb hc)
    hN hμ hM hα hγ hT.1 hT.2

/-- The unit-duration example for semiaxes (2,1,3), with the exact tensor. -/
theorem sample_reversal (hfield : UniformDemagLaw (body 2 1 3) (factors 2 1 3) 1 Hd) :
    Reversal (factors 2 1 3) (body 2 1 3) 1 1 (1 / 5) 1 1 Hd :=
  hfield.reversal (body_open 2 1 3).measurableSet
    (body_volume_pos (by norm_num) (by norm_num) (by norm_num))
    (factors_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    zero_lt_one zero_lt_one (by norm_num) zero_lt_one zero_lt_one sample_time

/-- A concrete reversal with no field-operator premise. -/
theorem sample_diagonal :
    Reversal (factors 2 1 3) (body 2 1 3) 1 1 (1 / 5) 1 1 (diagonalField (factors 2 1 3) 1) :=
  sample_reversal (diagonal_law _ _ _)

end MicromagneticDynamicsLaw.Ellipsoid
