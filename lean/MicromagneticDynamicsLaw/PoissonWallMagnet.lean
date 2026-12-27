-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.PoissonWall
public import MicromagneticDynamicsLaw.FourierNormalize

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.PoissonWall

open Real Noether Fourier.Periodic
open scoped ContDiff

/-- The constant tails in the periodic reference profile imply all the
scalar extension properties as soon as the normal component is C². -/
theorem magnet_properties (m : Magnet) (hf : ContDiff ℝ 2 m.z) : Properties m.z := by
  apply properties_of_tails hf (R := m.width)
  · intro x hx
    simp [Magnet.z, m.left x hx, ez, EuclideanSpace.single]
  · intro x hx
    simp [Magnet.z, m.right x hx, ez, EuclideanSpace.single]

/-- The §1 reference spin with the smooth scalar wall as its normal component. -/
def wallSpin (x : ℝ) : Spin :=
  √(1 - wall x ^ 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + wall x • ez

theorem wallSpin_smooth : ContDiff ℝ ∞ wallSpin :=
  (wall_transverse_smooth.smul contDiff_const).add (wall_smooth.smul contDiff_const)

@[simp] theorem wallSpin_z (x : ℝ) : wallSpin x 2 = wall x := by
  simp [wallSpin, ez, EuclideanSpace.single]

theorem wallSpin_unit (x : ℝ) : ‖wallSpin x‖ = 1 := by
  rw [wallSpin, wall_transverse]
  simp [ez, EuclideanSpace.norm_eq, Fin.sum_univ_succ,
    EuclideanSpace.single, wall, cos_sq_add_sin_sq]

/-- An explicit smooth periodic reference profile of width one. -/
def wallMagnet : Magnet where
  r := wallSpin
  cont := wallSpin_smooth.continuous
  unit := wallSpin_unit
  r_x := by intro x; simp [wallSpin, ez, EuclideanSpace.single]
  r_z := by intro x; simp [wall_odd]
  width := 1
  positive := one_pos
  left := by intro x hx; simp [wallSpin, wall_left x hx]
  right := by intro x hx; simp [wallSpin, wall_right x hx]
  reg := by
    simp_rw [wallSpin_z]
    exact wall_smooth.of_le (by simp)

@[simp] theorem wallMagnet_z : wallMagnet.z = wall :=
  funext wallSpin_z

/-- The scalar construction has a witness in the periodic reference class,
with a nonzero horizontal derivative on every slice. -/
theorem exists_magnet :
    ∃ m : Magnet, ContDiff ℝ ∞ m.r ∧ ContDiff ℝ ∞ m.z ∧ Properties m.z ∧
      ∀ s, ∃ x, Q (deriv m.z) x s ≠ 0 := by
  refine ⟨wallMagnet, wallSpin_smooth, ?_⟩
  rw [wallMagnet_z]
  exact ⟨wall_smooth, wall_properties, wall_properties.nonzeroX⟩

end MicromagneticDynamicsLaw.PoissonWall
