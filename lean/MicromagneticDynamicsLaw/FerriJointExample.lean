-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriJointAmbient

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriJoint

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace

open Ferri

namespace Bias

variable (S : Type*) [MeasurableSpace S]

/-- The sum of the two axial biases. The ambient gradients are constant
and nonzero, while the projected gradients vanish at the two ends. -/
def ambient : Ambient S where
  Φ := fun p => ⟪axis,p.2.1⟫ + ⟪axis,p.2.2⟫
  G := fun _ => (axis,axis)
  meas := by
    have hc : Continuous (fun p : V × V => ⟪axis,p.1⟫ + ⟪axis,p.2⟫) :=
      (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)
    exact hc.measurable.comp measurable_snd
  grad_meas := measurable_const
  equal_ends := by intro s; exact add_comm _ _
  critical := by
    intro s e h
    rcases h with rfl | rfl <;>
      simp [tangent, inner_neg_left, Ambient.axis_norm]
  C := 1
  nonneg := zero_le_one
  bound := by simp [Prod.norm_def, Ambient.axis_norm]
  lipschitz := by
    intro s m n v z _ _ _ _
    rw [sub_self, norm_zero]
    positivity
  taylor := by
    intro s m n v z _ _ _ _
    simp only [inner_sub_right, add_sub_add_comm, sub_self, abs_zero]
    positivity

def density := (ambient S).excess

theorem value (s : S) (m n : V) :
    (density S).Φ (s,m,n) = ⟪axis,m⟫ + ⟪axis,n⟫ := by
  simp [density, Ambient.excess, ambient, inner_neg_right]

/-- Nonzero on unit spins, equal joint endpoints and unequal layer endpoints. -/
theorem values (s : S) :
    (density S).Φ (s,axis,axis) = 2 ∧
    (density S).Φ (s,axis,-axis) = 0 ∧ (density S).Φ (s,-axis,axis) = 0 ∧
    ⟪axis,axis⟫ ≠ ⟪axis,-axis⟫ := by
  norm_num [value, inner_neg_right, real_inner_self_eq_norm_sq, Ambient.axis_norm]

/-- No pair of the separately normalized layer potentials agrees with
this density on the product of the spheres. -/
theorem outside_separate (s : S) (A B : Anisotropy S) :
    ¬ ∀ m n : V, ‖m‖ = 1 → ‖n‖ = 1 →
      (density S).Φ (s,m,n) = A.Φ s m + B.Φ s (-n) := by
  intro h
  have e := h axis axis Ambient.axis_norm Ambient.axis_norm
  have hx : axis 0 = 0 := by simp [axis]
  have hy : axis 1 = 0 := by simp [axis]
  rw [(values S s).1, (A.pole s axis Ambient.axis_norm hx hy).1,
    (B.pole s (-axis) (by rw [norm_neg,Ambient.axis_norm]) (by simp [hx]) (by simp [hy])).1] at e
  norm_num at e

end Bias

end MicromagneticDynamicsLaw.FerriJoint
