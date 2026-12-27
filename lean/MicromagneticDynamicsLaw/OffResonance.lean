-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.WallLaw
public import MicromagneticDynamicsLaw.Mobility

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : Spin μ}
variable {S α s H v ω D : ℝ}

/-- The longitudinal profile of a rotating traveler need not be a tanh.
Only the end-state jump and translation plus spin rotation enter the phase. -/
theorem Axis.rotating_phase (a : Axis q) (x p : Field μ)
    (hj : ⟪a.axial, x⟫ = -(2*S))
    (he : p = (-v) • x + ω • a.rot) :
    ⟪q.turn x, p⟫ = 2 * S * ω := by
  have ho : ⟪q.turn x,x⟫ = 0 := by rw [real_inner_comm,q.orth]
  rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right,ho,
    q.skew x a.rot,← Axis.axial,hj]
  ring

/-- Off resonance the phase-dependent floor strictly exceeds the
phase-independent one, both at finite and limiting stiffness D. Here
H is the Zeeman load density and H/s = γ₀ H_z. -/
theorem off_resonance (hS : 0 < S) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hD : 0 < D) (hw : ω ≠ H/s/(1+α^2)) :
    let F := 2*S*H
    (α / (1+α^2)) * (F / (s*D)) < floorValue α s F D (2*S*ω) := by
  intro F
  obtain ⟨hl,he⟩ := second_equality α s F D (2*S*ω) ha hs (by unfold F; positivity) hD
  apply lt_of_le_of_ne hl
  intro eq
  have hf := he.mp eq.symm
  apply hw
  unfold F at hf
  have hp : 0 < 1 + α ^ 2 := by positivity
  field_simp at hf ⊢
  linarith

namespace Wall.Path
variable {Y K : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {F : Noether.Film ν K} {T : ℝ} {J : Noether.TestSpace ν} {m : Path ν T}

theorem rotating (h : m.Regular F J) (he : m.Ends)
    (hp : m.p = (-v) • m.x + ω • m.axis.rot)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) (hw : ω ≠ H/s/(1+α^2)) :
    m.phase = 2*m.Sarea*ω ∧ (α / (1+α^2)) * (m.load H / (s*m.stiffness)) <
      floorValue α s (m.load H) m.stiffness m.phase := by
  have hr : m.phase = 2*m.Sarea*ω := m.axis.rotating_phase _ _ (jump h he) hp
  refine ⟨hr,?_⟩
  rw [hr]
  exact off_resonance h.area ha hs hH (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (nonzero h he).1)) hw

end Wall.Path

end MicromagneticDynamicsLaw
