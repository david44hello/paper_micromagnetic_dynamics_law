-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriTrajectory

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Type*}

abbrev Energy (Ω : Type*) := (Ω → V) → (Ω → V) → ℝ

def rotation (m : Ω → V) (θ : ℝ) (y : Ω) := rotateZ (m y) θ

def orbit (E : Energy Ω) (m n : Ω → V) (θ : ℝ) :=
  E (rotation m θ) (rotation n θ)

def azimuthalTorque (E : Energy Ω) (m n : Ω → V) := deriv (orbit E m n) 0

theorem rotation_inner (m n : V) (θ : ℝ) : ⟪rotateZ m θ,rotateZ n θ⟫ = ⟪m,n⟫ := by
  simp [rotateZ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  linear_combination (m 0*n 0+m 1*n 1)*Real.sin_sq_add_cos_sq θ

variable [MeasurableSpace Ω] {μ : Measure Ω}

def antiferromagnetic (μ : Measure Ω) (J : Ω → ℝ) : Energy Ω :=
  fun m n => ∫ y, J y * (1 + ⟪m y,n y⟫) ∂μ

/-- Vanishing of the entire exchange contribution by finite simultaneous
rotation invariance, with even a spatially varying coupling. -/
theorem antiferromagnetic_orbit (m n : Ω → V) (J : Ω → ℝ) :
    orbit (antiferromagnetic μ J) m n = fun _ => antiferromagnetic μ J m n := by
  funext θ
  unfold orbit rotation antiferromagnetic
  simp_rw [rotation_inner]

theorem antiferromagnetic_zero (m n : Ω → V) (J : Ω → ℝ) :
    azimuthalTorque (antiferromagnetic μ J) m n = 0 := by
  unfold azimuthalTorque
  rw [antiferromagnetic_orbit, deriv_const]

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Local representation of the internal energy on pairs of perturbations. -/
def chart (E : Energy Ω) (m n : Ω → V) (i : K →L[ℝ] Slice.Space μ) : K × K → ℝ :=
  fun u => E (fun y => m y + i u.1 y) (fun y => n y + i u.2 y)

/-- Evaluating the Fréchet differential on the rotation generators computes
the derivative of the genuine, simultaneously rotated energy. -/
theorem torque_derivative {E : Energy Ω} {m n : Ω → V}
    {q l : Slice (Slice.Space μ)} {i : K →L[ℝ] Slice.Space μ}
    {G : K × K →L[ℝ] ℝ} {tan : K × K → Prop} {r s rr ss : K}
    (congr : ∀ {u v u' v' : Ω → V}, u =ᵐ[μ] u' → v =ᵐ[μ] v' → E u v = E u' v')
    (hq : q.Represents m) (hl : l.Represents n)
    (h : Differential q l i (chart E m n i) G tan)
    (hr : i r = q.r) (hs : i s = l.r) (ht : tan (r,s))
    (hrr : ∀ᵐ y ∂μ, i rr y = cross axis (q.r y))
    (hss : ∀ᵐ y ∂μ, i ss y = cross axis (l.r y)) :
    HasDerivAt (orbit E m n) (q.torque + l.torque) 0 := by
  apply (h.torque rr ss hr hs ht).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro θ
  unfold chart orbit
  simp only [turn, map_add, map_smul, hr, hs]
  exact (congr (turn_field hq hrr θ) (turn_field hl hss θ)).symm

namespace Flow
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Flow (Slice.Space (cylinder ν))} {m n : Magnet Y} {T : ℝ}

def torqueOf (E : Energy (Y × ℝ)) (m n : Magnet Y) (t : ℝ) :=
  azimuthalTorque E (m t) (n t)

def dragOf (a b : Material) (ν : Measure Y) (m n : Magnet Y) (t : ℝ) :=
  Dα a b
    (∫ y, ⟪cross axis (m t y),deriv (fun r => m r y) t⟫ ∂cylinder ν)
    (∫ y, ⟪cross axis (n t y),deriv (fun r => n r y) t⟫ ∂cylinder ν)

omit [IsFiniteMeasure ν] in
/-- The L² drag is exactly the sum of the two weighted spatial integrals. -/
theorem FieldWindow.drag (h : f.FieldWindow m n T) :
    avg T f.drag = avg T (dragOf f.a f.b ν m n) := by
  apply avg_congr
  filter_upwards [h.first, h.second] with t ht hu
  unfold Flow.drag dragOf
  rw [ht.azimuth, hu.azimuth]

theorem FieldWindow.rotation_balance (h : f.FieldWindow m n T)
    {E : Energy (Y × ℝ)}
    (he : ∀ᵐ t ∂window T, HasDerivAt (orbit E (m t) (n t)) (f.τ t) 0) :
    2*f.S*(f.a.s*avg T f.v₁ - f.b.s*avg T f.v₂) =
      avg T (torqueOf E m n) + avg T (dragOf f.a f.b ν m n) := by
  have eq : avg T f.τ = avg T (torqueOf E m n) :=
    avg_congr (he.mono fun _ ht => ht.deriv.symm)
  rw [← eq, ← h.drag]
  exact h.onWindow.spin

end Flow

end MicromagneticDynamicsLaw.Ferri
