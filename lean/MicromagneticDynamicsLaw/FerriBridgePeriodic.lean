-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeGraph

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

namespace Periodic
open Noether.Cylinder

variable (L : ℝ) [Fact (0 < L)] (h : ℝ)

/-- The two-sublattice medium on ℝ × (ℝ/Lℤ) × (−h/2,h/2).
The projection acts on the full exterior cylinder. The second anisotropy
is written in the antipodal chart. -/
structure Film where
  profile : Profile (sectionMeasure L h)
  exterior : TestSpace (transverse L)
  interior : TestSpace (sectionMeasure L h)
  periodic : PeriodicTests interior
  first : Noether.Material (sectionMeasure L h)
  second : Noether.Material (sectionMeasure L h)
  mixed : Exchange (sectionMeasure L h)
  Jaf : ℝ
  A : Ferri.Material
  B : Ferri.Material
  μ₀ : ℝ
  H : ℝ
  thickness : 0 < h
  exteriorField : ℝ × AddCircle L × ℝ → V
  field_eq : ∀ᵐ p ∂cyl (sectionMeasure L h), exteriorField p = profile.H p
  gradient : ∀ a, ∃ d ∈ exterior.gradientSpace, ∀ᵐ p ∂cyl (transverse L),
    exteriorField (shift a p) - exteriorField p = d p
  divergence : exterior.Solenoidal ((slab L h).induction profile.reference.r exteriorField 1)

variable {L h}

namespace Film
variable (D : Film L h)

def medium : Coupled (sectionMeasure L h) (Space (transverse L)) where
  R := D.profile.reference
  T := D.profile.tails
  D := D.exterior.exterior (slab L h)
  L := D.first
  B := D.second
  A₁₂ := D.mixed
  Jaf := D.Jaf
  M := D.A.M
  N := D.B.M
  μ₀ := D.μ₀

theorem area_eq (hh : 0 < h) : (sectionMeasure L h).real Set.univ = L*h := by
  rw [Measure.real, Cylinder.area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Fact.out : 0 < L).le, ENNReal.toReal_ofReal hh.le]

def params : Parameters D.medium where
  A := D.A
  B := D.B
  H := D.H
  match₁ := rfl
  match₂ := rfl
  area := by rw [area_eq D.thickness]; exact mul_pos Fact.out D.thickness

def drive := 2*(L*h)*D.μ₀*(D.A.M-D.B.M)*D.H

theorem drive_eq : D.params.F = D.drive := by
  rw [Parameters.F, area_eq D.thickness]
  rfl

theorem background : Background D.medium := by
  have hp := D.exterior.difference_of_reference (slab L h) D.profile.reference 1
    D.exteriorField D.field_eq D.gradient D.divergence
  exact ⟨oriented_profile D.profile, D.exterior.covariant_of_poisson
    (slab L h) D.profile.reference 1 hp, shift_continuous L h⟩

abbrev WallPath (L : ℝ) [Fact (0 < L)] (h : ℝ) := Path (sectionMeasure L h)

variable {D} {a b : WallPath L h} {T t : ℝ}

/-- The weak Gilbert equations and regularity data on one finite window. -/
structure Window (D : Film L h) (a b : WallPath L h) (T : ℝ) : Prop where
  pos : 0 < T
  one : Graph D.interior D.profile.reference a T
  two : Graph D.interior D.profile.reference b T
  llg : ∀ᵐ t ∂window T, D.params.WeakLLG D.interior a b t

theorem Window.weak (w : D.Window a b T) : WeakWindow D.params D.interior a b T := by
  have hs := w.one.sphere_everywhere D.profile.tails w.pos
  have hr := w.two.sphere_everywhere D.profile.tails w.pos
  refine ⟨w.pos,w.one.ac,w.two.ac,?_,?_,w.one.velocity,w.two.velocity,
    w.one.layer D.profile.tails w.pos,w.two.layer D.profile.tails w.pos,w.llg⟩
  · unfold Path.spherical
    rw [Set.uIcc_of_le w.pos.le]
    exact hs
  · unfold Path.spherical
    rw [Set.uIcc_of_le w.pos.le]
    exact hr

theorem Window.density (w : D.Window a b T) (ht : t ∈ Set.Icc 0 T) :
    DensityData D.medium (lateral L h) a b t := by
  have hs := w.one.sphere_everywhere D.profile.tails w.pos t ht
  have hr := w.two.sphere_everywhere D.profile.tails w.pos t ht
  have hu := weak_all w.pos w.one.ac w.one.weak t ht
  have hv := weak_all w.pos w.two.ac w.two.weak t ht
  have hx := w.one.grad_int t ht
  have hy := w.two.grad_int t ht
  exact ⟨hs,hr,hx,hy,
    planar_products D.profile D.interior D.periodic (w.one.tail t ht) hs hx hu,
    planar_products D.profile D.interior D.periodic (w.two.tail t ht) hr hy hv⟩

def energy (D : Film L h) (a b : WallPath L h) (t : ℝ) :=
  spatialEnergy D.medium (a.u t) (b.u t) (a.g t) (b.g t)

def tau (D : Film L h) (a b : WallPath L h) (t : ℝ) :=
  deriv (spinEnergy D.medium a b t) 0

theorem Window.torque_eq (w : D.Window a b T) :
    D.tau a b =ᵐ[window T] torque D.medium a b := by
  filter_upwards [show ∀ᵐ t ∂window T, t ∈ Set.Ioc 0 T from ae_restrict_mem measurableSet_Ioc]
    with t ht
  rw [tau, (w.density (Set.Ioc_subset_Icc_self ht)).orbit]
  rfl

end Film
end Periodic

end Bridge

end MicromagneticDynamicsLaw.Ferri
