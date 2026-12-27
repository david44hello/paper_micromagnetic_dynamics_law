-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIAngle
public import MicromagneticDynamicsLaw.DMIBoundary
public import MicromagneticDynamicsLaw.DMISurface
public import MicromagneticDynamicsLaw.DMIFilm
public import MicromagneticDynamicsLaw.DMIPoisson

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Theorems 1.2(b) and 1.2(d).

* `periodic_deriv` differentiates the original DMI density integral.
  `chiral_deriv` works directly on the reduced L² expression.
* `surface_deriv` retains general lateral fluxes. `Strip.strip_deriv`
  evaluates both of them from absolutely continuous coordinate slices.
* `normal_variation`, `twist_boundary`, `wall_robin`, `pure_angles` and `extrema` give
  the boundary signs, compatibility and the attained one-dimensional values.
* `slab_deriv` and `axial_solution` identify the two demagnetizing terms.
* `internal_deriv` below assembles all contributions to the derivative
  of the literal periodic internal energy. `internal_work` identifies it
  with the force pairing under the weak natural boundary condition.
-/

open Noether Noether.Cylinder

section Energy

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (F : Film ν K)

/-- Exchange, excess anisotropy and both unreduced DMI densities. -/
def localDensity (u : Noether.Field ν) (G : Gradient ν) (p : ℝ × S) : ℝ :=
  F.A.A p.2 * (∑ i, ‖G i p‖^2) + F.Φ.density F.R u p + dmiDensity F.Di F.Db F.R u G p

def internal (u : Noether.Field ν) (G : Gradient ν) : ℝ :=
  (∫ p, localDensity F u G p ∂cyl ν) + F.D.stray F.R F.M F.μ₀ u

theorem internal_eq {u : Noether.Field ν} {G : Gradient ν} (hs : OnSphere F.R u)
    (hi : Integrable (dmiDensity F.Di F.Db F.R u G) (cyl ν))
    (he : (∫ p, dmiDensity F.Di F.Db F.R u G p ∂cyl ν) = F.T.chiral F.Di F.Db u G) :
    Integrable (localDensity F u G) (cyl ν) ∧ internal F u G = F.energy u G := by
  have ha : Integrable (fun p => F.A.A p.2 * (∑ i, ‖G i p‖^2)) (cyl ν) := by
    simp_rw [Finset.mul_sum, ← real_inner_self_eq_norm_sq]
    exact integrable_finsetSum _ (fun i _ => (F.A.integral_weight (G i) (G i)).1)
  have hφ := F.Φ.integrable F.T hs
  refine ⟨(ha.add hφ).add hi, ?_⟩
  unfold internal localDensity Film.energy
  rw [integral_add (ha.fun_add hφ) hi, integral_add ha hφ, ← F.A.energy_eq, he]
  rfl

end Energy

variable {L : ℝ} [Fact (0 < L)] {h : ℝ} (P : Profile (sectionMeasure L h))
  (X : TestSpace (transverse L)) (Jt : TestSpace (sectionMeasure L h))
  (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
  (Di Db M μ₀ : ℝ) {u : Noether.Field (sectionMeasure L h)} {G : Gradient (sectionMeasure L h)}
  (hu : Integrable u (cyl (sectionMeasure L h))) (hs : OnSphere P.reference u)
  (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
  (hp : PeriodicTests Jt) (hw : Jt.WeakGradient (P.reference.wall u) G)

include hu hg hp hw

/-- Literal internal energy on the periodic slab along a global
rotation. Neither a boundary force nor a Robin hypothesis is needed
to differentiate this curve. -/
theorem internal_deriv :
    let F := film L h P X A Φ Di Db M μ₀
    (∀ t, Integrable (localDensity F (orbit P.tails hs t) (orbitGrad G t))
       (cyl (sectionMeasure L h))) ∧
    HasDerivAt (fun t => internal F (orbit P.tails hs t) (orbitGrad G t))
      (total F hs G) 0 := by
  let F := film L h P X A Φ Di Db M μ₀
  have he (t : ℝ) := internal_eq F (G := orbitGrad G t) (orbit_unit P.tails hs t)
    (periodic_energy P Jt hu hs hg hp hw Di Db t).2.1
    (periodic_energy P Jt hu hs hg hp hw Di Db t).2.2
  refine ⟨fun t => (he t).1, (total_deriv F hs G).congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun t => (he t).2

/-- Under weak Robin the same explicit sum is the work of the
representing force on the azimuthal test. -/
theorem internal_work {force : ℝ × AddCircle L × ℝ → Vec}
    (hr : (film L h P X A Φ Di Db M μ₀).WeakRobin Jt.jets u G force) :
    let F := film L h P X A Φ Di Db M μ₀
    let μ := cyl (sectionMeasure L h)
    let work := fun p => ⟪force p, (axis P.tails hs).rot p⟫
    Integrable work μ ∧ total F hs G = (∫ p, work p ∂μ) ∧
    HasDerivAt (fun t => internal F (orbit P.tails hs t) (orbitGrad G t))
      (∫ p, work p ∂μ) 0 := by
  let F := film L h P X A Φ Di Db M μ₀
  have ht := total_work F hs (X := Jt) hw hr
  exact ⟨ht.1, ht.2, (internal_deriv P X Jt A Φ Di Db M μ₀ hu hs hg hp hw).2.congr_deriv ht.2⟩

end MicromagneticDynamicsLaw.DMI
