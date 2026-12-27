-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsTorus
public import MicromagneticDynamicsLaw.DynamicsWave

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-!
# Theorem 1.3(a). Topological transport of a smooth unit magnetization

A point is (t,z,x,y). The three area components in directions XY, YT and TX
are the density and the two planar currents. All derivatives are actual Fréchet
derivatives evaluated on coordinate vectors. The planar lift on a periodic slab
has two independent periods. A spatial integral on that lift uses one cell.

The slab theorem derives the cutoff error limit from space-time square integrability.
The periodic theorem retains the face terms before unfolding. The example
`Wave.motion` has nonzero charge and a stationary single-cell moment.
-/

variable {m : Event → Spin} {h a b : ℝ}

theorem current_y (m : Event → Spin) (p : Event) :
    area m T X p = -(4 * Real.pi)⁻¹ * triple (m p) (D X m p) (D T m p) := by
  rw [area, triple_swap, mul_neg, neg_mul]

/-- Pointwise continuity, written using ordinary partial derivatives on coordinate lines. -/
theorem theorem_1_3_a_pointwise (H : SmoothSlab m h a b) {t z x y : ℝ}
    (ht : t ∈ Icc a b) (hz : z ∈ layer h) :
    deriv (fun r => area m X Y (r,z,x,y)) t +
    deriv (fun r => area m Y T (t,z,r,y)) x +
    deriv (fun r => area m T X (t,z,x,r)) y = 0 := by
  have hp : (t,z,x,y) ∈ cylinder h a b := ⟨ht,hz,mem_univ _⟩
  have hf (v w : Event) :=
    (smooth_area_at (H.smooth _ hp) v w).differentiableAt (by simp)
  have dt : HasDerivAt (fun r => area m X Y (r,z,x,y)) (D T (area m X Y) (t,z,x,y)) t :=
    (hf X Y).hasFDerivAt.comp_hasDerivAt t
      (l := area m X Y) (l' := fderiv ℝ (area m X Y) (t,z,x,y))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (z,x,y)))
  have dx : HasDerivAt (fun r => area m Y T (t,z,r,y)) (D X (area m Y T) (t,z,x,y)) x :=
    (hf Y T).hasFDerivAt.comp_hasDerivAt x
      (l := area m Y T) (l' := fderiv ℝ (area m Y T) (t,z,x,y))
      ((hasDerivAt_const x t).prodMk ((hasDerivAt_const x z).prodMk
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))))
  have dy : HasDerivAt (fun r => area m T X (t,z,x,r)) (D Y (area m T X) (t,z,x,y)) y :=
    (hf T X).hasFDerivAt.comp_hasDerivAt y
      (l := area m T X) (l' := fderiv ℝ (area m T X) (t,z,x,y))
      ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y z).prodMk
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))))
  rw [dt.deriv, dx.deriv, dy.deriv]
  exact H.pointwise hp

/-- The unfolded velocity is the integrated current divided by the conserved total charge.
The Pontryagin vector is the positive quarter-turn of this velocity times 4πQh. -/
def GuidingLaw (m : Event → Spin) (μ : Measure Space) (h Q t : ℝ) : Prop :=
  let v := velocity m μ h Q t
  flux m μ t = (h*Q) • v ∧ Ptop m μ t = (4*Real.pi*Q*h) • (-v.2,v.1)

theorem theorem_1_3_a_guiding (H : SmoothSlab m h a b) {S : Set Space}
    (hs : MeasurableSet S) (hS : S ⊆ slab h) {t Q : ℝ} (ht : t ∈ Icc a b) (hQ : Q ≠ 0) :
    GuidingLaw m (volume.restrict S) h Q t := by
  refine ⟨?_, H.guiding hs hS hQ ht⟩
  rw [velocity, smul_smul, mul_inv_cancel₀ (mul_ne_zero H.thickness.ne' hQ), one_smul]

/-- On the unbounded slab the first moment is absolutely continuous, with its increment
given by the time integral of the total current. Continuous flux gives the derivative
throughout the closed interval in the relative sense. Neutral textures are included. -/
theorem theorem_1_3_a_slab (H : SmoothSlab m h a b) (A : FiniteEnergy m h a b)
    (hT : ∀ t ∈ Icc a b, MemLp (fun p => D T m (t,p)) 2 (volume.restrict (slab h))) :
    let μ := volume.restrict (slab h)
    let Q := number m μ h a
    (∀ t ∈ Icc a b, SliceIntegrable m μ t ∧ number m μ h t = Q ∧
      (Q ≠ 0 → GuidingLaw m μ h Q t)) ∧
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      dipole m μ t - dipole m μ s = ∫ r in s..t, flux m μ r) ∧
    AbsolutelyContinuousOnInterval (dipole m μ) a b ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (dipole m μ) (flux m μ t) t) ∧
    (ContinuousOn (flux m μ) (Icc a b) → ∀ t ∈ Icc a b,
      HasDerivWithinAt (dipole m μ) (flux m μ t) (Icc a b) t) := by
  have ht := H.transport A
  exact ⟨fun t hs => ⟨H.slice_integrable A hs (hT t hs), H.conserved A hs,
      theorem_1_3_a_guiding H (slab_measurable h) Subset.rfl hs⟩,
    fun _ _ h₁ h₂ h₃ => ht.increment h₁ h₂ h₃, ht.ac, ht.ae_derivative,
    fun hc _ hs => ht.within_derivative hc hs⟩

/-- On a periodic slab the single-cell derivative contains the negative seam flux.
After adding the accumulated crossings the derivative equals the integrated current,
and division by the nonzero total charge gives the guiding velocity. -/
theorem theorem_1_3_a_torus (H : SmoothSlab m h a b) {B : Box} (P : PeriodicCell m B) :
    let μ := volume.restrict (B.cell h)
    let Q := number m μ h a
    ∀ t ∈ Icc a b, SliceIntegrable m μ t ∧ number m μ h t = Q ∧
    HasDerivWithinAt (dipole m μ) (flux m μ t - seamFlux m B h t) (Icc a b) t ∧
    HasDerivWithinAt (unfoldedDipole m B h a) (flux m μ t) (Icc a b) t ∧
    (Q ≠ 0 → GuidingLaw m μ h Q t ∧
      HasDerivWithinAt (fun r => (h*Q)⁻¹ • unfoldedDipole m B h a r)
        (velocity m μ h Q t) (Icc a b) t) := by
  intro μ Q t ht
  have hd := H.unfolded_derivative P ht
  exact ⟨H.cell_integrable B ht, H.periodic_conserved P ht, H.cell_derivative P ht, hd,
    fun hQ => ⟨theorem_1_3_a_guiding H (B.compact h).measurableSet (B.subset_slab h) ht hQ,
      hd.const_smul ((h*Q)⁻¹)⟩⟩

/-- In the charged case the ordinary first moment divided by hQ is a guiding center
on the unbounded slab. Its velocity agrees with the unfolded definition. -/
theorem theorem_1_3_a_slab_center (H : SmoothSlab m h a b) (A : FiniteEnergy m h a b)
    {Q : ℝ} (hQ : Q ≠ 0) (hQa : number m (volume.restrict (slab h)) h a = Q) :
    let μ := volume.restrict (slab h)
    let C := fun r => (h*Q)⁻¹ • dipole m μ r
    (∀ t ∈ Icc a b, number m μ h t = Q ∧ GuidingLaw m μ h Q t) ∧
    AbsolutelyContinuousOnInterval C a b ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt C (velocity m μ h Q t) t) ∧
    (ContinuousOn (flux m μ) (Icc a b) → ∀ t ∈ Ioo a b,
      HasDerivAt C (velocity m μ h Q t) t) := by
  intro μ C
  have ht := H.transport A
  refine ⟨fun _ hs => ⟨(H.conserved A hs).trans hQa,
    theorem_1_3_a_guiding H (slab_measurable h) Subset.rfl hs hQ⟩,
    ht.ac.const_smul ((h*Q)⁻¹), ?_, ?_⟩
  · filter_upwards [ht.ae_derivative] with t hd using hd.const_smul ((h*Q)⁻¹)
  · exact fun hc _ hs => (ht.derivative hc hs).const_smul ((h*Q)⁻¹)

end MicromagneticDynamicsLaw.Dynamics
