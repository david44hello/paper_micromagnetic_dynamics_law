-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierPhysicalExterior

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-- Weak Laplacian pairing of a locally integrable potential with a
scalar smooth periodic test having compact support in x and z. -/
def laplaceTest (U : Point L → ℝ) (g : Test L) :=
  ∫ p, U p * ∑ i, ((g.diff i).diff i).val p ∂μ L

/-- Physical reference input of §1, with H = −M∇U, ΔU = ∂z(m_z 1_film).
The two limits are imposed along almost every depth and lateral slice.
The boundedness and all equations are on the entire cylinder.
Neither a field estimate in L² nor symmetry nor uniqueness is required. -/
structure NormalizedPoisson (m : Magnet) (h M : ℝ)
    (U : Point L → ℝ) (H : Point L → Spin) : Prop where
  integrable : LocallyIntegrable U (μ L)
  measurable : AEStronglyMeasurable H (μ L)
  bounded : ∃ B : ℝ, ∀ᵐ p ∂μ L, ‖H p‖ ≤ B
  gradient : ∀ (g : Test L) (i : Fin 3), (∫ p, H p i * g.val p ∂μ L) =
    M * ∫ p, U p * (g.diff i).val p ∂μ L
  equation : ∀ g : Test L, laplaceTest U g =
    -(∫ p, normalCharge m h p * (g.diff 2).val p ∂μ L)
  left : ∀ᵐ s ∂transverse L, Tendsto (fun x => H (x,s)) atBot (𝓝 (-endField h M s.2))
  right : ∀ᵐ s ∂transverse L, Tendsto (fun x => H (x,s)) atTop (𝓝 (endField h M s.2))

namespace NormalizedPoisson

variable {m : Magnet} {h M : ℝ} {U : Point L → ℝ} {H : Point L → Spin}
    (D : NormalizedPoisson m h M U H)

include D

theorem potential : Potential H where
  localInt := by
    obtain ⟨B,hb⟩ := D.bounded
    exact (continuous_const (y := B)).locallyIntegrable.mono D.measurable
      (hb.mono fun _ hp => hp.trans (le_abs_self _))
  bounded := D.bounded
  potential := by
    refine ⟨(-M) • U, D.integrable.smul _, ?_⟩
    intro g i
    rw [D.gradient]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_neg, integral_const_mul, neg_mul, neg_neg]

theorem maxwell : Maxwell m h M H where
  potential := D.potential
  left := D.left
  right := D.right
  sol := by
    intro w hw
    obtain ⟨g,rfl⟩ := (gen_iff w).mp hw
    obtain ⟨hi,he⟩ := induction_test (m := m) (h := h) (M := M) D.potential g
    refine ⟨hi, he.trans ?_⟩
    have hu (i : Fin 3) :
        Integrable (fun p => U p * ((g.diff i).diff i).val p) (μ L) :=
      D.integrable.integrable_smul_right_of_hasCompactSupport
        ((g.diff i).diff i).smooth.continuous ((g.diff i).diff i).compact
    have hp : pairs H g = M * laplaceTest U g := by
      rw [pairs_eq D.potential, laplaceTest]
      simp_rw [Finset.mul_sum, D.gradient]
      rw [integral_finsetSum _ (fun i _ => hu i), Finset.mul_sum]
    rw [hp, D.equation, mul_neg, neg_add_cancel]

/-- Uniqueness of the bounded normalized field, independently of the
additive gauge of the potentials. -/
theorem unique {V : Point L → ℝ} {G : Point L → Spin}
    (E : NormalizedPoisson m h M V G) : H =ᵐ[μ L] G :=
  D.maxwell.unique E.maxwell

theorem reference_properties (hh : 0 < h) :
    MemLp (fun p => H p 0) 2 (cyl (sectionMeasure L h)) ∧
    (∀ᵐ p ∂μ L, H p 1 = 0) ∧
    (∀ᵐ p ∂μ L, H (flipX p) 2 = -H p 2) ∧
    (∀ᵐ p ∂μ L, H p 0 = -M * (sheetField (h/2) (deriv m.z) p.2.2 p.1).re) :=
  ⟨D.maxwell.interior_L2 hh, D.maxwell.reference.lateral, D.maxwell.odd_z,
    D.maxwell.exterior_x hh⟩

end NormalizedPoisson

end Periodic

end MicromagneticDynamicsLaw.Fourier
