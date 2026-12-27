-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingGilbert

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real
open scoped ContDiff

/-- Rodrigues rotation as a linear isometry of spin space. -/
def spinRotation {z : Vec} (hz : ‖z‖ = 1) (φ : ℝ) : Vec →ₗᵢ[ℝ] Vec where
  toFun v := v + sin φ • cross z v + (1 - cos φ) • cross z (cross z v)
  map_add' a b := by
    have add (v w : Vec) : cross z (v + w) = cross z v + cross z w := by
      simp only [cross, WithLp.ofLp_add, map_add, WithLp.toLp_add]
    rw [add, add, smul_add, smul_add]
    abel
  map_smul' c a := by
    have smul (v : Vec) : cross z (c • v) = c • cross z v := by
      simp only [cross, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]
    rw [smul, smul, RingHom.id_apply]
    module
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (vector_rotation_norm hz v φ)

lemma spinRotation_axis {z : Vec} (hz : ‖z‖ = 1) (φ : ℝ) (v : Vec) :
    ⟪z, spinRotation hz φ v⟫ = ⟪z,v⟫ := by
  change ⟪z, v + sin φ • cross z v + (1 - cos φ) • cross z (cross z v)⟫ = _
  simp [inner_add_right, real_inner_smul_right, cross_left]

variable {Ω : Set Vec}

abbrev Grad (Ω : Set Vec) := Fin 3 → Field (volume.restrict Ω)

/-- Distributional spatial derivatives in all three coordinate directions
on the open magnet. Fields and derivatives belong to L² by construction. -/
def WeakGradient (m : Field (volume.restrict Ω)) (G : Grad Ω) : Prop :=
  ∀ (i : Fin 3) (ψ : Vec → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ x in Ω, ψ x • G i x) =
      -(∫ x in Ω, (fderiv ℝ ψ x (EuclideanSpace.single i 1)) • m x)

variable {m n : Field (volume.restrict Ω)} {G H : Grad Ω}

/-- Constant orthogonal spin transformations commute with the weak gradient.
Neither boundary values nor spatial differentiability of coefficients enter. -/
theorem WeakGradient.transform (h : WeakGradient m G) (L : Vec →ₗᵢ[ℝ] Vec)
    (hn : ∀ᵐ x ∂volume.restrict Ω, n x = L (m x))
    (hh : ∀ i, ∀ᵐ x ∂volume.restrict Ω, H i x = L (G i x)) :
    WeakGradient n H := by
  intro i ψ hd hc hs
  let d (x : Vec) := fderiv ℝ ψ x (EuclideanSpace.single i 1)
  have e1 : (fun x => ψ x • H i x) =ᵐ[volume.restrict Ω] fun x => L (ψ x • G i x) := by
    filter_upwards [hh i] with x hx
    rw [hx, map_smul]
  have e2 : (fun x => d x • n x) =ᵐ[volume.restrict Ω] fun x => L (d x • m x) := by
    filter_upwards [hn] with x hx
    rw [hx, map_smul]
  change (∫ x in Ω, ψ x • H i x) = -(∫ x in Ω, d x • n x)
  rw [integral_congr_ae e1, integral_congr_ae e2, L.integral_comp_comm, L.integral_comp_comm,
    h i ψ hd hc hs, map_neg]

variable [IsFiniteMeasure (volume.restrict Ω)]

/-- Uniqueness in L² follows by testing the difference with compactly
supported smooth scalar functions and applying the fundamental lemma. -/
theorem WeakGradient.unique (ho : IsOpen Ω) (hg : WeakGradient m G)
    (hh : WeakGradient m H) : G = H := by
  funext i
  apply Lp.ext
  let μ : Measure Vec := volume.restrict Ω
  have h1 : LocallyIntegrable (G i) μ :=
    ((Lp.memLp _).integrable (by norm_num)).locallyIntegrable
  have h2 : LocallyIntegrable (H i) μ :=
    ((Lp.memLp _).integrable (by norm_num)).locallyIntegrable
  have he := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((h1.sub h2).locallyIntegrableOn Ω) (by
      intro ψ hψ hc hs
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (h1.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)
        (h2.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)]
      exact sub_eq_zero.mpr ((hg i ψ hψ hc hs).trans (hh i ψ hψ hc hs).symm))
  filter_upwards [he, ae_restrict_mem (μ := volume) ho.measurableSet] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

variable {z : Vec} (hz : ‖z‖ = 1)

/-- Spin rotation preserves spatial H¹ membership in both directions. -/
theorem rotate_weakGradient_iff (φ : ℝ) :
    (∃ H, WeakGradient (rotate hz m φ) H) ↔ ∃ G, WeakGradient m G := by
  let L := spinRotation hz φ
  have hrot : ∀ᵐ x ∂volume.restrict Ω, rotate hz m φ x = L (m x) := rotate_ae hz m φ
  constructor
  · rintro ⟨H, hh⟩
    let R := (L.toLinearIsometryEquiv rfl).symm.toLinearIsometry
    refine ⟨fun i => R.toContinuousLinearMap.compLp (H i), hh.transform R ?_
      (fun i => R.toContinuousLinearMap.coeFn_compLp (H i))⟩
    filter_upwards [hrot] with x hx
    rw [hx]
    exact ((L.toLinearIsometryEquiv rfl).symm_apply_apply (m x)).symm
  · rintro ⟨G, hg⟩
    exact ⟨fun i => L.toContinuousLinearMap.compLp (G i), hg.transform L hrot
      (fun i => L.toContinuousLinearMap.coeFn_compLp (G i))⟩

namespace Local

variable {A K D : Vec → ℝ}

/-- Inhomogeneous exchange, uniaxial anisotropy and local demagnetization
density. The axis z is a unit vector in applications. -/
def density (z : Vec) (A K D : Vec → ℝ)
    (m : Field (volume.restrict Ω)) (G : Grad Ω) (x : Vec) :=
  A x * (∑ i, ‖G i x‖ ^ 2) + K x * (1 - ⟪z, m x⟫ ^ 2) + D x * ⟪z, m x⟫ ^ 2

/-- Essentially bounded coefficients suffice for finite energy. -/
theorem integrable (hA : MemLp A ⊤ (volume.restrict Ω))
    (hK : MemLp K ⊤ (volume.restrict Ω)) (hD : MemLp D ⊤ (volume.restrict Ω)) :
    Integrable (density z A K D m G) (volume.restrict Ω) := by
  have hg : Integrable (fun x => ∑ i, ‖G i x‖ ^ 2) (volume.restrict Ω) := by
    apply integrable_finsetSum
    intro i _
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (G i))).mp (Lp.memLp _)
  have hm : Integrable (fun x => ⟪z, m x⟫ ^ 2) (volume.restrict Ω) :=
    ((Lp.memLp m).continuousLinearMap_comp (innerSL ℝ z)).integrable_sq
  exact ((hg.mul_of_top_right hA).add (((integrable_const (1 : ℝ)).sub hm).mul_of_top_right hK)).add
    (hm.mul_of_top_right hD)

open scoped Classical in
/-- The H¹ energy, extended by zero on L² fields without a weak gradient. -/
def energy (Ω : Set Vec) (z : Vec) (A K D : Vec → ℝ) (m : Field (volume.restrict Ω)) : ℝ :=
  if h : ∃ G, WeakGradient m G then ∫ x in Ω, density z A K D m h.choose x else 0

theorem energy_eq (ho : IsOpen Ω) (h : WeakGradient m G) :
    energy Ω z A K D m = ∫ x in Ω, density z A K D m G x := by
  have he : ∃ G, WeakGradient m G := ⟨G, h⟩
  rw [energy, dite_eq_left he, WeakGradient.unique ho he.choose_spec h]

/-- Exact internal spin symmetry, proved on the weak-gradient model
even for spatially nonconstant material coefficients. -/
theorem invariant (ho : IsOpen Ω) : Invariant hz (energy Ω z A K D) := by
  intro m _ φ
  by_cases hg : ∃ G, WeakGradient m G
  · obtain ⟨G, hG⟩ := hg
    let L := spinRotation hz φ
    let H (i : Fin 3) := L.toContinuousLinearMap.compLp (G i)
    have hr : ∀ᵐ x ∂volume.restrict Ω, rotate hz m φ x = L (m x) := rotate_ae hz m φ
    have hh (i : Fin 3) : ∀ᵐ x ∂volume.restrict Ω, H i x = L (G i x) :=
      L.toContinuousLinearMap.coeFn_compLp _
    have hH : WeakGradient (rotate hz m φ) H := hG.transform L hr hh
    rw [energy_eq ho hH, energy_eq ho hG]
    apply integral_congr_ae
    filter_upwards [hr, ae_all_iff.mpr hh] with x hx hix
    simp only [density, hx, hix, L, spinRotation_axis, LinearIsometry.norm_map]
  · have hn := mt (rotate_weakGradient_iff (m := m) hz φ).mp hg
    rw [energy, energy, dite_eq_right hn, dite_eq_right hg]

/-- The general rotation first variation and the local energy formula
discharge the spin-torque hypothesis in the switching bounds. -/
theorem symmetric {u : Motion (volume.restrict Ω)} {T α γ s : ℝ} (ho : IsOpen Ω)
    (sol : Strong u T α γ s) (law : RotationLaw hz u (energy Ω z A K D) T s) :
    u.Symmetric hz T := symmetry hz sol law (invariant hz ho)

end Local

end MicromagneticDynamicsLaw.Switching
