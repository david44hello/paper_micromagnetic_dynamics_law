-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeDensity

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

theorem rotateZ_norm (m : V) (θ : ℝ) : ‖rotateZ m θ‖ = ‖m‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotation_inner]

theorem rotated_grad_ae (g : Gradient ν) (i : Fin 3) (θ : ℝ) :
    ∀ᵐ p ∂cyl ν, rotatedGrad g θ i p = rotateZ (g i p) θ := by
  let r := spinZ ν (g i)
  let rr := spinZ ν r
  filter_upwards [spinZ_ae (g i), spinZ_ae r, Lp.coeFn_add (g i) (turn r rr θ),
    Lp.coeFn_add (Real.sin θ • r) ((1-Real.cos θ) • rr),
    Lp.coeFn_smul (Real.sin θ) r, Lp.coeFn_smul (1-Real.cos θ) rr] with p hr hrr ha hb hc hd
  change (g i + turn r rr θ) p = _
  change r p = _ at hr
  change rr p = _ at hrr
  rw [ha, Pi.add_apply, turn, hb, Pi.add_apply, hc, hd, Pi.smul_apply,
    Pi.smul_apply, hrr, hr]
  exact turn_eq _ _

theorem rotated_grad_int {g : Gradient ν} (hg : ∀ i, Integrable (g i) (cyl ν)) (θ : ℝ)
    (i : Fin 3) : Integrable (rotatedGrad g θ i) (cyl ν) := by
  apply (hg i).mono (Lp.aestronglyMeasurable _)
  filter_upwards [rotated_grad_ae g i θ] with p hp
  rw [hp, rotateZ_norm]

/-- Closure of the planar product rule under fixed linear combinations. -/
theorem derivative_pair {Y : Motion ν}
    {u v f g w h : ℝ × S → ℝ} (hu : Y.L1Derivative u f) (hv : Y.L1Derivative v g)
    (a b : ℝ) (hw : ∀ᵐ p ∂cyl ν, w p = a*u p+b*v p)
    (hh : ∀ᵐ p ∂cyl ν, h p = a*f p+b*g p) : Y.L1Derivative w h := by
  obtain ⟨U,F,hU,hF,hd⟩ := hu
  obtain ⟨V,G,hV,hG,he⟩ := hv
  refine ⟨a • U+b • V, a • F+b • G, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (a • U) (b • V), Lp.coeFn_smul a U, Lp.coeFn_smul b V,
      hU, hV, hw] with p hp ha hb h₁ h₂ h₃
    simp only [hp, Pi.add_apply, ha, hb, Pi.smul_apply, h₁, h₂, h₃, smul_eq_mul]
  · filter_upwards [Lp.coeFn_add (a • F) (b • G), Lp.coeFn_smul a F, Lp.coeFn_smul b G,
      hF, hG, hh] with p hp ha hb h₁ h₂ h₃
    simp only [hp, Pi.add_apply, ha, hb, Pi.smul_apply, h₁, h₂, h₃, smul_eq_mul]
  · simpa only [map_add, map_smul] using! (hd.const_smul a).add (he.const_smul b)

variable [SigmaFinite ν]

theorem rotated_products {R : Reference ν} (T : Tails R) {u : Space ν} {g : Gradient ν}
    {Y : Motion ν} (h : PlanarProducts Y R u g) (θ : ℝ) :
    PlanarProducts Y R (rotated T u θ) (rotatedGrad g θ) := by
  intro i j hi hj
  have h₀ := h i 0 hi (Or.inl rfl)
  have h₁ := h i 1 hi (Or.inr rfl)
  rcases hj with rfl | rfl
  · apply derivative_pair h₀ h₁ (Real.cos θ) (-Real.sin θ)
    · filter_upwards [rotated_ae T u θ] with p hp
      rw [hp]
      simp [rotateZ]
      ring
    · filter_upwards [rotated_ae T u θ, rotated_grad_ae g i θ] with p hp hg
      rw [hp,hg]
      simp [rotateZ]
      ring
  · apply derivative_pair h₀ h₁ (Real.sin θ) (Real.cos θ)
    · filter_upwards [rotated_ae T u θ] with p hp
      rw [hp]
      simp [rotateZ]
      ring
    · filter_upwards [rotated_ae T u θ, rotated_grad_ae g i θ] with p hp hg
      rw [hp,hg]
      simp [rotateZ]
      ring
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

variable {C : Coupled ν K} {a b : Path ν} {t : ℝ}

/-- Integrability and the unrotated directional Sobolev product rules
suffice to identify the literal functional throughout the rotation orbit. -/
structure DensityData (C : Coupled ν K) (Y : Motion ν) (a b : Path ν) (t : ℝ) : Prop where
  sphere₁ : OnSphere C.R (a.u t)
  sphere₂ : OnSphere C.R (b.u t)
  first : ∀ i, Integrable (a.g t i) (cyl ν)
  second : ∀ i, Integrable (b.g t i) (cyl ν)
  rule₁ : PlanarProducts Y C.R (a.u t) (a.g t)
  rule₂ : PlanarProducts Y C.R (b.u t) (b.g t)

def spinEnergy (C : Coupled ν K) (a b : Path ν) (t θ : ℝ) :=
  spatialEnergy C (rotated C.T (a.u t) θ) (rotated C.T (b.u t) θ)
    (rotatedGrad (a.g t) θ) (rotatedGrad (b.g t) θ)

omit [CompleteSpace K] in
theorem DensityData.orbit {Y : Motion ν} (h : DensityData C Y a b t) :
    spinEnergy C a b t = energyAngle C a b t := by
  funext θ
  exact (spatial_eq C (rotated_sphere C.T h.sphere₁ θ) (rotated_sphere C.T h.sphere₂ θ)
    (rotated_grad_int h.first θ) (rotated_grad_int h.second θ)
    (rotated_products C.T h.rule₁ θ) (rotated_products C.T h.rule₂ θ)).2

omit [CompleteSpace K] in
theorem DensityData.energy {Y : Motion ν} (h : DensityData C Y a b t) :
    spatialEnergy C (a.u t) (b.u t) (a.g t) (b.g t) = internal C a b t :=
  (spatial_eq C h.sphere₁ h.sphere₂ h.first h.second h.rule₁ h.rule₂).2

end Bridge

end MicromagneticDynamicsLaw.Ferri
