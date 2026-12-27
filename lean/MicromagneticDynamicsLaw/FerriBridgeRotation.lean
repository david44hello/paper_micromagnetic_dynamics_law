-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeCore

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- A fixed bounded operator on L², with no constant axial field required
to belong to that space. -/
def spinZ (ν : Measure S) : Space ν →L[ℝ] Space ν :=
  (J axis).toContinuousLinearMap.compLpL 2 (cyl ν)

theorem spinZ_ae (u : Space ν) :
    ∀ᵐ p ∂cyl ν, spinZ ν u p = cross axis (u p) :=
  (J axis).toContinuousLinearMap.coeFn_compLp u

variable {R : Reference ν}

def az (T : Tails R) (u : Space ν) := spinZ ν (T.core + u)

theorem az_ae (T : Tails R) (u : Space ν) :
    ∀ᵐ p ∂cyl ν, az T u p = cross axis (R.wall u p) := by
  filter_upwards [spinZ_ae (T.core+u), Lp.coeFn_add T.core u, T.core_eq] with p hz ha hc
  unfold az
  rw [hz, ha, Pi.add_apply, ← hc]
  ext i
  fin_cases i <;> simp [cross, axis, cross_apply, Reference.wall, T.axis_x, T.axis_y]

def rotated (T : Tails R) (u : Space ν) (θ : ℝ) :=
  u + turn (az T u) (spinZ ν (az T u)) θ

def rotatedGrad (g : Gradient ν) (θ : ℝ) : Gradient ν :=
  fun i => g i + turn (spinZ ν (g i)) (spinZ ν (spinZ ν (g i))) θ

@[simp] theorem rotated_zero (T : Tails R) (u : Space ν) : rotated T u 0 = u := by
  simp [rotated, turn]

@[simp] theorem rotatedGrad_zero (g : Gradient ν) : rotatedGrad g 0 = g := by
  funext i
  simp [rotatedGrad, turn]

theorem rotated_ae (T : Tails R) (u : Space ν) (θ : ℝ) :
    ∀ᵐ p ∂cyl ν, R.wall (rotated T u θ) p = rotateZ (R.wall u p) θ := by
  let r := az T u
  let rr := spinZ ν r
  filter_upwards [az_ae T u, spinZ_ae r, Lp.coeFn_add u (turn r rr θ),
    Lp.coeFn_add (Real.sin θ • r) ((1-Real.cos θ) • rr),
    Lp.coeFn_smul (Real.sin θ) r, Lp.coeFn_smul (1-Real.cos θ) rr] with p hr hrr ha hb hc hd
  change R.r p + (u + turn r rr θ) p = _
  change r p = _ at hr
  change rr p = _ at hrr
  rw [ha, Pi.add_apply, ← add_assoc, turn, hb, Pi.add_apply, hc, hd, Pi.smul_apply,
    Pi.smul_apply, hrr, hr]
  exact turn_eq (R.wall u p) θ

theorem rotated_sphere (T : Tails R) {u : Space ν} (h : OnSphere R u) (θ : ℝ) :
    OnSphere R (rotated T u θ) := by
  filter_upwards [h, rotated_ae T u θ] with p hp he
  rw [he, ← hp]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotation_inner]

theorem rotated_deriv (T : Tails R) (u : Space ν) (g : Gradient ν) :
    StrongDerivative (rotated T u) (rotatedGrad g) (az T u) (fun i => spinZ ν (g i)) 0 :=
  ⟨(turn_deriv _ _).const_add u, fun i => (turn_deriv _ _).const_add (g i)⟩

theorem spinZ_components (u : Space ν) :
    component 0 (spinZ ν u) = -component 1 u ∧
    component 1 (spinZ ν u) = component 0 u ∧ component 2 (spinZ ν u) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [component_ae 0 (spinZ ν u), Lp.coeFn_neg (component 1 u),
      component_ae 1 u, spinZ_ae u] with p h h' hu hz
    rw [h, h', Pi.neg_apply, hu, hz]
    simp [cross, axis, cross_apply]
  · apply Lp.ext
    filter_upwards [component_ae 1 (spinZ ν u), component_ae 0 u, spinZ_ae u] with p h hu hz
    rw [h, hu, hz]
    simp [cross, axis, cross_apply]
  · apply Lp.ext
    filter_upwards [component_ae 2 (spinZ ν u), spinZ_ae u, Lp.coeFn_zero (E := ℝ)
      (p := 2) (μ := cyl ν)] with p h hz h0
    rw [h, hz, h0]
    simp [cross, axis, cross_apply]

variable [SigmaFinite ν]

theorem transverse_test (T : Tails R) {J : TestSpace ν} {u : Space ν} {g : Gradient ν}
    (hw : J.WeakGradient (R.wall u) g) (φ) (hφ : φ ∈ J.jets) (i j : Fin 3)
    (hj : j = 0 ∨ j = 1) :
    ⟪component j (T.core+u), φ.2 i⟫ = -⟪component j (g i), φ.1⟫ := by
  rw [← (hw φ hφ i j).2, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.transverse_ae j hj u] with p hp
  unfold Tails.transverse at hp
  rw [hp, Real.inner_apply, mul_comm]

/-- The generator of an actual global rotation is an H¹ test even though
the wall is not in L². Only the two transverse components enter. -/
theorem az_H1 (T : Tails R) {J : TestSpace ν} {u : Space ν} {g : Gradient ν}
    (hw : J.WeakGradient (R.wall u) g) :
    H1 J.jets (az T u) (fun i => spinZ ν (g i)) := by
  intro φ hφ i j
  unfold az
  change ⟪component j (spinZ ν (T.core+u)), φ.2 i⟫ = -⟪component j (spinZ ν (g i)), φ.1⟫
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rw [(spinZ_components _).1, (spinZ_components _).1, inner_neg_left, inner_neg_left,
      transverse_test T hw φ hφ i 1 (Or.inr rfl)]
  · rw [(spinZ_components _).2.1, (spinZ_components _).2.1]
    exact transverse_test T hw φ hφ i 0 (Or.inl rfl)
  · rw [(spinZ_components _).2.2, (spinZ_components _).2.2, inner_zero_left,
      inner_zero_left, neg_zero]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def orbitEnergy (C : Coupled ν K) (u w : Space ν) (g h : Gradient ν) (θ : ℝ) :=
  C.energy (rotated C.T u θ) (rotated C.T w θ) (rotatedGrad g θ) (rotatedGrad h θ)

omit [CompleteSpace K] in
/-- First variation of the coupled energy along physical simultaneous
rotation. The minus in the second test restores the physical second spin. -/
theorem rotation_test (C : Coupled ν K) {J : TestSpace ν} {u w : Space ν}
    {g h : Gradient ν} {f₁ f₂ : ℝ × S → V}
    (hs : OnSphere C.R u) (hr : OnSphere C.R w)
    (hg : J.WeakGradient (C.R.wall u) g) (hh : J.WeakGradient (C.R.wall w) h)
    (hb : C.WeakRobin J.jets u w g h f₁ f₂) :
    HasDerivAt (orbitEnergy C u w g h)
      ((∫ p, ⟪f₁ p, az C.T u p⟫ ∂cyl ν) + ∫ p, ⟪f₂ p, -az C.T w p⟫ ∂cyl ν) 0 := by
  have su : ∀ᶠ θ in 𝓝 0, OnSphere C.R (rotated C.T u θ) :=
    .of_forall (rotated_sphere C.T hs)
  have sw : ∀ᶠ θ in 𝓝 0, OnSphere C.R (rotated C.T w θ) :=
    .of_forall (rotated_sphere C.T hr)
  have hu := rotated_deriv C.T u g
  have hw := rotated_deriv C.T w h
  have tu : Tangent C.R u (az C.T u) := by simpa using tangent_of_deriv hu.value su
  have tw : Tangent C.R w (az C.T w) := by simpa using tangent_of_deriv hw.value sw
  rw [← (hb _ _ _ _ (az_H1 C.T hg) (az_H1 C.T hh) tu tw).2.2]
  simpa only [orbitEnergy, rotated_zero, rotatedGrad_zero] using! C.deriv hu hw su sw

omit [SigmaFinite ν] in
/-- The derivative of the antiferromagnetic contribution vanishes within
the same reference chart. -/
theorem af_work (T : Tails R) (u w : Space ν) (Jaf : ℝ) :
    Jaf * ⟪u-w, az T u - az T w⟫ = 0 := by
  have e : az T u - az T w = spinZ ν (u-w) := by
    unfold az
    rw [← map_sub, add_sub_add_left_eq_sub]
  rw [e, L2.inner_def]
  have hz : (fun p => ⟪(u-w) p, spinZ ν (u-w) p⟫) =ᵐ[cyl ν] 0 := by
    filter_upwards [spinZ_ae (u-w)] with p hp
    rw [hp, cross_self_inner]
    rfl
  rw [integral_eq_zero_of_ae hz, mul_zero]

end Bridge

end MicromagneticDynamicsLaw.Ferri
