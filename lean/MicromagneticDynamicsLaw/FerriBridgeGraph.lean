-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeLiteral
public import MicromagneticDynamicsLaw.Noether

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- Reference cancellation expresses each weak derivative constraint as
a continuous affine functional on pairs of L² fields. -/
theorem weak_component {R : Reference ν} {u : Space ν}
    {φ : Scalar ν} {j : Fin 3}
    (hi : Integrable (fun p => R.wall u p j * φ p) (cyl ν)) (w : Space ν) :
    Integrable (fun p => R.wall w p j * φ p) (cyl ν) ∧
      (∫ p, R.wall w p j * φ p ∂cyl ν) =
      (∫ p, R.wall u p j * φ p ∂cyl ν) + ⟪component j w - component j u, φ⟫ := by
  have he : (fun p => R.wall w p j * φ p) =ᵐ[cyl ν] (fun p =>
      R.wall u p j * φ p + ⟪(component j w-component j u) p,φ p⟫) := by
    filter_upwards [Lp.coeFn_sub (component j w) (component j u),component_ae j w,
      component_ae j u] with p hp hw hu
    rw [hp, Pi.sub_apply, hw, hu, Real.inner_apply]
    simp only [Reference.wall, PiLp.add_apply]
    ring
  have h := L2.integrable_inner (𝕜 := ℝ) (component j w-component j u) φ
  exact ⟨(hi.fun_add h).congr he.symm, by rw [integral_congr_ae he, integral_add hi h, L2.inner_def]⟩

variable [SigmaFinite ν]

theorem weak_all {J : TestSpace ν} {R : Reference ν} {a : Path ν} {T : ℝ}
    (ht : 0 < T) (ha : a.AC T)
    (hw : ∀ᵐ t ∂window T, J.WeakGradient (R.wall (a.u t)) (a.g t)) :
    ∀ t ∈ Set.Icc (0:ℝ) T, J.WeakGradient (R.wall (a.u t)) (a.g t) := by
  have hp : window T ≠ 0 := by
    intro he
    have hz := congrArg (fun μ : Measure ℝ => μ Set.univ) he
    simp [window, Real.volume_Ioc, ht.not_ge] at hz
  let _ : NeZero (window T) := ⟨hp⟩
  obtain ⟨s,hs⟩ := hw.exists
  have hi : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      J.WeakGradient (R.wall (a.u t)) (a.g t) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hw
  intro t tt φ hφ i j
  obtain ⟨h₀,e₀⟩ := hs φ hφ i j
  have he := weak_component h₀
  have hu := ha.value.continuousOn
  have hg := (ha.gradient i).continuousOn
  rw [Set.uIcc_of_le ht.le] at hu hg
  let F := fun r => (∫ p, R.wall (a.u s) p j * φ.2 i p ∂cyl ν) +
    ⟪component j (a.u r) - component j (a.u s),φ.2 i⟫
  let G := fun r => -⟪component j (a.g r i),φ.1⟫
  have hc : ContinuousOn F (Set.Icc 0 T) := by
    unfold F
    exact continuousOn_const.add
      ((((component j).continuous.comp_continuousOn hu).sub continuousOn_const).inner
        continuousOn_const)
  have hd : ContinuousOn G (Set.Icc 0 T) := by
    unfold G
    exact (((component j).continuous.comp_continuousOn hg).inner continuousOn_const).neg
  have e : F =ᵐ[volume.restrict (Set.Icc 0 T)] G :=
    hi.mono fun r hr => (he (a.u r)).2.symm.trans (hr φ hφ i j).2
  exact ⟨(he (a.u t)).1,(he (a.u t)).2.trans
    (Measure.eqOn_Icc_of_ae_eq volume ht.ne e hc hd tt)⟩

/-- The path assumptions on one wall. Weak gradients and the unit
constraint are imposed only almost everywhere in time. The L¹ conditions
on the endpoints give the literal energy there as well. -/
structure Graph (J : TestSpace ν) (R : Reference ν) (a : Path ν) (T : ℝ) : Prop where
  ac : a.AC T
  velocity : MemLp a.p 2 (window T)
  sphere : ∀ᵐ t ∂window T, OnSphere R (a.u t)
  weak : ∀ᵐ t ∂window T, J.WeakGradient (R.wall (a.u t)) (a.g t)
  tail : ∀ t ∈ Set.Icc 0 T, Integrable (a.u t) (cyl ν)
  grad_int : ∀ t ∈ Set.Icc 0 T, ∀ i, Integrable (a.g t i) (cyl ν)
  spatial : ∀ᵐ t ∂window T, ∃ k, H1 J.jets (a.g t 0) k
  temporal : ∀ᵐ t ∂window T, ∃ k, StrongDerivative a.u a.g (a.p t) k t

namespace Graph
variable {J : TestSpace ν} {R : Reference ν} {a : Path ν} {T : ℝ}

theorem sphere_everywhere (h : Graph J R a T) (hr : Tails R) (ht : 0 < T) :
    ∀ t ∈ Set.Icc 0 T, OnSphere R (a.u t) := by
  have hc := h.ac.value.continuousOn
  rw [Set.uIcc_of_le ht.le] at hc
  apply sphere_all hr ht hc
  apply (ae_restrict_iff' measurableSet_Icc).mp
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact h.sphere

theorem layer (h : Graph J R a T) (hr : Tails R) (ht : 0 < T) :
    ∀ᵐ t ∂window T, Layer J R a t := by
  have hi : ∀ᵐ t ∂window T, t ∈ Set.Ioo 0 T := by
    rw [window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi, h.spatial, h.temporal] with t h₀ hs hd
  have hN : ∀ᶠ s in 𝓝 t, s ∈ Set.Icc 0 T := Icc_mem_nhds h₀.1 h₀.2
  exact ⟨h.tail t hN.self_of_nhds, hN.mono (h.sphere_everywhere hr ht),
    hN.mono (weak_all ht h.ac h.weak), hs, hd⟩

end Graph

theorem spinZ_H1 {J : TestSpace ν} {u : Space ν} {k : Gradient ν}
    (h : H1 J.jets u k) : H1 J.jets (spinZ ν u) (fun i => spinZ ν (k i)) := by
  intro φ hφ i j
  change ⟪component j (spinZ ν u), φ.2 i⟫ = -⟪component j (spinZ ν (k i)), φ.1⟫
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rw [(spinZ_components _).1, (spinZ_components _).1, inner_neg_left, inner_neg_left,
      h φ hφ i 1]
  · rw [(spinZ_components _).2.1, (spinZ_components _).2.1]
    exact h φ hφ i 0
  · rw [(spinZ_components _).2.2, (spinZ_components _).2.2, inner_zero_left,
      inner_zero_left, neg_zero]

/-- The rotated gradient used by the simultaneous energy orbit is the
actual weak gradient of the rotated wall. -/
theorem weak_rotation {J : TestSpace ν} {R : Reference ν} (T : Tails R)
    {u : Space ν} {g : Gradient ν} (hw : J.WeakGradient (R.wall u) g) (θ : ℝ) :
    J.WeakGradient (R.wall (rotated T u θ)) (rotatedGrad g θ) := by
  intro φ hφ i j
  obtain ⟨hi,he⟩ := hw φ hφ i j
  obtain ⟨hi',he'⟩ := weak_component hi (rotated T u θ)
  refine ⟨hi', ?_⟩
  have hr := az_H1 T hw
  have hrr := spinZ_H1 hr
  have e₁ := hr φ hφ i j
  have e₂ := hrr φ hφ i j
  rw [he', he]
  simp only [rotated, rotatedGrad, turn, map_add, map_smul, inner_add_left, inner_sub_left,
    real_inner_smul_left, e₁, e₂]
  ring

end Bridge

end MicromagneticDynamicsLaw.Ferri
