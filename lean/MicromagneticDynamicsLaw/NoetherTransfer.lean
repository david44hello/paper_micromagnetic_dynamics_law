-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherFlux

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Compatibility of L¹ and L² differentiation. An L² primitive of a
continuous L¹ velocity is an L¹ primitive whenever its values lie in L¹.
The proof uses the closed graph of equality almost everywhere. -/

section Compatibility

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Pairs of L¹ and L² functions representing the same measurable function. -/
def matching : Submodule ℝ (Lp ℝ 1 μ × Lp ℝ 2 μ) where
  carrier := {p | p.1 =ᵐ[μ] p.2}
  zero_mem' := (Lp.coeFn_zero ℝ 1 μ).trans (Lp.coeFn_zero ℝ 2 μ).symm
  add_mem' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ (h : x =ᵐ[μ] y) (k : z =ᵐ[μ] w)
    change ⇑(x+z) =ᵐ[μ] ⇑(y+w)
    filter_upwards [Lp.coeFn_add x z, Lp.coeFn_add y w, h, k] with p hp hq hr hs
    rw [hp, hq, Pi.add_apply, Pi.add_apply, hr, hs]
  smul_mem' := by
    rintro c ⟨x,y⟩ (h : x =ᵐ[μ] y)
    change ⇑(c • x) =ᵐ[μ] ⇑(c • y)
    filter_upwards [Lp.coeFn_smul c x, Lp.coeFn_smul c y, h] with p hp hq hr
    rw [hp, hq, Pi.smul_apply, Pi.smul_apply, hr]

theorem matching_closed : IsClosed (matching μ : Set (Lp ℝ 1 μ × Lp ℝ 2 μ)) := by
  apply IsSeqClosed.isClosed
  intro p q hp hlim
  have h1 := tendstoInMeasure_of_tendsto_Lp hlim.fst_nhds
  have h2 := tendstoInMeasure_of_tendsto_Lp hlim.snd_nhds
  exact tendstoInMeasure_ae_unique (h1.congr_left (fun n => hp n)) h2

variable {μ}

theorem transfer_derivative (f g : ℝ → Lp ℝ 1 μ) (F G : ℝ → Lp ℝ 2 μ)
    (hf : ∀ a, f a =ᵐ[μ] F a) (hg : ∀ a, g a =ᵐ[μ] G a)
    (hc : Continuous g) (hd : ∀ a, HasDerivAt F (G a) a) :
    ∀ a, HasDerivAt f (g a) a := by
  let _ : IsClosed (matching μ : Set (Lp ℝ 1 μ × Lp ℝ 2 μ)) := matching_closed μ
  let P (a : ℝ) := f 0 + ∫ s in (0 : ℝ)..a, g s
  have hp (a : ℝ) : HasDerivAt P (g a) a :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  let Q := (matching μ).mkQL
  have kernel (p : Lp ℝ 1 μ × Lp ℝ 2 μ) : Q p = 0 ↔ p.1 =ᵐ[μ] p.2 := by
    rw [show Q = (matching μ).mkQL by rfl, Submodule.mkQL_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hz (a : ℝ) : HasDerivAt (fun s => Q (P s, F s)) 0 a := by
    exact (Q.hasFDerivAt.comp_hasDerivAt a ((hp a).prodMk (hd a))).congr_deriv
      ((kernel (g a, G a)).mpr (hg a))
  have he (a : ℝ) : P a = f a := by
    have h0 : Q (P 0, F 0) = 0 := (kernel _).mpr (by simpa [P] using hf 0)
    have e := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) a 0
    exact Lp.ext (((kernel _).mp (e.trans h0)).trans (hf a).symm)
  rw [← funext he]
  exact hp

end Compatibility

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

namespace Motion

structure Flow (Y : Motion ν) : Prop where
  add : ∀ a b p, Y.map (a + b) p = Y.map b (Y.map a p)
  cont : ∀ w, Continuous (fun a => Y.pull a w)

def act (Y : Motion ν) (a : ℝ) : Field ν →ₗᵢ[ℝ] Field ν :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Y.mp a)

theorem act_ae (Y : Motion ν) (a : ℝ) (u : Field ν) :
    ∀ᵐ p ∂cyl ν, Y.act a u p = u (Y.map a p) :=
  Lp.coeFn_compMeasurePreserving u (Y.mp a)

variable {Y : Motion ν}

theorem Difference.component_L1 {m : ℝ × S → Spin} {v : Field ν}
    (h : Y.Difference m v) (hY : Y.Flow) (j : Fin 3)
    (x : Scalar ν) (hx : ∀ᵐ p ∂cyl ν, x p = m p j)
    (hm : Integrable (fun p => m p j) (cyl ν)) (hv : Integrable v (cyl ν)) :
    Y.L1Derivative (fun p => m p j) (fun p => v p j) := by
  obtain ⟨d, _, hd, he⟩ := h
  have hder (a : ℝ) : HasDerivAt d (Y.act a v) a := by
    have h₀ := ((Y.act a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd).const_add (d a)
    have h₁ := HasDerivAt.comp_sub_const a a (by simpa only [sub_self] using h₀ :
      HasDerivAt _ _ (a - a))
    apply h₁.congr_of_eventuallyEq
    filter_upwards with b
    change d b = d a + Y.act a (d (b-a))
    apply Lp.ext
    filter_upwards [he b, he a, Lp.coeFn_add (d a) (Y.act a (d (b-a))),
      Y.act_ae a (d (b-a)), (Y.mp a).quasiMeasurePreserving.ae (he (b-a))]
      with p h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₃, Pi.add_apply, h₄, h₂, h₅, ← hY.add, add_sub_cancel]
    abel
  have hj : Integrable (fun p => v p j) (cyl ν) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hv
  let u := hm.toL1 _
  let w := hj.toL1 _
  have hu : ∀ᵐ p ∂cyl ν, u p = m p j := hm.coeFn_toL1
  have hw : ∀ᵐ p ∂cyl ν, w p = v p j := hj.coeFn_toL1
  have e (a : ℝ) : ⇑(Y.pull a u) =ᵐ[cyl ν] ⇑(x + component j (d a)) := by
    filter_upwards [Y.pull_ae a u, (Y.mp a).quasiMeasurePreserving.ae hu,
      Lp.coeFn_add x (component j (d a)), hx, component_ae j (d a), he a]
      with p h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₂, h₃, Pi.add_apply, h₄, h₅, h₆, PiLp.sub_apply]
    ring
  have k (a : ℝ) : ⇑(Y.pull a w) =ᵐ[cyl ν] ⇑(component j (Y.act a v)) := by
    filter_upwards [Y.pull_ae a w, (Y.mp a).quasiMeasurePreserving.ae hw,
      component_ae j (Y.act a v), Y.act_ae a v] with p h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  have h₁ := transfer_derivative (fun a => Y.pull a u) (fun a => Y.pull a w)
    (fun a => x + component j (d a)) (fun a => component j (Y.act a v)) e k
    (hY.cont w) (fun a => (deriv_component j (hder a)).const_add x) 0
  have h₀ : Y.pull 0 w = w := by
    apply Lp.ext
    filter_upwards [k 0, hw, component_ae j (Y.act 0 v)] with p hp hq hr
    rw [hp, hq, hr, (hder 0).unique hd]
  exact ⟨u, w, hu, hw, h₁.congr_deriv h₀⟩

end Motion

end MicromagneticDynamicsLaw.Noether
