-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherLaw

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Continuity of the weak left-hand side on tangent H¹ tests.
A continuous linear extension to all four L² components is constructed
explicitly. Its agreement with reference-field work needs tangency. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- Value and three weak derivatives, endowed with the product norm. -/
abbrev Jet (ν : Measure S) := Field ν × Gradient ν
abbrev DualJet (ν : Measure S) := Jet ν →L[ℝ] ℝ

namespace Jet

def val : Jet ν →L[ℝ] Field ν := ContinuousLinearMap.fst ℝ _ _

def grad (i : Fin 3) : Jet ν →L[ℝ] Field ν :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

def vcoord (j : Fin 3) : Jet ν →L[ℝ] Scalar ν := (component j).comp val

def gcoord (i j : Fin 3) : Jet ν →L[ℝ] Scalar ν := (component j).comp (grad i)

def against {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E) (L : Jet ν →L[ℝ] E) : DualJet ν := (innerSL ℝ f).comp L

theorem against_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E) (L : Jet ν →L[ℝ] E) (x : Jet ν) : against f L x = ⟪f, L x⟫ := rfl

theorem eval_add (f g : DualJet ν) (x : Jet ν) : (f+g) x = f x + g x := rfl
theorem eval_sub (f g : DualJet ν) (x : Jet ν) : (f-g) x = f x - g x := rfl
theorem eval_smul (c : ℝ) (f : DualJet ν) (x : Jet ν) : (c • f) x = c * f x := rfl

def exchange (A : Exchange ν) (g : Gradient ν) : DualJet ν :=
  ∑ i, (2 : ℝ) • against (weight A.coeff (g i)) (grad i)

theorem exchange_apply (A : Exchange ν) (g : Gradient ν) (x : Jet ν) :
    exchange A g x = A.variation g x.2 := by
  unfold exchange Exchange.variation
  simp only [Fin.sum_univ_three, eval_add, eval_smul, against_apply]
  rfl

def dmiValue (Di Db : ℝ) (g : Gradient ν) : DualJet ν :=
  (-2 * Di) • (against (component 2 (g 0)) (vcoord 0) +
    against (component 2 (g 1)) (vcoord 1)) +
  Db • ((2 : ℝ) • (against (component 2 (g 1)) (vcoord 0) -
    against (component 2 (g 0)) (vcoord 1)) +
    (against (component 0 (g 2)) (vcoord 1) - against (component 1 (g 2)) (vcoord 0)))

def dmiGradient (Di Db : ℝ) (x y : Scalar ν) : DualJet ν :=
  (-2 * Di) • (against x (gcoord 0 2) + against y (gcoord 1 2)) +
  Db • ((2 : ℝ) • (against x (gcoord 1 2) - against y (gcoord 0 2)) +
    (against y (gcoord 2 0) - against x (gcoord 2 1)))

theorem dmiValue_apply (Di Db : ℝ) (g : Gradient ν) (x : Jet ν) :
    dmiValue Di Db g x = dmi Di Db (component 0 x.1) (component 1 x.1) g := by
  have e (i j l : Fin 3) :
      against (component j (g i)) (vcoord l) x = ⟪component l x.1, component j (g i)⟫ := by
    rw [against_apply, real_inner_comm]
    rfl
  simp only [dmiValue, dmi, eval_add, eval_sub,
    eval_smul, e]

theorem dmiGradient_apply (Di Db : ℝ) (x y : Scalar ν) (w : Jet ν) :
    dmiGradient Di Db x y w = dmi Di Db x y w.2 := by
  simp only [dmiGradient, dmi, eval_add, eval_sub,
    eval_smul, against_apply]
  rfl

end Jet

namespace Film

open Jet

variable [SigmaFinite ν] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (F : Film ν K) {u : Field ν}

def extension (hs : OnSphere F.R u) (g : Gradient ν) : DualJet ν :=
  exchange F.A g + against ((F.Φ.gradient_mem F.T hs).toLp _) val +
    (dmiValue F.Di F.Db g +
      dmiGradient F.Di F.Db (F.T.transverse 0 u) (F.T.transverse 1 u)) +
    (-F.μ₀ * F.M) • (against (F.T.residual - weight F.T.b u) val -
      F.M • against (F.D.P u) (F.D.P.comp val))

variable [CompleteSpace K]

theorem extension_eq (hs : OnSphere F.R u) (g : Gradient ν)
    (x : Jet ν) (ht : Tangent F.R u x.1) :
    F.extension hs g x = F.variation u g x.1 x.2 := by
  have he : ⟪(F.Φ.gradient_mem F.T hs).toLp _, x.1⟫ = F.Φ.variation F.R u x.1 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(F.Φ.gradient_mem F.T hs).coeFn_toLp] with p hp
    exact congrArg (fun w => ⟪w, x.1 p⟫) hp
  simp only [extension, variation, Tails.chiralVariation, Tails.chiral,
    eval_add, eval_sub,
    eval_smul, exchange_apply, dmiValue_apply,
    dmiGradient_apply, against_apply, Exterior.work, (F.D.field_pair F.T F.M u x.1 ht).2,
    (F.T.tangent_pair ht).2]
  rw [show val x = x.1 from rfl, he]
  rfl

/-- The weak variation is continuous for the H¹ graph topology on
tangent tests. The estimate also holds for independent gradient data. -/
theorem variation_bound (hs : OnSphere F.R u) (g : Gradient ν)
    (v : Field ν) (k : Gradient ν) (ht : Tangent F.R u v) :
    |F.variation u g v k| ≤ ‖F.extension hs g‖ * ‖(v,k)‖ := by
  have h := (F.extension hs g).le_opNorm (v,k)
  rw [F.extension_eq hs g (v,k) ht, Real.norm_eq_abs] at h
  exact h

end Film

end MicromagneticDynamicsLaw.Noether
