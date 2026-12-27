-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Ferri
public import MicromagneticDynamicsLaw.NoetherCoupled
public import MicromagneticDynamicsLaw.NoetherTime
public import MicromagneticDynamicsLaw.NoetherProfile
public import MicromagneticDynamicsLaw.NoetherSlab
public import MicromagneticDynamicsLaw.Canting

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- Spatial coordinates are ordered as (x, transverse point), as in the
weak gradient and natural boundary pairing. -/
abbrev Space (ν : Measure S) := Noether.Field ν

/-- In the common reference chart the physical fields are R.wall u and
−R.wall w. The corresponding physical derivatives have the same signs.
The internal forces supplied to WeakRobin are both physical. -/
structure Path (ν : Measure S) where
  u : ℝ → Space ν
  g : ℝ → Gradient ν
  p : ℝ → Space ν

structure Path.AC (a : Path ν) (T : ℝ) : Prop where
  value : AbsolutelyContinuousOnInterval a.u 0 T
  gradient : ∀ i, AbsolutelyContinuousOnInterval (fun t => a.g t i) 0 T

def Path.spherical (a : Path ν) (R : Reference ν) (T : ℝ) : Prop :=
  ∀ t ∈ Set.uIcc 0 T, OnSphere R (a.u t)

theorem local_ac {a : Path ν} {T : ℝ} (L : Noether.Material ν) {R : Reference ν}
    (tail : Tails R) (ha : a.AC T) (hs : a.spherical R T) :
    AbsolutelyContinuousOnInterval (fun t => L.energy tail (a.u t) (a.g t)) 0 T :=
  ((L.A.ac ha.gradient).add (L.Φ.ac tail ha.value hs)).add
    (tail.ac_chiral L.Di L.Db ha.value ha.gradient)

theorem mixed_ac {a b : Path ν} {T : ℝ} (A : Exchange ν) (ha : a.AC T) (hb : b.AC T) :
    AbsolutelyContinuousOnInterval (fun t => A.mixed (a.g t) (b.g t)) 0 T := by
  have h (i : Fin 3) : AbsolutelyContinuousOnInterval
      (fun t => ⟪weight A.coeff (a.g t i), b.g t i⟫) 0 T :=
    ac_pair ((weight (E := V) A.coeff).lipschitzWith.comp_absolutelyContinuousOnInterval
      (ha.gradient i)) (hb.gradient i)
  simp only [Exchange.mixed, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

variable [SigmaFinite ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def internal (C : Coupled ν K) (a b : Path ν) (t : ℝ) :=
  C.energy (a.u t) (b.u t) (a.g t) (b.g t)

omit [CompleteSpace K] in
/-- Absolute continuity of the coupled excess follows from that of the
two L² paths and their weak gradients, including mixed exchange, the
antiferromagnetic term and stray energy of the combined source. -/
theorem coupled_ac (C : Coupled ν K) {a b : Path ν} {T : ℝ} (ha : a.AC T) (hb : b.AC T)
    (hs : a.spherical C.R T) (hr : b.spherical C.R T) :
    AbsolutelyContinuousOnInterval (internal C a b) 0 T := by
  have ac₁ : AbsolutelyContinuousOnInterval (fun t => C.M • a.u t) 0 T :=
    (C.M • ContinuousLinearMap.id ℝ (Space ν)).lipschitzWith.comp_absolutelyContinuousOnInterval
      ha.value
  have ac₂ : AbsolutelyContinuousOnInterval (fun t => C.N • b.u t) 0 T :=
    (C.N • ContinuousLinearMap.id ℝ (Space ν)).lipschitzWith.comp_absolutelyContinuousOnInterval
      hb.value
  have hP := ac_square (C.D.P.lipschitzWith.comp_absolutelyContinuousOnInterval (ac₁.sub ac₂))
  have hR := ((C.T.ac_reference ha.value hs).const_mul C.M).sub
    ((C.T.ac_reference hb.value hr).const_mul C.N)
  have stray := (hP.const_mul (C.μ₀ / 2)).sub (hR.const_mul (C.μ₀*(C.M-C.N)))
  exact ((((local_ac C.L C.T ha hs).add (local_ac C.B C.T hb hr)).sub
    ((mixed_ac C.A₁₂ ha hb).const_mul 2)).add
    ((ac_square (ha.value.sub hb.value)).const_mul (C.Jaf/2))).add stray

/-- Recover the H¹ time test directly by differentiating the weak gradient
identity. The reference cancels before taking the derivative. -/
theorem time_H1 (J : TestSpace ν) {R : Reference ν} {a : Path ν} {k : Gradient ν} {t : ℝ}
    (hd : StrongDerivative a.u a.g (a.p t) k t)
    (hg : ∀ᶠ s in 𝓝 t, J.WeakGradient (R.wall (a.u s)) (a.g s)) :
    H1 J.jets (a.p t) k := by
  intro φ hφ i j
  have hu := (deriv_component j hd.value).inner ℝ (hasDerivAt_const t (φ.2 i))
  have hv := (deriv_component j (hd.gradient i)).inner ℝ (hasDerivAt_const t φ.1)
  have hs := hu.add hv
  simp only [inner_zero_right, zero_add] at hs
  have hc : HasDerivAt (fun _ : ℝ => ⟪component j (a.u t), φ.2 i⟫ +
      ⟪component j (a.g t i), φ.1⟫)
      (⟪component j (a.p t), φ.2 i⟫ + ⟪component j (k i), φ.1⟫) t := by
    apply hs.congr_of_eventuallyEq
    filter_upwards [hg] with s h
    obtain ⟨is, es⟩ := h φ hφ i j
    obtain ⟨it, et⟩ := hg.self_of_nhds φ hφ i j
    have he : ⟪component j (a.u s), φ.2 i⟫ - ⟪component j (a.u t), φ.2 i⟫ =
        (∫ p, R.wall (a.u s) p j * φ.2 i p ∂cyl ν) -
        (∫ p, R.wall (a.u t) p j * φ.2 i p ∂cyl ν) := by
      rw [← inner_sub_left, L2.inner_def, ← integral_sub is it]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (component j (a.u s)) (component j (a.u t)),
        component_ae j (a.u s), component_ae j (a.u t)] with p hp hu' hv'
      rw [hp, Pi.sub_apply, hu', hv', Real.inner_apply]
      simp only [Reference.wall, PiLp.add_apply]
      ring
    rw [es, et] at he
    simp only [Pi.add_apply]
    linarith only [he]
  exact eq_neg_of_add_eq_zero_left (hc.unique (hasDerivAt_const _ _))

end Bridge

end MicromagneticDynamicsLaw.Ferri
