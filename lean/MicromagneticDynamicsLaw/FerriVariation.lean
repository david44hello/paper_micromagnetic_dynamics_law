-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriCylinder

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Increment under rotation about the fixed axis. Here r = axis × m
and rr = axis × r. This formula only requires the transverse components. -/
def turn {E : Type*} [AddCommGroup E] [Module ℝ E] (r rr : E) (θ : ℝ) :=
  Real.sin θ • r + (1 - Real.cos θ) • rr

def rotateZ (m : V) (θ : ℝ) : V :=
  WithLp.toLp 2 ![Real.cos θ*m 0-Real.sin θ*m 1, Real.sin θ*m 0+Real.cos θ*m 1, m 2]

theorem turn_eq (m : V) (θ : ℝ) :
    m + turn (cross axis m) (cross axis (cross axis m)) θ = rotateZ m θ := by
  ext i
  fin_cases i <;> simp [turn, cross, axis, rotateZ, cross_apply] <;> ring

theorem turn_field {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : Ω → V} {q : Slice (Slice.Space μ)} (h : q.Represents m)
    {rr : Slice.Space μ} (hrr : ∀ᵐ y ∂μ, rr y = cross axis (q.r y)) (θ : ℝ) :
    ∀ᵐ y ∂μ, m y + turn q.r rr θ y = rotateZ (m y) θ := by
  filter_upwards [h, hrr, Lp.coeFn_add (Real.sin θ • q.r) ((1 - Real.cos θ) • rr),
    Lp.coeFn_smul (Real.sin θ) q.r, Lp.coeFn_smul (1 - Real.cos θ) rr] with y hy he ha hb hc
  simp only [Pi.add_apply, Pi.smul_apply] at ha hb hc
  rw [turn, ha, hb, hc, he, show q.r y = _ from hy.gen]
  exact turn_eq _ _

variable {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem turn_deriv (r rr : K) : HasDerivAt (turn r rr) r 0 := by
  simpa using! (((Real.hasDerivAt_sin 0).smul_const r).add
    (((Real.hasDerivAt_cos 0).const_sub (1 : ℝ)).smul_const rr))

/-- Differential of the joint energy in a normed perturbation space K.
The embedding i permits a stronger norm there than the spatial L² norm.
Only tangent directions require a gradient representation. -/
structure Differential (q l : Slice H) (i : K →L[ℝ] H) (Φ : K × K → ℝ)
    (G : K × K →L[ℝ] ℝ) (tangentPair : K × K → Prop) : Prop where
  diff : HasFDerivAt Φ G 0
  gradient : ∀ u, tangentPair u → G u = ⟪q.g,i u.1⟫ + ⟪l.g,i u.2⟫

namespace Differential
variable {q l : Slice H} {i : K →L[ℝ] H} {Φ : K × K → ℝ} {G : K × K →L[ℝ] ℝ}
    {tangentPair : K × K → Prop} (h : Differential q l i Φ G tangentPair)
include h

theorem path {u : ℝ → K × K} {t : ℝ} {d : K × K} (hz : u t = 0)
    (hu : HasDerivAt u d t) (ht : tangentPair d) :
    HasDerivAt (Φ ∘ u) (⟪q.g,i d.1⟫ + ⟪l.g,i d.2⟫) t := by
  have he : HasFDerivAt Φ G (u t) := hz.symm ▸ h.diff
  rw [← h.gradient _ ht]
  exact he.comp_hasDerivAt t hu

/-- Derivative of the joint energy along simultaneous axial rotations. -/
theorem torque {r s : K} (rr ss : K) (hr : i r = q.r) (hs : i s = l.r)
    (ht : tangentPair (r,s)) :
    HasDerivAt (fun θ => Φ (turn r rr θ, turn s ss θ)) (q.torque + l.torque) 0 := by
  have he := h.path (by simp [turn]) ((turn_deriv r rr).prodMk (turn_deriv s ss)) ht
  simpa only [Function.comp_def, hr, hs, Slice.torque] using he

/-- Vanishing of the coupled spatial test follows from invariance
along a differentiable translation orbit. -/
theorem translation {u : ℝ → K × K} {d : K × K} (hz : u 0 = 0)
    (hu : HasDerivAt u d 0) (ht : tangentPair d)
    (hx : i d.1 = q.x) (hy : i d.2 = l.x)
    (hinv : ∀ z, Φ (u z) = Φ 0) : ⟪q.g,q.x⟫ + ⟪l.g,l.x⟫ = 0 := by
  have he := h.path hz hu ht
  rw [hx, hy, show Φ ∘ u = fun _ => Φ 0 from funext hinv] at he
  exact he.unique (hasDerivAt_const _ _)

theorem energy {u : ℝ → K × K} {t : ℝ} {d : K × K} (hz : u t = 0)
    (hu : HasDerivAt u d t) (ht : tangentPair d)
    (hp : i d.1 = q.p) (hw : i d.2 = l.p) :
    HasDerivAt (Φ ∘ u) (⟪q.g,q.p⟫ + ⟪l.g,l.p⟫) t := by
  rw [← hp, ← hw]
  exact h.path hz hu ht

end Differential

end MicromagneticDynamicsLaw.Ferri
