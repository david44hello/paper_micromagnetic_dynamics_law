-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriFields

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- The signed endpoint jump on a locally absolutely continuous axial trace. -/
theorem trace_jump {u w : ℝ → ℝ} {L R : ℝ}
    (ac : ∀ a b, AbsolutelyContinuousOnInterval u a b)
    (hu : Tendsto u atBot (𝓝 L)) (hv : Tendsto u atTop (𝓝 R))
    (hw : Integrable w) (he : w =ᵐ[volume] deriv u) :
    (∫ x, w x) = R - L := by
  rw [integral_congr_ae he]
  have ht := intervalIntegral_tendsto_integral (hw.congr he)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  refine tendsto_nhds_unique ht ?_
  exact (hv.sub (hu.comp tendsto_neg_atTop_atBot)).congr'
    (Eventually.of_forall fun z => (ac (-z) z).integral_deriv_eq_sub.symm)

/-- Energy chain rule from absolute continuity and an a.e. derivative pairing. -/
theorem ac_chain {E rate : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (ac : AbsolutelyContinuousOnInterval E 0 T)
    (he : ∀ᵐ t ∂window T, HasDerivAt E (rate t) t) :
    (∫ t, rate t ∂window T) = E T - E 0 := by
  rw [integral_congr_ae (show rate =ᵐ[window T] deriv E from
    he.mono fun _ h => h.deriv.symm), ← ac.integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hT.le]
  rfl

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

/-- Transverse variables first. The transverse measure can be the product
of periodic length measure and restricted Lebesgue measure in thickness. -/
abbrev cylinder (ν : Measure Y) := ν.prod (volume : Measure ℝ)

def axial (m : Y × ℝ → V) (y : Y) (x : ℝ) := ⟪axis, m (y,x)⟫

/-- A wall with left axial trace σ and right trace −σ. The pointwise axial
derivative agrees a.e. with the given L² representative. -/
structure Wall (q : Slice (Slice.Space (cylinder ν))) (m : Y × ℝ → V) (σ : ℝ) : Prop where
  rep : q.Represents m
  traces : ∀ᵐ y ∂ν, (∀ a b, AbsolutelyContinuousOnInterval (axial m y) a b) ∧
    Tendsto (axial m y) atBot (𝓝 σ) ∧ Tendsto (axial m y) atTop (𝓝 (-σ))
  derivative : ∀ᵐ z ∂cylinder ν, ⟪axis,q.x z⟫ = deriv (axial m z.1) z.2

theorem Wall.ends {q : Slice (Slice.Space (cylinder ν))} {m : Y × ℝ → V} {σ : ℝ}
    (h : Wall q m σ) : ⟪q.z,q.x⟫ = ν.real Set.univ * (-σ-σ) := by
  have hi := L2.integrable_inner (𝕜 := ℝ) q.z q.x
  have he : ∀ᵐ z ∂cylinder ν, ⟪q.z z,q.x z⟫ = deriv (axial m z.1) z.2 := by
    filter_upwards [h.rep, h.derivative] with z hz hd
    change ⟪(q.eval z).z,(q.eval z).x⟫ = _
    rw [hz.proj, inner_tangent _ hz.tx]
    exact hd
  rw [L2.inner_def, integral_prod _ hi]
  have eq : (fun y => ∫ x, ⟪q.z (y,x), q.x (y,x)⟫) =ᵐ[ν] (fun _ => -σ-σ) := by
    filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod he, h.traces] with y hy dy ty
    exact trace_jump ty.1 ty.2.1 ty.2.2 hy dy
  rw [integral_congr_ae eq, integral_const, smul_eq_mul]

/-- Pointwise coupled equations on the cylinder imply all the instantaneous
Hilbert-space hypotheses used by the finite and infinite window theorems. -/
theorem wall_solves {f : Flow (Slice.Space (cylinder ν))} {t : ℝ}
    {m n : Y × ℝ → V} (hS : f.S = ν.real Set.univ)
    (hm : Wall (f.q t) m 1) (hn : Wall (f.l t) n (-1))
    (eq₁ : ∀ᵐ y ∂cylinder ν, f.a.s • (cross (m y) ((f.q t).p y) + f.a.α • (f.q t).p y) =
      -(f.q t).g y + (f.B*f.a.M) • tangent (m y) axis)
    (eq₂ : ∀ᵐ y ∂cylinder ν, f.b.s • (cross (n y) ((f.l t).p y) + f.b.α • (f.l t).p y) =
      -(f.l t).g y + (f.B*f.b.M) • tangent (n y) axis)
    (stationary : ⟪(f.q t).g, (f.q t).x⟫ + ⟪(f.l t).g, (f.l t).x⟫ = 0) :
    f.Solves t := by
  refine ⟨hm.rep.geometry, hn.rep.geometry, hm.rep.llg eq₁, hn.rep.llg eq₂, stationary, ?_, ?_⟩
  · rw [hm.ends, hS]; ring
  · rw [hn.ends, hS]; ring

end MicromagneticDynamicsLaw.Ferri
