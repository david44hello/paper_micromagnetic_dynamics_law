-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Fourier

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether Noether.Cylinder
open Real Set
open scoped ContDiff Matrix

variable {L : ℝ} [Fact (0 < L)] {h d : ℝ}

/-- Gradient fields of periodic scalar probes can be specified by their
ordinary derivatives in any a.e. representative. -/
theorem generators_eq (L : ℝ) [Fact (0 < L)] :
    generators L = {w : Ext L | ∃ g : Point L → ℝ, TestFamily.Smooth g ∧
      HasCompactSupport g ∧ ∀ᵐ p ∂μ L, w p =
        WithLp.toLp 2 (fun i => TestFamily.partialD (TestFamily.axis i) g p)} := by
  ext w
  rw [gen_iff]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,g.smooth,g.compact,g.gradient_ae⟩
  · rintro ⟨f,hf,hc,hw⟩
    let g : Test L := ⟨f,hf,hc,fun _ _ => Set.mem_univ _⟩
    exact ⟨g,Lp.ext (g.gradient_ae.trans (EventuallyEq.symm hw))⟩

def projectedNormal (A : Model L h) (hd : 0 < d) : Ext L :=
  (Cylinder.slab L h).Z (vertical L h (A.contrast hd).l2)

/-- Compute the planar response from the full, unrestricted projection.
Evaluation of its equivalence class in the film agrees a.e. with restriction. -/
theorem measured (A : Model L h) (hd : 0 < d) :
    let w := (gradients L).starProjection (projectedNormal A hd)
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      A.planar hd p = (⟨-(A.H p 0) / A.M + w p 0,-(A.H p 1) / A.M + w p 1⟩ : ℂ) := by
  intro w
  let B := Cylinder.slab L h
  let v := vertical L h (A.contrast hd).l2
  have he : A.correction hd = B.Z.toContinuousLinearMap.adjoint w := by
    change B.Z.toContinuousLinearMap.adjoint ((A.X.exterior B).P v) = _
    rw [realizes_P A.realizes]
    rfl
  filter_upwards [A.inside,B.adjoint_restrict w] with p hp hq
  unfold Model.planar
  rw [hp,he,hq]

theorem measured_ratio (A : Model L h) (C : ℝ) (hd : 0 < d) (δ : ℝ) :
    let w := (gradients L).starProjection (projectedNormal A hd)
    let v (p : Point L) : ℂ := ⟨-(A.H p 0) / A.M + w p 0,-(A.H p 1) / A.M + w p 1⟩
    A.ratio C hd δ = (C * ∫ p, ⟪Complex.I * twist d δ p.2.2 p.1,v p⟫ ∂cyl (sectionMeasure L h)) /
      (C * ∫ p, 1 - normal d p.1 ^ 2 ∂cyl (sectionMeasure L h)) := by
  intro w v
  unfold Model.ratio
  congr 2
  apply integral_congr_ae
  filter_upwards [measured A hd] with p hp
  rw [hp]

end MicromagneticDynamicsLaw.Fourier.Periodic
