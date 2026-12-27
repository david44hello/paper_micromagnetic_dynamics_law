-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Vectors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Published

open Set

/-- Two-dimensional Hausdorff measure with the Euclidean area normalization.
Mathlib's underlying gauge is diameter squared. -/
def area : Measure Vec := ENNReal.ofReal (Real.pi / 4) • Measure.hausdorffMeasure 2

/-- Weighted Sobolev coarea in a fixed cell, for one precise representative
g and the length d of its weak gradient. The identity is restricted to a
Borel interval I containing the essential range (end levels are null in dt).
This is an explicit input for the specified g, d and cell. -/
def WeightedCoarea (Ω : Set Vec) (g d : Vec → ℝ) (I : Set ℝ) : Prop :=
  ∀ b : Vec → ℝ, Measurable b → (∀ x, 0 ≤ b x) →
    IntegrableOn (fun x => b x * d x) Ω →
    IntegrableOn (fun t => ∫ x in Ω ∩ {r | g r = t}, b x ∂area) I ∧
    (∫ x in Ω, b x * d x) = ∫ t in I, ∫ x in Ω ∩ {r | g r = t}, b x ∂area

end MicromagneticDynamicsLaw.Published
