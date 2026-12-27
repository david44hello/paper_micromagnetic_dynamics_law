-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriLimits

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem inner_integrable {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => ⟪f z,g z⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hw
  simp only [hz, hw]

/-- Sufficient Bochner L² regularity in time for one sublattice. -/
structure Regular (q : ℝ → Slice H) (T : ℝ) : Prop where
  space : MemLp (fun t => (q t).x) 2 (window T)
  time : MemLp (fun t => (q t).p) 2 (window T)
  rotation : MemLp (fun t => (q t).jx) 2 (window T)
  projected : MemLp (fun t => (q t).z) 2 (window T)
  generator : MemLp (fun t => (q t).r) 2 (window T)
  gradient : MemLp (fun t => (q t).g) 2 (window T)

namespace Flow
variable {f : Flow H} {T : ℝ}

/-- The eight scalar time-integrability obligations follow from vector
regularity. -/
theorem onWindow_of_regular (hT : 0 < T) (hq : Regular f.q T) (hl : Regular f.l T)
    (he : ∀ᵐ t ∂window T, f.Solves t)
    (hc : (∫ t, f.rate t ∂window T) = f.E T - f.E 0) : f.OnWindow T := by
  refine ⟨hT, he, inner_integrable hq.space hq.space, inner_integrable hl.space hl.space,
    inner_integrable hq.rotation hq.time, inner_integrable hl.rotation hl.time,
    ?_, ?_, ?_, ?_, hc⟩
  · exact (inner_integrable hq.projected hq.time).div_const (2*f.S)
  · exact (inner_integrable hl.projected hl.time).neg.div_const (2*f.S)
  · exact (inner_integrable hq.gradient hq.time).add (inner_integrable hl.gradient hl.time)
  · exact (inner_integrable hq.gradient hq.generator).add
      (inner_integrable hl.gradient hl.generator)

end Flow

end MicromagneticDynamicsLaw.Ferri
