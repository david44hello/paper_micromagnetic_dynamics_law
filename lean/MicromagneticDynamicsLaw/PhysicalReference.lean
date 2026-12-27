-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.CylinderSolution
public import MicromagneticDynamicsLaw.Fourier
public import MicromagneticDynamicsLaw.PoissonWallMagnet

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Applications

open scoped ContDiff
open Noether Noether.Cylinder
open Fourier.Periodic PoissonWall

/-- A smooth wall with opposite axial limits and a bounded, normalized
stray field for every positive thickness, period and magnetization. The
longitudinal component has finite energy in the film and infinite energy
above it. This witness uses the constructed field itself. -/
theorem physical_reference (L : ℝ) [Fact (0 < L)] {h M : ℝ} (hh : 0 < h) (hM : 0 < M) :
    ∃ m : Magnet, ContDiff ℝ ∞ m.r ∧
      ∃ (U : Fourier.Periodic.Point L → ℝ) (H : Fourier.Periodic.Point L → Noether.Spin),
        NormalizedPoisson m h M U H ∧
        (∀ V G, NormalizedPoisson m h M V G → H =ᵐ[μ L] G) ∧
        MemLp (fun p => H p 0) 2 (cyl (sectionMeasure L h)) ∧
        ¬ MemLp (fun p => H p 0) 2 (upper L (h/2)) := by
  obtain ⟨m,hs,_,hk,_⟩ := exists_magnet
  have hp := slab_problem L hh M hk
  obtain ⟨hi,_,_,_,_,he,_⟩ := hp.physical_estimates hh hM
  exact ⟨m,hs,_,_,hp,fun _ _ hv => hp.unique hv,hi,he⟩

end MicromagneticDynamicsLaw.Applications
