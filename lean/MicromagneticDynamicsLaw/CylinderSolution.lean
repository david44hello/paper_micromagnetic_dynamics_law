-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.CylinderBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether Noether.Cylinder Real Set
open PoissonDepth PoissonWall CylinderTest
open scoped ContDiff Matrix

variable {L : ℝ} [Fact (0 < L)] {h : ℝ} {m : Magnet}

def slabPotential (m : Magnet) (h : ℝ) (p : Point L) :=
  W (h/2) (Q m.z p.1) p.2.2

def slabField (m : Magnet) (h M : ℝ) (p : Point L) : Noether.Spin :=
  field M (fun x => W (h/2) (Q (deriv m.z) x)) (fun x => T (h/2) (Q m.z x)) p

theorem slab_tails (L : ℝ) [Fact (0 < L)] (hh : 0 < h) (M : ℝ) (k : Properties m.z) :
    (∀ᵐ s ∂transverse L, Tendsto (fun x => slabField m h M (x,s)) atBot (𝓝 (-endField h M s.2))) ∧
    (∀ᵐ s ∂transverse L, Tendsto (fun x => slabField m h M (x,s)) atTop (𝓝 (endField h M s.2))) := by
  apply eventually_and.mp
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (-h/2)),
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (h/2))] with s hl hr
  have aux {l : Filter ℝ} [l.IsCountablyGenerated] {c : ℝ}
      (he : ∀ s, Tendsto (fun x => Q m.z x s) l (𝓝 c))
      (hv : ∀ s, Tendsto (fun x => Q (deriv m.z) x s) l (𝓝 0)) :
      Tendsto (fun x => slabField m h M (x,s)) l (𝓝 ((-c) • endField h M s.2)) := by
    have hu := field_tendsto (s := s) (v := fun x => W (h/2) (Q (deriv m.z) x))
      (t := fun x => T (h/2) (Q m.z x))
      (W_limit (q := Q (deriv m.z)) k.contX k.boundX hv (h/2) s.2)
      (T_limit (q := Q m.z) he hh hl hr) M
    have heq : (-M * (Ioo (-h/2) (h/2)).indicator (fun _ => c) s.2) • ez =
        (-c) • endField h M s.2 := by
      by_cases hm : s.2 ∈ Ioo (-h/2) (h/2)
      · rw [indicator_of_mem hm, endField, indicator_of_mem hm, smul_smul]
        ring_nf
      · simp [endField, hm]
    rw [heq] at hu
    exact hu
  constructor
  · simpa using aux k.left k.leftX
  · simpa using aux k.right k.rightX

/-- Construction of the bounded reference solution by horizontal Poisson
averaging. The height derivatives of Q are needed only at positive heights. -/
theorem slab_problem (L : ℝ) [Fact (0 < L)] (hh : 0 < h) (M : ℝ) (k : Properties m.z) :
    NormalizedPoisson (L := L) m h M (slabPotential m h) (slabField m h M) := by
  have hd (x s : ℝ) (hs : 0 < s) :
      HasDerivAt (deriv (Q m.z x)) (-Q (deriv (deriv m.z)) x s) s := by
    have he : deriv (Q m.z x) =ᶠ[𝓝 s] Qs m.z x := by
      filter_upwards [lt_mem_nhds hs] with z hz using (k.ds x z hz).deriv
    have eq : -Q (deriv (deriv m.z)) x s = Qss m.z x s := by linarith [k.harmonic x s hs]
    rw [eq]
    exact (k.dss x s hs).congr_of_eventuallyEq he
  obtain ⟨hl,hr⟩ := slab_tails L hh M k
  have c : Continuous (Function.uncurry (Q m.z)) := k.cont
  have cx : Continuous (Function.uncurry (Q (deriv m.z))) := k.contX
  have cxx : Continuous (Function.uncurry (Q (deriv (deriv m.z)))) := k.contXX
  refine CylinderTest.build (m := m) hh (W_control c k.bound (h/2))
    (W_control cx k.boundX (h/2)) (T_control c k.bound (h/2))
    (W_control cxx k.boundXX (h/2))
    (fun z x => hasDerivAt_W_x c cx k.dx _ x z)
    (fun z x => hasDerivAt_W_x cx cxx k.dxx _ x z)
    (fun z => (continuous_W_param cxx (h/2)).comp (continuous_id.prodMk (continuous_const (y := z))))
    (fun x _ hg hgc => integral_W_mul_deriv (half_pos hh) (c.uncurry_left x) hg hgc)
    ?_ M hl hr
  intro x g hg hgc
  have ha := integral_T_mul_deriv (half_pos hh) (c.uncurry_left x) (cxx.uncurry_left x)
    (fun s hs => (k.ds x s hs).differentiableAt) (hd x) hg hgc
  rw [k.trace] at ha
  exact ha

theorem Magnet.poisson (m : Magnet) (L : ℝ) [Fact (0 < L)] (hh : 0 < h)
    (M : ℝ) (hc : ContDiff ℝ 2 m.z) :
    NormalizedPoisson (L := L) m h M (slabPotential m h) (slabField m h M) := by
  apply slab_problem L hh
  apply PoissonWall.properties_of_tails hc (R := m.width)
  · intro x hx
    simp [Magnet.z,m.left x hx,ez,EuclideanSpace.single]
  · intro x hx
    simp [Magnet.z,m.right x hx,ez,EuclideanSpace.single]

end MicromagneticDynamicsLaw.Fourier.Periodic
