-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Rigid
public import MicromagneticDynamicsLaw.LineProfile

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Wall

open Set
variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {F : Noether.Film ν K} {T : ℝ} {J : Noether.TestSpace ν}

namespace Path

variable {m : Path ν T}

/-- The longitudinal absolutely continuous representative of a Sobolev
wall with the prescribed endpoints, slice by slice. -/
def Slices (m : Path ν T) (F : Noether.Film ν K) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, Nonempty
    (Sharp.Line (fun x => F.R.wall (m.u t) (x,y)) (fun x => m.G t 0 (x,y)))

lemma along {P : ℝ × S → Prop} (hp : ∀ᵐ w ∂Noether.cyl ν, P w) :
    ∀ᵐ y ∂ν, ∀ᵐ x, P (x,y) := by
  refine Measure.ae_ae_of_ae_prod (p := fun z : S × ℝ => P z.swap) ?_
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp

theorem slices_ends (h : m.Regular F J) (hz : m.axis.z = Walker.ez) (hs : m.Slices F) :
    m.Ends := by
  unfold Ends
  have hwin := (on_window h.slices).and hs
  rw [ae_restrict_iff' measurableSet_Ioc] at hwin
  filter_upwards [hwin] with t ht
  intro hit
  obtain ⟨hm,hy⟩ := ht ⟨hit.1,hit.2.le⟩
  filter_upwards [hy, along hm.spin, along hm.dx]
    with y hline hspin hdx
  obtain ⟨l⟩ := hline
  refine ⟨fun x => l.f x 2, ?_, l.ac 2, ?_, l.left, l.right⟩
  · filter_upwards [hspin,l.agrees] with x hx ha
    rw [hz, real_inner_comm, Sharp.axial_dot]
    exact congrArg (fun u : Vec => u 2) (hx.trans ha).symm
  · filter_upwards [hdx,l.derivative] with x hx ha
    rw [hz, real_inner_comm, Sharp.axial_dot]
    exact (ha 2).congr_deriv (congrArg (fun u : Vec => u 2) hx.symm)

theorem shape_at (h : m.Regular F J) (hz : m.axis.z = Walker.ez)
    (hs : m.Slices F) {Δ : ℝ} (hd : 0 < Δ)
    (hx : m.x = (-(1/Δ)) • m.axis.axial) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, ∃ b : ℝ, ∃ e : Vec,
      ‖e‖ = 1 ∧ e 2 = 0 ∧
      ∀ᵐ x, F.R.wall (m.u t) (x,y) = Sharp.canonical Δ b e x := by
  filter_upwards [hs,residual_ae h hx] with t hs' hx'
  filter_upwards [hs',along hx'] with y h1 h2
  obtain ⟨l⟩ := h1
  apply l.shape hd
  simpa only [hz] using h2

/-- A common time slice carries the centers and directions. At every
other time, the wall is its translate as an equality of a.e. classes. -/
theorem traveling_profile [IsFiniteMeasure ν] (h : m.Regular F J) (hz : m.axis.z = Walker.ez)
    (hs : m.Slices F) {α s H : ℝ} (ha : 0 < α) (hs' : 0 < s) (hH : 0 < H)
    (hd : m.Driven α 0 s 0 H 0 0) (hE : m.change F = 0) (hP : m.phase = 0)
    (hl : m.speed = m.load H / (α*s*m.stiffness))
    (hu : m.speed = H * m.width / (2 * α * s)) :
    ∃ r ∈ Ioc 0 T, (∀ᵐ y ∂ν, ∃ b : ℝ, ∃ e : Vec,
      ‖e‖ = 1 ∧ e 2 = 0 ∧
        ∀ᵐ x, F.R.wall (m.u r) (x,y) = Sharp.canonical (m.width/2) b e x) ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ z ∂Noether.cyl ν,
      F.R.wall (m.u t) z = F.R.wall (m.u r) (Noether.shift (-m.speed*(t-r)) z) := by
  have he := slices_ends h hz hs
  obtain ⟨hp,hx⟩ := (simultaneous h he ha hs' hH hd hE hP).mp ⟨hl,hu⟩
  rw [← hl] at hp
  have hw := (nonzero h he).2
  have hq := shape_at h hz hs (half_pos hw)
    (by rw [show 1/(m.width/2) = 2/m.width by ring]; exact hx)
  let _ : NeZero ((volume : Measure ℝ).restrict (Ioc 0 T)) :=
    ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ioc, h.positive]⟩
  obtain ⟨r,hr,hqr⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioc).and hq).exists
  exact ⟨r,hr,hqr,fun _ ht => rigid h hp ⟨hr.1.le,hr.2⟩ ht⟩

end Path

end MicromagneticDynamicsLaw.Wall
