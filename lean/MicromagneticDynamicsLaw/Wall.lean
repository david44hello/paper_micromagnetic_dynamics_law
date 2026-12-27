-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Windows
public import MicromagneticDynamicsLaw.FieldLaws
public import MicromagneticDynamicsLaw.Noether

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Wall

open Set
open scoped ENNReal

variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {F : Noether.Film ν K} {T : ℝ}

abbrev filmMeasure (T : ℝ) (ν : Measure S) := window T (Noether.cyl ν)

/-- Two compatible representations, by slices for the weak equation and by
fields for space-time estimates. The agreement conditions occur in Regular. -/
structure Path (ν : Measure S) [SigmaFinite ν] (T : ℝ) where
  u : ℝ → Noether.Field ν
  G : ℝ → Noether.Gradient ν
  v : ℝ → Noether.Field ν
  Gx : ℝ → Noether.Gradient ν
  Gt : ℝ → Noether.Gradient ν
  q : Spin (filmMeasure T ν)
  x : Field (filmMeasure T ν)
  p : Field (filmMeasure T ν)
  g : Field (filmMeasure T ν)
  axis : Axis q

namespace Path
variable (m : Path ν T)

def Sarea (_m : Path ν T) : ℝ := ν.real univ
def energy (F : Noether.Film ν K) (t : ℝ) := F.energy (m.u t) (m.G t)
def change (F : Noether.Film ν K) := m.energy F T - m.energy F 0

/-- Weak derivative, natural boundary and representation conditions for a
time slice. No identity for the translation or energy pairing is assumed. -/
structure Slice (F : Noether.Film ν K) (J : Noether.TestSpace ν) (t : ℝ) : Prop where
  tail : Integrable (m.u t) (Noether.cyl ν)
  spatial : J.WeakGradient (F.R.wall (m.u t)) (m.G t)
  longitudinal : Noether.H1 J.jets (m.G t 0) (m.Gx t)
  temporal : Noether.StrongDerivative m.u m.G (m.v t) (m.Gt t) t
  graph : Noether.H1 J.jets (m.v t) (m.Gt t)
  natural : F.WeakRobin J.jets (m.u t) (m.G t) (fun y => m.g (t,y))
  spin : ∀ᵐ y ∂Noether.cyl ν, m.q.m (t,y) = F.R.wall (m.u t) y
  dx : ∀ᵐ y ∂Noether.cyl ν, m.x (t,y) = m.G t 0 y
  dt : ∀ᵐ y ∂Noether.cyl ν, m.p (t,y) = m.v t y

/-- The translation law for the reference field and continuity of
translations can also be obtained from the exterior problem and regular
measure hypotheses in the Noether modules. -/
structure Regular (F : Noether.Film ν K) (J : Noether.TestSpace ν) : Prop where
  positive : 0 < T
  area : 0 < m.Sarea
  measurable : Measurable m.q.m
  sphere : ∀ t ∈ Icc 0 T, Noether.OnSphere F.R (m.u t)
  ac : AbsolutelyContinuousOnInterval m.u 0 T
  ac_gradient : ∀ i, AbsolutelyContinuousOnInterval (fun t => m.G t i) 0 T
  covariance : F.D.Covariant F.R F.M
  translations : ∀ w : Noether.Field ν, Continuous (fun a => Noether.translate ν a w)
  slices : ∀ᵐ t, t ∈ Ioo 0 T → m.Slice F J t

/-- The longitudinal Sobolev representative and oriented end values. -/
def Ends : Prop := ∀ᵐ t, t ∈ Ioo 0 T → ∀ᵐ y ∂ν, ∃ f : ℝ → ℝ,
    (∀ᵐ r, f r = ⟪m.axis.z, m.q.m (t,r,y)⟫) ∧
    (∀ b c, AbsolutelyContinuousOnInterval f b c) ∧
    (∀ᵐ r, HasDerivAt f ⟪m.axis.z, m.x (t,r,y)⟫ r) ∧
    Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 (-1))

lemma on_window {P : ℝ → Prop} (h : ∀ᵐ t, t ∈ Ioo 0 T → P t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), P t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h, (show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T by simp [ae_iff])] with t ht hn
  exact fun ht' => ht ⟨ht'.1, lt_of_le_of_ne ht'.2 hn⟩

variable {m} {J : Noether.TestSpace ν} (h : m.Regular F J)
include h

theorem tangent_space_time : m.q.Tangent m.x ∧ m.q.Tangent m.p := by
  have he : ∀ᵐ w ∂filmMeasure T ν, ⟪m.q.m w, m.x w⟫ = 0 ∧ ⟪m.q.m w, m.p w⟫ = 0 := by
    apply Measure.ae_smul_measure
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (measurableSet_eq_fun (h.measurable.inner (𝕜 := ℝ)
        (Lp.stronglyMeasurable m.x).measurable) measurable_const).inter
        (measurableSet_eq_fun (h.measurable.inner (𝕜 := ℝ)
        (Lp.stronglyMeasurable m.p).measurable) measurable_const)
    apply on_window
    filter_upwards [h.slices] with t ht
    intro hi
    have hs := h.sphere t ⟨hi.1.le, hi.2.le⟩
    have tx := J.strong_wall F.T h.translations hs (ht hi).spatial (ht hi).longitudinal
    have hx : Noether.Tangent F.R (m.u t) (m.G t 0) := by
      simpa using Noether.tangent_of_deriv tx.value (.of_forall fun a => hs.move a)
    have hp := Noether.tangent_of_deriv (ht hi).temporal.value
      (Eventually.mono (Icc_mem_nhds hi.1 hi.2) h.sphere)
    filter_upwards [hx, hp, (ht hi).spin, (ht hi).dx, (ht hi).dt] with y hy hz hs' hx' ht'
    simp only [hs', hx', ht', hy, hz, and_self]
  exact ⟨he.mono fun _ h' => h'.1, he.mono fun _ h' => h'.2⟩

theorem noether : ⟪m.g, m.x⟫ = 0 := by
  rw [space_time_pair h.positive, intervalIntegral.integral_of_le h.positive.le]
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫ y, ⟪m.g (t,y), m.x (t,y)⟫ ∂Noether.cyl ν) = 0 := by
    filter_upwards [on_window h.slices, on_window (P := fun t => t ∈ Ioo 0 T)
      (Eventually.of_forall fun _ h' => h')] with t ht hi
    refine Eq.trans (integral_congr_ae ?_)
      (F.weak_noether J h.covariance h.translations ht.tail
        (h.sphere t ⟨hi.1.le, hi.2.le⟩) ht.spatial ht.longitudinal ht.natural).2.2
    filter_upwards [ht.dx] with y hy
    rw [hy]
  rw [integral_eq_zero_of_ae he, zero_div]

theorem power : ⟪m.g, m.p⟫ = m.change F / T := by
  have ht := F.time_balance h.positive h.ac h.ac_gradient h.sphere m.v m.Gt
    (fun t y => m.g (t,y)) J.jets (h.slices.mono fun t ht hi =>
      ⟨(ht hi).temporal, (ht hi).graph, (ht hi).natural⟩)
  rw [space_time_pair h.positive, change, energy, energy, ← ht]
  congr 1
  rw [intervalIntegral.integral_of_le h.positive.le, intervalIntegral.integral_of_le h.positive.le]
  apply integral_congr_ae
  filter_upwards [on_window h.slices] with t ht
  apply integral_congr_ae
  filter_upwards [ht.dt] with y hy
  rw [hy]

end Path

end MicromagneticDynamicsLaw.Wall
