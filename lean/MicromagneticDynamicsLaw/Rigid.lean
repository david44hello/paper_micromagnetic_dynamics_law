-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.WallLaw
public import MicromagneticDynamicsLaw.Transport
public import MicromagneticDynamicsLaw.Joint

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

/-- The derivative of a spatial translation curve at a good time is
the actual first column of the weak gradient. -/
lemma longitudinal_derivative (h : m.Regular F J) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    HasDerivAt (fun r => F.R.move r (m.u t)) (m.G t 0) 0 := by
  apply on_window
  filter_upwards [h.slices] with t ht
  intro hi
  exact (J.strong_wall F.T h.translations (h.sphere t ⟨hi.1.le, hi.2.le⟩)
    (ht hi).spatial (ht hi).longitudinal).value

lemma speed_residual (h : m.Regular F J) {c : ℝ} (hp : m.p = (-c) • m.x) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt m.u ((-c) • m.G t 0) t := by
  have he : ∀ᵐ z ∂filmMeasure T ν, m.p z = (-c) • m.x z := by
    rw [hp]
    exact Lp.coeFn_smul _ _
  unfold filmMeasure window at he
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr
    (inv_pos.mpr h.positive))] at he
  filter_upwards [on_window h.slices, Measure.ae_ae_of_ae_prod he] with t ht hd
  apply ht.temporal.value.congr_deriv
  apply Lp.ext
  filter_upwards [ht.dx, ht.dt, hd, Lp.coeFn_smul (-c) (m.G t 0)] with y hx hy hz hs
  exact hy.symm.trans (hz.trans ((congrArg (fun z : Vec => (-c) • z) hx).trans hs.symm))

theorem rigid (h : m.Regular F J) {c : ℝ} (hp : m.p = (-c) • m.x)
    {r t : ℝ} (hr : r ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂Noether.cyl ν,
      F.R.wall (m.u t) z = F.R.wall (m.u r) (Noether.shift (-c*(t-r)) z) :=
  Noether.frozen_ae J F.R m.u (fun t => m.G t 0) c T h.positive h.ac
    ((longitudinal_derivative h).and (speed_residual h hp)) hr ht

theorem simultaneous [IsFiniteMeasure ν] (h : m.Regular F J) (he : m.Ends)
    {α s H : ℝ} (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hd : m.Driven α 0 s 0 H 0 0) (hE : m.change F = 0) (hP : m.phase = 0) :
    let c := m.load H / (α*s*m.stiffness)
    (m.speed = c ∧ m.speed = H * m.width / (2 * α * s)) ↔
      m.p = (-c) • m.x ∧ m.x = (-(2/m.width)) • m.axis.axial := by
  obtain ⟨hb,hp⟩ := force_and_power h he hd
  simp only [hE, hP, zero_div, inner_zero_left, mul_zero, zero_mul, zero_add, add_zero,
    sub_zero] at hb hp
  have hF : 0 < m.load H := mul_pos (mul_pos (by norm_num) h.area) hH
  have hu : H * m.width / (2 * α * s) = m.load H * m.width / (4*m.Sarea*α*s) := by
    have hS := h.area
    unfold load
    field_simp
    ring
  rw [hu]
  exact Sharp.joint m.axis m.x m.p α s (m.Sarea) _ _ ha hs hF h.area hb hp (jump h he)

theorem residual_ae (h : m.Regular F J) {k : ℝ}
    (hx : m.x = (-k) • m.axis.axial) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂Noether.cyl ν,
      m.G t 0 y = (-k) • tangent (F.R.wall (m.u t) y) m.axis.z := by
  have he : ∀ᵐ r ∂filmMeasure T ν, m.x r = (-k) • tangent (m.q.m r) m.axis.z := by
    rw [hx]
    filter_upwards [Lp.coeFn_smul (-k) m.axis.axial, m.axis.axial_ae] with r h1 h2
    simp only [h1, Pi.smul_apply, h2]
  unfold filmMeasure window at he
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr
    (inv_pos.mpr h.positive))] at he
  filter_upwards [on_window h.slices, Measure.ae_ae_of_ae_prod he] with t ht he'
  filter_upwards [ht.dx, ht.spin, he'] with y h1 h2 h3
  exact h1.symm.trans (h3.trans (by rw [h2]))

end Path

end MicromagneticDynamicsLaw.Wall
