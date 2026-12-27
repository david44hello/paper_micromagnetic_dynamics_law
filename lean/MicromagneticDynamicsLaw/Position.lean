-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.WallLaw
public import MicromagneticDynamicsLaw.FerriBridgeEnds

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

open Ferri.Bridge

/-- Projection of the fixed axis on the time slice. -/
theorem axial_slice (h : m.Regular F J) (hz : m.axis.z = Ferri.axis) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∃ z : Noether.Field ν,
      (∀ᵐ y ∂Noether.cyl ν, z y = m.axis.axial (t,y)) ∧
      (∀ᵐ y ∂Noether.cyl ν, z y = tangent (F.R.wall (m.u t) y) Ferri.axis) := by
  have he := m.axis.axial_ae
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable m.axis.axial)).mp (Lp.memLp m.axis.axial)
  unfold filmMeasure window at he hi
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr
    (inv_pos.mpr h.positive))] at he
  rw [integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr h.positive))
    ENNReal.ofReal_ne_top] at hi
  filter_upwards [on_window h.slices, Measure.ae_ae_of_ae_prod he, hi.prod_right_ae]
    with t ht ht' hi'
  have hm := (Lp.stronglyMeasurable m.axis.axial).comp_measurable
    (measurable_const (a := t) |>.prodMk measurable_id)
  have hh : MemLp (fun y => m.axis.axial (t,y)) 2 (Noether.cyl ν) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi'
  refine ⟨hh.toLp _, hh.coeFn_toLp, ?_⟩
  filter_upwards [hh.coeFn_toLp, ht', ht.spin] with y h1 h2 h3
  exact h1.trans (h2.trans (by rw [h3, hz]))

def position (m : Path ν T) (t : ℝ) :=
  (∫ y, ⟪Ferri.axis, m.u t y⟫ ∂Noether.cyl ν) / (2 * m.Sarea)

theorem position_derivative (h : m.Regular F J) (hz : m.axis.z = Ferri.axis)
    (ho : Oriented F.T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt m.position
      ((∫ y, ⟪m.axis.z, m.p (t,y)⟫ ∂Noether.cyl ν) / (2 * m.Sarea)) t := by
  filter_upwards [on_window h.slices, axial_slice h hz,
    on_window (P := fun t => t ∈ Ioo 0 T) (Eventually.of_forall fun _ hi => hi)]
    with t ht hs hi
  obtain ⟨z, _, hzt⟩ := hs
  have hus := h.sphere t ⟨hi.1.le, hi.2.le⟩
  have hiu (s : ℝ) (hs : Noether.OnSphere F.R (m.u s)) :
      Integrable (fun y => ⟪Ferri.axis, m.u s y⟫) (Noether.cyl ν) := by
    have h0 : Noether.OnSphere F.R 0 := by
      filter_upwards [F.T.unit, Lp.coeFn_zero (E := Vec) (p := 2)
        (μ := Noether.cyl ν)] with y hy hz'
      simpa only [Noether.Reference.wall, hz', Pi.zero_apply, add_zero] using hy
    apply ((excessZ_int ho hs).sub (excessZ_int ho h0)).congr
    filter_upwards [Lp.coeFn_zero (E := Vec) (p := 2) (μ := Noether.cyl ν)] with y hz'
    simp only [Pi.sub_apply, excessZ, Noether.Reference.wall, hz', Pi.zero_apply, add_zero,
      inner_sub_right, inner_add_right]
    ring
  have hd : HasDerivAt (fun s => ∫ y, ⟪Ferri.axis, m.u s y⟫ ∂Noether.cyl ν)
      ⟪z, m.v t⟫ t := by
    apply Noether.deriv_of_remainder (C := (1/2 : ℝ)) ht.temporal.value
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hst
    have hu := h.sphere s hst
    apply Noether.integral_remainder (hiu s hu) (hiu t hus)
    filter_upwards [hu, hus, hzt] with y hy hy' hyz
    have eq : m.u s y - m.u t y = F.R.wall (m.u s) y - F.R.wall (m.u t) y := by
      unfold Noether.Reference.wall
      abel
    have hb := abs_real_inner_le_norm (F.R.wall (m.u t) y) Ferri.axis
    rw [hy', ← ez_axis, Noether.ez_norm, one_mul, ez_axis] at hb
    rw [← inner_sub_right, eq, hyz, tangent, inner_sub_left, real_inner_smul_left, chord hy' hy,
      sub_sub_cancel, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<1/2),
      abs_of_nonneg (sq_nonneg ‖F.R.wall (m.u s) y - F.R.wall (m.u t) y‖)]
    exact mul_le_of_le_one_left (by positivity) hb
  apply (hd.div_const _).congr_deriv
  rw [L2.inner_def, hz]
  congr 1
  apply integral_congr_ae
  have htan := Noether.tangent_of_deriv ht.temporal.value
    (Eventually.mono (Icc_mem_nhds hi.1 hi.2) h.sphere)
  filter_upwards [hzt, htan, ht.dt] with y h1 h2 h3
  rw [h1, tangent_pair _ _ _ h2, h3]
end Path

end MicromagneticDynamicsLaw.Wall
