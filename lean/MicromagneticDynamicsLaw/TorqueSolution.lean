-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueSlab

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether Noether.Cylinder Fourier.Periodic

variable {L h : ℝ} [Fact (0 < L)] {T α γe μ₀ Hz : ℝ}
  {F : Film (sectionMeasure L h) (Ext L)}
  {m : Path (sectionMeasure L h) T}

/-- Pointwise Gilbert equation for the physical effective field. The
representing internal gradient g in the Robin pairing is tangent. -/
def GilbertField (m : Path (sectionMeasure L h) T)
    (F : Film (sectionMeasure L h) (Ext L)) (α γe Hz : ℝ) :=
  ∀ᵐ r ∂filmMeasure T (sectionMeasure L h),
    let eff := Hz • DMI.z - (F.μ₀ * F.M)⁻¹ • m.g r
    m.p r = (-(F.μ₀ * γe)) • J (m.q.m r) eff + α • J (m.q.m r) (m.p r)

/-- Data of one strong wall. Slice supplies the distributional spatial
derivatives, time derivative in the graph norm and weak Robin pairing.
No translation, force, torque, energy or capacity law is assumed. -/
structure Solution (m : Path (sectionMeasure L h) T)
    (F : Film (sectionMeasure L h) (Ext L)) (α γe Hz : ℝ) : Prop where
  positive : 0 < T
  axis : m.axis.z = DMI.z
  ends : m.Ends
  measurable : Measurable m.q.m
  sphere : ∀ t ∈ Icc 0 T, OnSphere F.R (m.u t)
  ac : AbsolutelyContinuousOnInterval m.u 0 T
  gradient : ∀ i, AbsolutelyContinuousOnInterval (fun t => m.G t i) 0 T
  slices : ∀ᵐ t, t ∈ Ioo 0 T → m.Slice F (TestFamily.interior L h) t
  tangent : m.q.Tangent m.g
  gilbert : GilbertField m F α γe Hz

theorem field_projection {v g : Vec} {a : ℝ} (ha : 0 < a) (hg : ⟪v,g⟫ = 0)
    (Hz : ℝ) :
    a • tangent v (Hz • DMI.z - a⁻¹ • g) =
      -g + (a * Hz) • tangent v DMI.z := by
  rw [tangent, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hg,
    mul_zero, sub_zero, smul_sub, smul_sub, smul_inv_smul₀ ha.ne', tangent]
  module

/-- Recover the normalized space-time force equation from Gilbert. -/
theorem Solution.driven (sol : Solution m F α γe Hz)
    (hr : m.Regular F (TestFamily.interior L h)) (hp : 0 < F.μ₀)
    (hs : 0 < F.M) (hg : 0 < γe) :
    m.Driven α 0 (F.M / γe) 0 (load F Hz) 0 0 := by
  let eff := fun r => Hz • DMI.z - (F.μ₀ * F.M)⁻¹ • m.g r
  apply Path.of_gilbert hr α 0 (F.M / γe) 0 (load F Hz) (F.μ₀ * γe) 0 0
    eff 0 (fun _ => 0)
  · filter_upwards [sol.tangent, Lp.coeFn_zero Vec 2 (filmMeasure T (sectionMeasure L h))]
      with r ht hz
    rw [hz, Pi.zero_apply, sub_zero, sol.axis, show F.M / γe * (F.μ₀ * γe) = F.μ₀ * F.M by field_simp]
    exact field_projection (mul_pos hp hs) ht Hz
  · filter_upwards [Lp.coeFn_zero Vec 2 (filmMeasure T (sectionMeasure L h))] with r hz
    rw [hz, Pi.zero_apply, map_zero, smul_zero]
  · filter_upwards [sol.gilbert] with r he
    simpa only [Gilbert, eff, zero_smul, add_zero, mul_zero] using he

variable {D : Model L h} {A : Exchange (sectionMeasure L h)}
  {Φ : Anisotropy (AddCircle L × ℝ)} {Di Db : ℝ}

/-- Translation covariance follows from the periodic reference Maxwell data. -/
theorem regular (hh : 0 < h) (hsol : Solution m (medium D A Φ Di Db μ₀) α γe Hz) :
    m.Regular (medium D A Φ Di Db μ₀) (TestFamily.interior L h) := by
  have hv : 0 < m.Sarea := by rw [area_eq hh]; exact mul_pos Fact.out hh
  exact ⟨hsol.positive,hv,hsol.measurable,hsol.sphere,hsol.ac,hsol.gradient,
    D.X.covariant_of_poisson (slab L h) D.P.reference D.M D.poisson,
    shift_continuous L h,hsol.slices⟩

/-- All inputs for the weak capacity theorem follow from the strong
Gilbert solution with a positive field. -/
theorem solution_window (hh : 0 < h) (hp : 0 < μ₀) (hg : 0 < γe) (hH : 0 < Hz)
    (hsol : Solution m (medium D A Φ Di Db μ₀) α γe Hz) :
    Window m (medium D A Φ Di Db μ₀) (TestFamily.interior L h) α (D.M/γe) Hz := by
  have hr := regular hh hsol
  exact of_regular hr hsol.axis hsol.ends
    ((material D A Φ Di Db hp hg).load_pos hH) (hsol.driven hr hp D.positive hg)

/-- The work in the strong spin balance is the time average of the
literal density derivative. -/
theorem solution_torque (hh : 0 < h) (hsol : Solution m (medium D A Φ 0 0 μ₀) α γe Hz) :
    m.torque = (∫ t in Ioc 0 T, literal (medium D A Φ 0 0 μ₀) m t) / T := by
  have hr := regular hh hsol
  exact (torque_eq hr hsol.axis).trans (mean_literal (Limits.evolution_of_regular hr) rfl rfl)

end MicromagneticDynamicsLaw.Torque
