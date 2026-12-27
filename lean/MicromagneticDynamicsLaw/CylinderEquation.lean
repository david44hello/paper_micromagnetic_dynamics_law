-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.CylinderTests

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether Noether.Cylinder
open Real Set
open scoped ContDiff Matrix

namespace CylinderTest

variable {L : ℝ} [Fact (0 < L)] {m : Magnet} {h : ℝ}

def source (m : Magnet) (h x z : ℝ) :=
  (Ioo (-h/2) (h/2)).indicator (fun _ => m.z x) z

theorem source_local (L : ℝ) [Fact (0 < L)] (m : Magnet) (h : ℝ) :
    Local L (source m h) := by
  have hm : Measurable (fun p : Point L => m.z p.1) :=
    m.reg.continuous.measurable.comp measurable_fst
  have hn : Measurable (line (L := L) (source m h)) :=
    hm.indicator (measurable_snd.snd measurableSet_Ioo)
  refine (continuous_const (y := (1:ℝ))).locallyIntegrable.mono hn.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_one]
  unfold line source
  by_cases hp : p.2.2 ∈ Ioo (-h/2) (h/2)
  · rw [indicator_of_mem hp]
    exact (PiLp.norm_apply_le (m.r p.1) 2).trans_eq (m.unit p.1)
  · simp [hp]

theorem source_pair (hh : 0 < h) (m : Magnet) (x : ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ z, source m h x z * deriv g z) = m.z x * (g (h/2) - g (-(h/2))) := by
  have he : (fun z => source m h x z * deriv g z) =
      (Ioo (-h/2) (h/2)).indicator (fun z => m.z x * deriv g z) := by
    funext z
    by_cases hz : z ∈ Ioo (-h/2) (h/2) <;> simp [source,hz]
  rw [he,integral_indicator measurableSet_Ioo,integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -h/2 ≤ h/2 by linarith),neg_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hg.differentiable one_ne_zero t).hasDerivAt)
      ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)]

theorem normal_parts {t r : ℝ → ℝ → ℝ} (hh : 0 < h)
    (ht : Local L t) (hr : Local L r)
    (he : ∀ x (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, t x z * deriv g z) = (∫ z, r x z * g z) + m.z x * (g (h/2) - g (-(h/2))))
    (g : Test L) :
    (∫ p, line t p * (g.diff 2).val p ∂μ L) =
      (∫ p, line r p * g.val p ∂μ L) + ∫ p, normalCharge m h p * (g.diff 2).val p ∂μ L := by
  have h₁ := paired ht (g.diff 2)
  have h₂ := paired hr g
  have h₃ := paired (source_local L m h) (g.diff 2)
  change _ = _ + ∫ p, line (source m h) p * (g.diff 2).val p ∂μ L
  rw [integral_prod _ h₁,integral_prod _ h₂,integral_prod _ h₃,
    ← integral_add h₂.integral_prod_left h₃.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae,h₃.prod_right_ae] with x hx hy hz
  rw [integral_prod _ hx,integral_prod _ hy,integral_prod _ hz,
    ← integral_add hy.integral_prod_left hz.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with y
  have hq := he x _ (z_reg g x y) (z_supp g x y)
  rw [← source_pair hh m x (z_reg g x y)] at hq
  simp_rw [(fun z => (z_deriv g x z y).deriv)] at hq
  exact hq

/-- The three-dimensional Laplacian tested on the full periodic family.
The x primitive and the z primitive contribute opposite bulk terms.
The only remainder is the jump across the two faces. -/
theorem equation {u v t r : ℝ → ℝ → ℝ} (hh : 0 < h)
    (hu : Local L u) (hv : Local L v) (ht : Local L t) (hr : Local L r)
    (hx : ∀ z x, HasDerivAt (fun a => u a z) (v x z) x)
    (hx₂ : ∀ z x, HasDerivAt (fun a => v a z) (r x z) x)
    (hc : ∀ z, Continuous (fun x => r x z))
    (hz : ∀ x (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, u x z * deriv g z) = -(∫ z, t x z * g z))
    (hz₂ : ∀ x (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, t x z * deriv g z) = (∫ z, r x z * g z) + m.z x * (g (h/2) - g (-(h/2))))
    (g : Test L) :
    laplaceTest (line u) g = -(∫ p, normalCharge m h p * (g.diff 2).val p ∂μ L) := by
  have cx (z : ℝ) : Continuous (fun x => v x z) :=
    continuous_iff_continuousAt.mpr fun x => (hx₂ z x).continuousAt
  unfold laplaceTest
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => paired hu ((g.diff i).diff i)), Fin.sum_univ_three,
    parts hu hv hx cx (g.diff 0), parts hv hr hx₂ hc g,
    y_pair_zero (g.diff 1) u (paired hu _),depth hu ht hz (g.diff 2),
    normal_parts hh ht hr hz₂ g]
  ring

end CylinderTest

end MicromagneticDynamicsLaw.Fourier.Periodic
