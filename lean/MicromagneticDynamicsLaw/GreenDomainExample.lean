-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMISurface
public import MicromagneticDynamicsLaw.GreenDomainStrip
public import MicromagneticDynamicsLaw.FourierProfiles

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.GreenDomain

open MeasureTheory Filter Set DMI
open scoped Topology RealInnerProductSpace

namespace TwistedStrip

open Real MicromagneticDynamicsLaw.Fourier DMI.Strip

abbrev Point := (ℝ × ℝ) × ℝ
abbrev depth : Measure ℝ := volume.restrict (Ioc 0 1)
abbrev μ : Measure Point := vol depth 0 1

/-- On the unit square cross section, rotate the standard wall through
the angle y tanh x. The coordinates of a point are ((z,x),y). -/
def spin (p : Point) : Vec :=
  let x := p.1.2
  let y := p.2
  !₂[sech x * cos (y * tanh x), sech x * sin (y * tanh x), -tanh x]

def gradient (p : Point) : Grad :=
  let x := p.1.2
  let y := p.2
  let t := y * tanh x
  ![!₂[sech x * (-tanh x * cos t + -sin t * (y * sech x ^ 2)),
        sech x * (-tanh x * sin t + cos t * (y * sech x ^ 2)),
        -(sech x ^ 2)],
    !₂[sech x * (-sin t * tanh x), sech x * (cos t * tanh x), 0], 0]

theorem unit (p : Point) : ‖spin p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, DMI.dot]
  simp [spin]
  linear_combination sech p.1.2 ^ 2 * sin_sq_add_cos_sq (p.2 * tanh p.1.2) + sech_sq p.1.2

theorem smooth_sech : ContDiff ℝ 1 sech :=
  contDiff_cosh.inv (fun x => (cosh_pos x).ne')

theorem smooth_tanh : ContDiff ℝ 1 tanh := by
  rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
  exact contDiff_sinh.div contDiff_cosh (fun x => (cosh_pos x).ne')

theorem smooth_component (k : Fin 3) : ContDiff ℝ 1 (fun p => spin p k) := by
  have ht : ContDiff ℝ 1 (fun p : Point => tanh p.1.2) :=
    smooth_tanh.comp (contDiff_snd.comp contDiff_fst)
  have hs : ContDiff ℝ 1 (fun p : Point => sech p.1.2) :=
    smooth_sech.comp (contDiff_snd.comp contDiff_fst)
  fin_cases k <;> simp [spin] <;> fun_prop

theorem measurable_spin : AEStronglyMeasurable spin μ := by
  suffices h : Continuous (fun p => WithLp.ofLp (spin p)) from
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h).aestronglyMeasurable
  exact continuous_pi fun k => (smooth_component k).continuous

theorem dx (z x y : ℝ) (k : Fin 3) :
    HasDerivAt (fun t => spin ((z,t),y) k) (gradient ((z,x),y) 0 k) x := by
  have hs : HasDerivAt sech (-tanh x * sech x) x := by
    unfold sech
    convert (hasDerivAt_cosh x).inv (cosh_pos x).ne' using 1
    rw [tanh_eq_sinh_div_cosh]
    ring
  have h := (tanh_deriv x).const_mul y
  fin_cases k <;> simp [spin, gradient]
  · exact (hs.mul h.cos).congr_deriv (by ring)
  · exact (hs.mul h.sin).congr_deriv (by ring)
  · exact (tanh_deriv x).neg

theorem dy (p : ℝ × ℝ) (y : ℝ) (k : Fin 3) :
    HasDerivAt (fun t => spin (p,t) k) (gradient (p,y) 1 k) y := by
  have h := (hasDerivAt_id' y).mul_const (tanh p.2)
  fin_cases k <;> simp [spin, gradient]
  · exact (h.cos.const_mul (sech p.2)).congr_deriv (by ring)
  · exact (h.sin.const_mul (sech p.2)).congr_deriv (by ring)
  · exact hasDerivAt_const _ _

/-- The vertical derivative vanishes identically. -/
theorem dz (z x y : ℝ) (k : Fin 3) :
    HasDerivAt (fun t => spin ((t,x),y) k) (gradient ((z,x),y) 2 k) z := by
  simpa [gradient, spin] using hasDerivAt_const z (spin ((z,x),y) k)

theorem oriented : OrientedLines depth 0 1 spin gradient := by
  filter_upwards with y
  filter_upwards with z
  refine ⟨fun k a b => ?_, fun k => Eventually.of_forall fun x => (dx z x y k).deriv, ?_, ?_⟩
  · have h : ContDiff ℝ 1 (fun x : ℝ => ((z,x),y)) := by fun_prop
    exact ((smooth_component k).comp h).contDiffOn.absolutelyContinuousOnInterval
  · exact (tanh_top.comp tendsto_neg_atBot_atTop).congr' (Eventually.of_forall
      fun x => by simp [spin])
  · exact tanh_top.neg

theorem lateral : Lateral depth 0 1 spin gradient := by
  filter_upwards with p
  refine ⟨fun k => ?_, fun k => Eventually.of_forall fun y _ => (dy p y k).deriv⟩
  have h : ContDiff ℝ 1 (fun y : ℝ => (p,y)) := by fun_prop
  exact ((smooth_component k).comp h).contDiffOn.absolutelyContinuousOnInterval

theorem gradient_continuous (i k : Fin 3) : Continuous (fun p => gradient p i k) := by
  have ht : Continuous (fun p : Point => tanh p.1.2) :=
    smooth_tanh.continuous.comp (continuous_snd.comp continuous_fst)
  have hs : Continuous (fun p : Point => sech p.1.2) :=
    smooth_sech.continuous.comp (continuous_snd.comp continuous_fst)
  fin_cases i <;> fin_cases k <;> simp [gradient] <;> fun_prop

lemma dx_bound (x y a b : ℝ) (hy : |y| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |sech x * (-tanh x * a + b * (y * sech x ^ 2))| ≤ 2 * sech x := by
  have hs := sech_pos x
  have hs' : |sech x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _), sech_sq]
    exact sub_le_self _ (sq_nonneg _)
  rw [abs_mul, abs_of_pos hs, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_neg, abs_mul, abs_mul]
  have ht := (abs_tanh_lt_one x).le
  calc
    _ ≤ 1 * 1 + 1 * (1 * 1 : ℝ) := by gcongr
    _ = 2 := by norm_num

lemma dy_bound (x a : ℝ) (ha : |a| ≤ 1) :
    |sech x * (a * tanh x)| ≤ 2 * sech x := by
  rw [abs_mul, abs_of_pos (sech_pos x), abs_mul, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sech_pos x).le
  exact (mul_le_of_le_one_right (abs_nonneg a) (abs_tanh_lt_one x).le).trans
    (ha.trans (by norm_num))

theorem gradient_bound (p : Point) (hy : p.2 ∈ Ioc (0 : ℝ) 1) (i k : Fin 3) :
    ‖gradient p i k‖ ≤ 2 * sech p.1.2 := by
  have h : |p.2| ≤ 1 := (abs_of_pos hy.1).le.trans hy.2
  have hs := sech_pos p.1.2
  rw [Real.norm_eq_abs]
  fin_cases i <;> fin_cases k <;> simp [gradient, -abs_mul, -neg_mul]
  · exact dx_bound _ _ _ _ h (abs_cos_le_one _) (by rw [abs_neg]; exact abs_sin_le_one _)
  · exact dx_bound _ _ _ _ h (abs_sin_le_one _) (abs_cos_le_one _)
  · nlinarith [sech_le_one p.1.2]
  · exact dy_bound _ _ (by rw [abs_neg]; exact abs_sin_le_one _)
  · exact dy_bound _ _ (abs_cos_le_one _)
  all_goals positivity

theorem gradient_integrable (i : Fin 3) : Integrable (fun p => gradient p i) μ := by
  have he : envelope 1 = sech := by ext x; simp [envelope]
  have hs : Integrable sech := he ▸ envelope_L1 one_pos
  have hx : Integrable (fun p : Point => sech p.1.2) μ := (hs.comp_snd depth).comp_fst depth
  apply Integrable.of_eval_piLp
  intro k
  refine (hx.const_mul 2).mono' (gradient_continuous i k).aestronglyMeasurable ?_
  have hy : ∀ᵐ p ∂μ, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hy] with p hp
  exact gradient_bound p hp i k

theorem edge_y (p : ℝ × ℝ) :
    edge spin 0 1 1 p = -(tanh p.2 * sin (tanh p.2) * sech p.2) := by
  simp [edge, spin]
  ring

theorem edge_nonpos (p : ℝ × ℝ) : edge spin 0 1 1 p ≤ 0 := by
  rw [edge_y, neg_nonpos]
  apply mul_nonneg _ (sech_pos _).le
  have h : |tanh p.2| ≤ π := (abs_tanh_lt_one _).le.trans (by linarith [pi_gt_three])
  rcases le_total 0 (tanh p.2) with hp | hp
  · exact mul_nonneg hp (sin_nonneg_of_nonneg_of_le_pi hp (abs_le.mp h).2)
  · refine mul_nonneg_of_nonpos_of_nonpos hp ?_
    have hs := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hp) (neg_le.mp (abs_le.mp h).1)
    simpa using hs

theorem edge_negative {p : ℝ × ℝ} (hx : 0 < p.2) : edge spin 0 1 1 p < 0 := by
  rw [edge_y, neg_lt_zero]
  have ht : 0 < tanh p.2 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos _)
  have hs := sin_pos_of_pos_of_lt_pi ht ((tanh_lt_one _).trans (by linarith [pi_gt_three]))
  exact mul_pos (mul_pos ht hs) (sech_pos _)

/-- The integrated lateral term has strict sign, despite vanishing
longitudinal end products. No claim of a dynamical solution is made. -/
theorem nonzero_edge :
    (∫ p, edge spin 0 1 1 p ∂depth.prod volume) < 0 := by
  have hi := (face_y (show (0 : ℝ) ≤ 1 by norm_num)
    (products_of_unit measurable_spin (Eventually.of_forall unit) gradient_integrable)
    lateral 1).1
  have hp : 0 < ∫ p, -edge spin 0 1 1 p ∂depth.prod volume := by
    refine (integral_pos_iff_support_of_nonneg (fun p => neg_nonneg.mpr (edge_nonpos p))
      hi.neg).mpr ?_
    have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ⊆
        Function.support (fun p => -edge spin 0 1 1 p) := by
      intro p hp
      exact neg_ne_zero.mpr (edge_negative (p := p) hp.2.1).ne
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Measure.prod_prod, depth, Measure.restrict_apply measurableSet_Ioc, inter_self,
      Real.volume_Ioc]
    norm_num
  simpa only [integral_neg, neg_pos] using hp

/-- Explicit instance of the strip formula on a three-dimensional strip
with a nonzero lateral correction for the bulk DMI coefficient. -/
theorem derivative (Di Db : ℝ) :
    HasDerivAt (energy μ Di Db spin gradient)
      (-2 * Di * (∫ p, across (spin p) (gradient p) ∂μ) +
        Di * (∫ p, edge spin 0 1 0 p ∂depth.prod volume) +
       (-2 * Db * (∫ p, along (spin p) (gradient p) ∂μ) +
        Db * (∫ p, edge spin 0 1 1 p ∂depth.prod volume))) 0 :=
  (strip_of_oriented zero_le_one measurable_spin (Eventually.of_forall unit)
    gradient_integrable oriented lateral Di Db).2

end TwistedStrip

end MicromagneticDynamicsLaw.GreenDomain
