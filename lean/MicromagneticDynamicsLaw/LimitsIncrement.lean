-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsEvolution

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace


open scoped ENNReal
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {R : Noether.Reference ν} {u v : Noether.Field ν}

/-- Translated velocity on the cylinder, with the translation parameter
as the outer variable. -/
def offset (v : Noether.Field ν) (w : ℝ × ℝ × S) := v (w.2.1 + w.1,w.2.2)

omit [SigmaFinite ν] in
lemma offset_meas (v : Noether.Field ν) : Measurable (offset v) := by
  exact (Lp.stronglyMeasurable v).measurable.comp
    ((measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd)

/-- Integrability over a finite parameter interval and any finite
spatial test set, without L¹ assumptions on the entire cylinder. -/
lemma offset_int (v : Noether.Field ν) (a b : ℝ) {A : Set (ℝ × S)}
    (hf : Noether.cyl ν A < ∞) :
    Integrable (offset v) ((volume.restrict (Ioc a b)).prod ((Noether.cyl ν).restrict A)) := by
  have hsq : Integrable (fun w => ‖offset v w‖^2)
      ((volume.restrict (Ioc a b)).prod (Noether.cyl ν)) := by
    apply (integrable_prod_iff ((offset_meas v).norm.pow_const 2).aestronglyMeasurable).mpr
    have h1 : Integrable (fun z => ‖v z‖ ^ 2) (Noether.cyl ν) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
    constructor
    · exact .of_forall fun t => (Noether.shift_mp ν t).integrable_comp_of_integrable h1
    · refine (integrable_const (‖v‖^2)).congr (.of_forall fun t => ?_)
      simp only [Real.norm_eq_abs,abs_pow,abs_norm]
      exact (norm_formula v).trans (Noether.integral_shift ν t (fun z => ‖v z‖^2)).symm
  have : IsFiniteMeasure ((Noether.cyl ν).restrict A) := ⟨by simpa using hf⟩
  have h2 := hsq.mono_measure (Measure.prod_mono le_rfl
    (show (Noether.cyl ν).restrict A ≤ Noether.cyl ν from Measure.restrict_le_self))
  exact ((memLp_two_iff_integrable_sq_norm
    (offset_meas v).aestronglyMeasurable).mpr h2).integrable (by norm_num)

/-- Identify the L² increment with the pointwise primitive by testing
all finite-measure sets. -/
theorem orbit_increment_le
    (hd : HasDerivAt (fun a => R.move a u) v 0)
    (hc : Continuous (fun a => Noether.translate ν a v)) {a b : ℝ} (hab : a ≤ b) :
    (fun z => ∫ r in a..b, offset v (r,z)) =ᵐ[Noether.cyl ν]
      (R.move b u - R.move a u : Noether.Field ν) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ hf => (offset_int v a b hf).integral_prod_right) ?_ ?_
  · intro A _ hf
    have : IsFiniteMeasure ((Noether.cyl ν).restrict A) := ⟨by simpa using hf⟩
    exact ((Lp.memLp _).restrict A).integrable (by norm_num)
  intro A hA hf
  have hi := offset_int v a b hf
  rw [← integral_integral_swap (f := fun r z => offset v (r,z)) hi]
  apply ext_inner_left ℝ
  intro w
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r ∈ uIcc a b) => Noether.orbit_deriv hd r) (hc.intervalIntegrable a b)
  rw [← integral_inner hi.integral_prod_left, ← L2.inner_indicatorConstLp_eq_inner_setIntegral
    ℝ hA hf.ne, ← hFTC, intervalIntegral.integral_of_le hab, ← integral_inner
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hc.intervalIntegrable a b))]
  apply integral_congr_ae
  filter_upwards with t
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral]
  rw [integral_congr_ae (ae_restrict_of_ae (Noether.translate_ae t v))]
  rfl

theorem orbit_increment (hd : HasDerivAt (fun a => R.move a u) v 0)
    (hc : Continuous (fun a => Noether.translate ν a v)) (a b : ℝ) :
    ∀ᵐ z ∂Noether.cyl ν, (∫ r in a..b, offset v (r,z)) =
      R.wall u (Noether.shift b z) - R.wall u (Noether.shift a z) := by
  have aux (c d : ℝ) (hcd : c ≤ d) :
      ∀ᵐ z ∂Noether.cyl ν, (∫ r in c..d, offset v (r,z)) =
        R.wall u (Noether.shift d z) - R.wall u (Noether.shift c z) := by
    filter_upwards [orbit_increment_le hd hc hcd,Lp.coeFn_sub (R.move d u) (R.move c u),
      R.move_ae d u,R.move_ae c u] with z h1 h2 h3 h4
    rw [h1,h2,Pi.sub_apply,← h3,← h4,Noether.Reference.wall,Noether.Reference.wall,
      add_sub_add_left_eq_sub]
  rcases le_total a b with hab | hba
  · exact aux _ _ hab
  filter_upwards [aux b a hba] with z hz
  rw [intervalIntegral.integral_symm,hz,neg_sub]


omit [SigmaFinite ν] in
lemma offset_meas_interval (v : Noether.Field ν) :
    Measurable (fun w : ℝ × ℝ × S => ∫ a in (0:ℝ)..w.1, offset v (a,w.2)) := by
  have aux (a b : ℝ × ℝ × S → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun w => ∫ r in Ioc (a w) (b w), offset v (r,w.2)) := by
    let A := {p : (ℝ × ℝ × S) × ℝ | p.2 ∈ Ioc (a p.1) (b p.1)}
    have hA : MeasurableSet A := (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have hm : Measurable (fun p : (ℝ × ℝ × S) × ℝ => offset v (p.2,p.1.2)) :=
      (offset_meas v).comp (measurable_snd.prodMk measurable_fst.snd)
    have hi := (hm.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume)
    simp_rw [← integral_indicator measurableSet_Ioc]
    exact hi.measurable
  exact (aux (fun _ => 0) Prod.fst measurable_const measurable_fst).sub
    (aux Prod.fst (fun _ => 0) measurable_fst measurable_const)

/-- The representative on almost every entire longitudinal line is
a single spatial primitive, anchored at a point chosen on that line. -/
theorem orbit_primitive {q : ℝ × S → Vec} (hq : Measurable q)
    (hm : ∀ᵐ z ∂Noether.cyl ν, q z = R.wall u z)
    (hd : HasDerivAt (fun a => R.move a u) v 0) (hc : Continuous (fun a => Noether.translate ν a v)) :
    ∀ᵐ y ∂ν, ∃ b : ℝ, ∀ᵐ x, q (x,y) = q (b,y) + ∫ r in b..x, v (r,y) := by
  have he (a : ℝ) : ∀ᵐ z ∂Noether.cyl ν, (∫ r in (0:ℝ)..a, offset v (r,z)) =
      q (z.1 + a,z.2) - q z := by
    filter_upwards [orbit_increment hd hc 0 a,hm,(Noether.shift_mp ν a).quasiMeasurePreserving.ae hm]
      with z h1 h2 h3
    rw [h1,← h3]
    simp only [Noether.shift_apply,add_zero,Prod.mk.eta,h2]
  have hm' : MeasurableSet {w : ℝ × ℝ × S | (∫ r in (0:ℝ)..w.1, offset v (r,w.2)) =
      q (w.2.1 + w.1,w.2.2) - q w.2} :=
    measurableSet_eq_fun (offset_meas_interval v)
      ((hq.comp ((measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd)).sub
        (hq.comp measurable_snd))
  have h' : ∀ᵐ z ∂Noether.cyl ν, ∀ᵐ a, (∫ r in (0:ℝ)..a, offset v (r,z)) =
      q (z.1 + a,z.2) - q z := (Measure.ae_ae_comm hm').mp (.of_forall he)
  filter_upwards [Path.along h'] with y hy
  obtain ⟨b,hb⟩ := hy.exists
  refine ⟨b,?_⟩
  filter_upwards [(measurePreserving_add_right (volume : Measure ℝ) (-b)).quasiMeasurePreserving.ae hb]
    with x hx
  change (∫ r in (0:ℝ)..(x + -b), v (b+r,y)) = q (b+(x + -b),y) - q (b,y) at hx
  rw [intervalIntegral.integral_comp_add_left (fun r => v (r,y)) b,
    add_zero,show b+(x + -b) = x by ring] at hx
  rw [hx,add_sub_cancel]

end MicromagneticDynamicsLaw.Limits
