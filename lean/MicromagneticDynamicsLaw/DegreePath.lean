-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DegreeLift
public import MicromagneticDynamicsLaw.DynamicsTorus

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Degree
open MicromagneticDynamicsLaw.Dynamics Complex

namespace Hopf

/-! ## Transport of the eigenvector along a straight edge -/

def phase (a : ℝ) := Complex.exp (a * I)

theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  rw [phase, ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem path_estimate {a b : ℝ} (hab : a ≤ b)
    {s d : ℝ → S} {A : ℝ → ℝ} (hd : ∀ x, HasDerivAt s (d x) x)
    (hc : Continuous d) (ha : Continuous A) :
    ‖s b - phase (∫ x in a..b, A x) • s a‖ ≤
      ∫ x in a..b, ‖d x - (A x * I) • s x‖ := by
  let B := fun x => (∫ r in a..b, A r) - ∫ r in a..x, A r
  let u := fun x => phase (B x) • s x
  let w := fun x => phase (B x) • (d x - (A x * I) • s x)
  have hB (x : ℝ) : HasDerivAt B (-A x) x :=
    (ha.integral_hasStrictDerivAt a x).hasDerivAt.const_sub _
  have hd' (x : ℝ) : HasDerivAt u (w x) x := by
    have h := (((hB x).ofReal_comp.mul_const I).cexp).smul (hd x)
    have he : w x = phase (B x) • d x + (phase (B x) * ((↑(-A x) : ℂ) * I)) • s x := by
      unfold w
      simp only [smul_add, ofReal_neg, neg_mul, mul_neg, neg_smul, mul_smul, sub_eq_add_neg, smul_neg]
    rw [he]
    exact h
  have hs : Continuous s := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hB' : Continuous B := continuous_iff_continuousAt.mpr fun x => (hB x).continuousAt
  have hw : Continuous w := by unfold w phase; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x)
    (hw.intervalIntegrable a b)
  have he : u b - u a = s b - phase (∫ x in a..b, A x) • s a := by
    simp [u,B,phase]
  rw [← he, ← hi]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq (by
    simp only [w,norm_smul,norm_phase,one_mul])

theorem two_edges {x y z : S} {a b c d : ℝ}
    (h : ‖y - phase a • x‖ ≤ c) (k : ‖z - phase b • y‖ ≤ d) :
    ‖z - phase (a+b) • x‖ ≤ c + d := by
  have hl : ‖phase b • y - phase (a+b) • x‖ ≤ c := by
    rw [phase_add, mul_comm, mul_smul, ← smul_sub, norm_smul, norm_phase, one_mul]
    exact h
  rw [add_comm c d]
  rw [← dist_eq_norm] at k hl ⊢
  exact (dist_triangle z (phase b • y) (phase (a+b) • x)).trans (add_le_add k hl)

theorem close_loop {x y : S} {a b c d : ℝ} (hx : ‖x‖ = 1)
    (h : ‖y - phase a • x‖ ≤ c) (k : ‖y - phase b • x‖ ≤ d) :
    ‖phase (a-b) - 1‖ ≤ c + d := by
  have he : ‖phase a • x - phase b • x‖ = ‖phase (a-b) - 1‖ := by
    rw [← sub_smul, norm_smul, hx, mul_one]
    calc
      _ = ‖(phase (a-b) - 1) * phase b‖ := by
        rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
      _ = _ := by rw [norm_mul, norm_phase, mul_one]
  rw [← he]
  rw [← dist_eq_norm] at h k ⊢
  exact (dist_triangle _ y _).trans (add_le_add ((dist_comm _ _).le.trans h) k)

section
variable {f : Plane → V}

theorem edgeX (E : Frame f) (hf : ContDiff ℝ 2 f) {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    ‖E.s (b,y) - phase (∫ x in Icc a b, E.A ex (x,y)) • E.s (a,y)‖ ≤
      ∫ x in Icc a b, ‖D ex f (x,y)‖ / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun t => E.s (t,y)) (D ex E.s (x,y)) x :=
    (E.smooth.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have h := path_estimate hab hd ((smooth_D E.smooth ex).continuous.comp
    (show Continuous (fun x : ℝ => (x,y)) by fun_prop))
    ((E.smooth_A ex).continuous.comp (show Continuous (fun x : ℝ => (x,y)) by fun_prop))
  simpa only [Function.comp_apply, E.horizontal hf, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc] using h

theorem edgeY (E : Frame f) (hf : ContDiff ℝ 2 f) {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    ‖E.s (x,b) - phase (∫ y in Icc a b, E.A ey (x,y)) • E.s (x,a)‖ ≤
      ∫ y in Icc a b, ‖D ey f (x,y)‖ / 2 := by
  have hd (y : ℝ) : HasDerivAt (fun t => E.s (x,t)) (D ey E.s (x,y)) y :=
    (E.smooth.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have h := path_estimate hab hd ((smooth_D E.smooth ey).continuous.comp
    (show Continuous (fun y : ℝ => (x,y)) by fun_prop))
    ((E.smooth_A ey).continuous.comp (show Continuous (fun y : ℝ => (x,y)) by fun_prop))
  simpa only [Function.comp_apply, E.horizontal hf, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc] using h

end

/-! ## Green's formula on a closed rectangle -/

section

theorem X_int (B : Box) {g : Plane → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ p in B.base, D ex g p) =
      (∫ y in Icc B.c B.d, g (B.b,y)) - ∫ y in Icc B.c B.d, g (B.a,y) := by
  have hc : Continuous (D ex g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact B.base) (μ := volume)
  have hd (y x : ℝ) : HasDerivAt (fun t => g (t,y)) (D ex g (x,y)) x :=
    (hg.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hf (x : ℝ) : IntegrableOn (fun y => g (x,y)) (Icc B.c B.d) :=
    (hg.continuous.comp (f := fun y => (x,y)) (by fun_prop)).continuousOn.integrableOn_compact
      isCompact_Icc
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Box.base, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi,
    ← integral_sub (hf _) (hf _)]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    integral_partial B.hx (hd y) (by fun_prop))

theorem Y_int (B : Box) {g : Plane → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ p in B.base, D ey g p) =
      (∫ x in Icc B.a B.b, g (x,B.d)) - ∫ x in Icc B.a B.b, g (x,B.c) := by
  have hc : Continuous (D ey g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd (x y : ℝ) : HasDerivAt (fun t => g (x,t)) (D ey g (x,y)) y :=
    (hg.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have hf (y : ℝ) : IntegrableOn (fun x => g (x,y)) (Icc B.a B.b) :=
    (hg.continuous.comp (f := fun x => (x,y)) (by fun_prop)).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [B.planar_slice hc, ← integral_sub (hf _) (hf _)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    integral_partial B.hy (hd x) (by fun_prop))

variable {f : Plane → V}

theorem stokes (E : Frame f) (hf : ContDiff ℝ 2 f) (B : Box) :
    2 * Real.pi * (∫ p in B.base, area f ex ey p) =
    ((∫ x in Icc B.a B.b, E.A ex (x,B.c)) + ∫ y in Icc B.c B.d, E.A ey (B.b,y)) -
    ((∫ y in Icc B.c B.d, E.A ey (B.a,y)) + ∫ x in Icc B.a B.b, E.A ex (x,B.d)) := by
  have hi (v w : Plane) : Integrable (D v (E.A w)) (volume.restrict B.base) :=
    (Continuous.clm_apply ((E.smooth_A w).continuous_fderiv (by simp))
      (continuous_const (y := v))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  rw [← integral_const_mul]
  simp_rw [← E.curl hf]
  rw [integral_sub (hi ex ey) (hi ey ex), X_int B (E.smooth_A ey), Y_int B (E.smooth_A ex)]
  ring

/-- Boundary length controls the discrepancy from integer charge. -/
theorem estimate (E : Frame f) (hf : ContDiff ℝ 2 f) (B : Box) :
    ‖phase (2 * Real.pi * (∫ p in B.base, area f ex ey p)) - 1‖ ≤
      ((∫ x in Icc B.a B.b, ‖D ex f (x,B.c)‖ / 2) + ∫ y in Icc B.c B.d, ‖D ey f (B.b,y)‖ / 2) +
      ((∫ y in Icc B.c B.d, ‖D ey f (B.a,y)‖ / 2) + ∫ x in Icc B.a B.b, ‖D ex f (x,B.d)‖ / 2) := by
  rw [stokes E hf]
  exact close_loop (E.unit _) (two_edges (edgeX E hf B.hx B.c) (edgeY E hf B.hy B.b))
    (two_edges (edgeY E hf B.hy B.a) (edgeX E hf B.hx B.d))

end

end Hopf

end MicromagneticDynamicsLaw.Degree
