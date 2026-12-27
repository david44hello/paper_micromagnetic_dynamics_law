-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.TestFamilyDensity
public import MicromagneticDynamicsLaw.TestFamilyDerivative

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether.TestFamily

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set
open scoped ContDiff

/-! Translation of scalar test jets on the line and circle. -/

open Cylinder

variable {L : ℝ} [Fact (0 < L)] {Z : Set ℝ}

omit [Fact (0 < L)] in
theorem chart_x (p : Point L) (a : ℝ) :
    p + cover L (a • axis 0) = shift a p := by
  ext <;> simp [axis, cover]

omit [Fact (0 < L)] in
theorem chart_y (p : Point L) (a : ℝ) :
    p + cover L (a • axis 1) = side L a p := by
  change _ = (p.1, p.2.1 + (a : AddCircle L), p.2.2)
  ext <;> simp [axis, cover]

namespace Test

variable (g : Test L Z)

def xmove (a : ℝ) : Test L Z := g.move (a • axis 0) (by simp [axis])
def ymove (a : ℝ) : Test L Z := g.move (a • axis 1) (by simp [axis])

omit [Fact (0 < L)] in
theorem xmove_val (a : ℝ) (p : Point L) : (g.xmove a).val p = g.val (shift a p) :=
  congrArg g.val (chart_x p a)

omit [Fact (0 < L)] in
theorem ymove_val (a : ℝ) (p : Point L) : (g.ymove a).val p = g.val (side L a p) :=
  congrArg g.val (chart_y p a)

omit [Fact (0 < L)] in
theorem xmove_diff (a : ℝ) (i : Fin 3) (p : Point L) :
    ((g.xmove a).diff i).val p = (g.diff i).val (shift a p) := by
  unfold xmove
  rw [diff_move, chart_x]

omit [Fact (0 < L)] in
theorem ymove_diff (a : ℝ) (i : Fin 3) (p : Point L) :
    ((g.ymove a).diff i).val p = (g.diff i).val (side L a p) := by
  unfold ymove
  rw [diff_move, chart_y]

variable (ν : Measure (AddCircle L × ℝ)) [SigmaFinite ν]
  [IsFiniteMeasureOnCompacts (cyl ν)]

omit [Fact (0 < L)] in
theorem x_ae (a : ℝ) :
    ∀ᵐ p ∂cyl ν, translate ν a (g.elem ν) p = g.val (shift a p) := by
  filter_upwards [translate_ae a (g.elem ν),
    (shift_mp ν a).quasiMeasurePreserving.ae (g.elem_ae ν)] with p hp hq
  rw [hp, hq]

omit [Fact (0 < L)] in
theorem xmove_jet (a : ℝ) :
    (g.xmove a).jet ν =
      (translate ν a (g.elem ν), fun i => translate ν a ((g.diff i).elem ν)) := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(g.xmove a).elem_ae ν, g.x_ae ν a] with p hp hq
    exact hp.trans ((g.xmove_val a p).trans hq.symm)
  · funext i
    apply Lp.ext
    filter_upwards [((g.xmove a).diff i).elem_ae ν, (g.diff i).x_ae ν a] with p hp hq
    exact hp.trans ((g.xmove_diff a i p).trans hq.symm)

variable [IsLocallyFiniteMeasure (cyl ν)] [(cyl ν).InnerRegularCompactLTTop]

omit [Fact (0 < L)] [IsFiniteMeasureOnCompacts (cyl ν)] in
theorem x_continuous (u : Scalar ν) : Continuous (fun a => translate ν a u) := by
  let F (a : ℝ) : C(Point L, Point L) := ⟨fun p => (p.1 + a, p.2), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × Point L => (p.2.1 + p.1, p.2.2))
    fun_prop
  have hm (a : ℝ) : MeasurePreserving (F a) (cyl ν) (cyl ν) := shift_mp ν a
  exact (continuous_const (y := u)).compMeasurePreservingLp hF hm (by simp)

omit [Fact (0 < L)] in
theorem x_derivative (a : ℝ) :
    HasDerivAt (fun s => translate ν (-s) (g.elem ν))
      (-translate ν (-a) ((g.diff 0).elem ν)) a := by
  apply g.derivative 0 _ (fun t => -translate ν (-t) ((g.diff 0).elem ν))
  · intro t
    filter_upwards [g.x_ae ν (-t)] with p hp
    rw [path, chart_x, hp]
  · intro t
    filter_upwards [Lp.coeFn_neg (translate ν (-t) ((g.diff 0).elem ν)),
      (g.diff 0).x_ae ν (-t)] with p hp hq
    rw [hp, Pi.neg_apply, hq, path, chart_x]
  · exact ((x_continuous ν _).comp continuous_neg).neg

omit [Fact (0 < L)] [IsLocallyFiniteMeasure (cyl ν)] [(cyl ν).InnerRegularCompactLTTop] in
theorem x_cutoff :
    ∃ B, MeasurableSet B ∧ cyl ν B ≠ ⊤ ∧
      (∀ᶠ a in 𝓝 (0 : ℝ), ∀ᵐ p ∂cyl ν, p ∉ B → translate ν (-a) (g.elem ν) p = 0) ∧
      (∀ᵐ p ∂cyl ν, p ∉ B → (g.diff 0).elem ν p = 0) := by
  have hk := g.window_compact (axis 0) 0
  refine ⟨_, hk.measurableSet, hk.measure_lt_top.ne, ?_, ?_⟩
  · filter_upwards [Icc_mem_nhds (show (0:ℝ)-1 < 0 by norm_num)
      (show (0:ℝ) < 0+1 by norm_num)] with a ha
    filter_upwards [g.x_ae ν (-a)] with p hp
    intro hn
    rw [hp, ← chart_x]
    exact g.vanishes ha hn
  · filter_upwards [(g.diff 0).elem_ae ν] with p hp
    intro hn
    rw [hp]
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    apply hn
    refine ⟨(p,0), ⟨support_partial _ _ hm, by norm_num⟩, ?_⟩
    simp

variable (h : ℝ)

theorem y_ae (a : ℝ) :
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      rotate L h a (g.elem (sectionMeasure L h)) p = g.val (side L a p) := by
  filter_upwards [rotate_ae L h a (g.elem (sectionMeasure L h)),
    ((lateral L h).mp a).quasiMeasurePreserving.ae (g.elem_ae _)] with p hp hq
  exact hp.trans hq

theorem ymove_jet (a : ℝ) :
    (g.ymove a).jet (sectionMeasure L h) =
      (rotate L h a (g.elem (sectionMeasure L h)),
        fun i => rotate L h a ((g.diff i).elem (sectionMeasure L h))) := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(g.ymove a).elem_ae _, g.y_ae h a] with p hp hq
    exact hp.trans ((g.ymove_val a p).trans hq.symm)
  · funext i
    apply Lp.ext
    filter_upwards [((g.ymove a).diff i).elem_ae _, (g.diff i).y_ae h a] with p hp hq
    exact hp.trans ((g.ymove_diff a i p).trans hq.symm)

theorem y_derivative (a : ℝ) :
    HasDerivAt (fun s => rotate L h (-s) (g.elem (sectionMeasure L h)))
      (-rotate L h (-a) ((g.diff 1).elem (sectionMeasure L h))) a := by
  apply g.derivative 1 _ (fun t => -rotate L h (-t) ((g.diff 1).elem (sectionMeasure L h)))
  · intro t
    filter_upwards [g.y_ae h (-t)] with p hp
    rw [path, chart_y, hp]
  · intro t
    filter_upwards [Lp.coeFn_neg (rotate L h (-t) ((g.diff 1).elem (sectionMeasure L h))),
      (g.diff 1).y_ae h (-t)] with p hp hq
    rw [hp, Pi.neg_apply, hq, path, chart_y]
  · have hc : Continuous (fun t => rotate L h t ((g.diff 1).elem (sectionMeasure L h))) :=
      continuous_pull L h (by simp) _
    exact (hc.comp continuous_neg).neg

/-- Saturate the support by the compact circle. This gives one compact
set valid for every lateral shift of the function and its derivatives. -/
def saturation : Set (Point L) :=
  (fun z : Point L × AddCircle L => (z.1.1, z.2, z.1.2.2)) ''
    (tsupport g.val ×ˢ univ)

theorem saturation_compact : IsCompact g.saturation := by
  apply IsCompact.image (IsCompact.prod g.compact isCompact_univ)
  fun_prop

omit [Fact (0 < L)] in
theorem outside {p : Point L} (hp : p ∉ g.saturation) (a : ℝ) :
    side L a p ∉ tsupport g.val := by
  intro h
  exact hp ⟨(side L a p,p.2.1), ⟨h, mem_univ _⟩, rfl⟩

end Test

end MicromagneticDynamicsLaw.Noether.TestFamily
