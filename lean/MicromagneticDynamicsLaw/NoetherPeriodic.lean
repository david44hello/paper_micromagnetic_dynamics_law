-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.NoetherTransfer

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Derive the planar product hypothesis on the periodic cylinder from
translation properties of scalar smooth tests and integrability of the
wall tails and its first weak derivatives. -/

open Set
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

theorem Profile.transverse_int [IsFiniteMeasure ν] (P : Profile ν) {u : Field ν}
    (hu : Integrable u (cyl ν)) (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    Integrable (fun p => P.reference.wall u p j) (cyl ν) := by
  have hi : Integrable (fun p : ℝ × S => P.r p.1 - pole p.1) (cyl ν) := by
    apply memLp_one_iff_integrable.mp
    apply strip_mem P.core_mem.aestronglyMeasurable P.L _ _ 1
    · intro p
      exact (norm_sub_le _ _).trans (by rw [P.unit, pole_norm]; norm_num)
    · intro p hp
      unfold pole
      rcases lt_abs.mp hp with h | h
      · rw [ite_eq_right (show ¬p.1 ≤ 0 by linarith [P.positive]), P.right _ h.le, sub_self]
      · rw [ite_eq_left (show p.1 ≤ 0 by linarith [P.positive]), P.left _ (by linarith), sub_self]
  apply ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hi.fun_add hu)).congr
  filter_upwards with p
  change (P.r p.1 - pole p.1 + u p) j = (P.r p.1 + u p) j
  rcases hj with rfl | rfl <;> simp

namespace Cylinder

open TestSpace

variable (L : ℝ) [Fact (0 < L)] (h : ℝ)

omit [Fact (0 < L)] in
theorem side_add (a b : ℝ) (p : ℝ × AddCircle L × ℝ) :
    side L (a+b) p = side L b (side L a p) := by
  change (p.1, p.2.1 + ((a+b : ℝ) : AddCircle L), p.2.2) =
    (p.1, p.2.1 + (a : AddCircle L) + (b : AddCircle L), p.2.2)
  simp [add_assoc]

omit [Fact (0 < L)] in
@[simp] theorem side_zero (p : ℝ × AddCircle L × ℝ) : side L 0 p = p := by
  change (p.1, p.2.1 + ((0 : ℝ) : AddCircle L), p.2.2) = p
  simp

theorem continuous_pull {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (w : Lp E q (cyl (sectionMeasure L h))) :
    Continuous (fun a => Lp.compMeasurePreserving _ ((lateral L h).mp a) w) := by
  let f (a : ℝ) : C(ℝ × AddCircle L × ℝ, ℝ × AddCircle L × ℝ) :=
    ⟨fun p => (p.1, p.2.1 + (a : AddCircle L), p.2.2), by fun_prop⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ × AddCircle L × ℝ =>
      (p.2.1, p.2.2.1 + (p.1 : AddCircle L), p.2.2.2))
    fun_prop
  have hm (a : ℝ) : MeasurePreserving (f a) (cyl (sectionMeasure L h))
      (cyl (sectionMeasure L h)) := (lateral L h).mp a
  exact (continuous_const (y := w)).compMeasurePreservingLp hf hm hq

theorem lateral_flow : (lateral L h).Flow where
  add := side_add L
  cont := fun w => continuous_pull L h (by simp) w

theorem line_flow : (longitudinal (sectionMeasure L h)).Flow where
  add := by
    intro a b p
    change shift (a+b) p = shift b (shift a p)
    simp [add_assoc]
  cont := by
    intro w
    let f (a : ℝ) : C(ℝ × AddCircle L × ℝ, ℝ × AddCircle L × ℝ) :=
      ⟨fun p => (p.1 + a, p.2), by fun_prop⟩
    have hf : Continuous f := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : ℝ × ℝ × AddCircle L × ℝ => (p.2.1 + p.1, p.2.2))
      fun_prop
    have hm (a : ℝ) : MeasurePreserving (f a) (cyl (sectionMeasure L h))
        (cyl (sectionMeasure L h)) := shift_mp _ a
    exact (continuous_const (y := w)).compMeasurePreservingLp hf hm (by simp)

def rotate (a : ℝ) (φ : Scalar (sectionMeasure L h)) : Scalar (sectionMeasure L h) :=
  Lp.compMeasurePreserving _ ((lateral L h).mp a) φ

theorem rotate_ae (a : ℝ) (φ : Scalar (sectionMeasure L h)) :
    ∀ᵐ p ∂cyl (sectionMeasure L h), rotate L h a φ p = φ (side L a p) :=
  Lp.coeFn_compMeasurePreserving φ ((lateral L h).mp a)

theorem rotate_test (j : Fin 3) (φ : Scalar (sectionMeasure L h))
    (v : Field (sectionMeasure L h)) (a : ℝ) :
    test j φ ((lateral L h).act a v) = ⟪component j v, rotate L h (-a) φ⟫ := by
  rw [test_eq, L2.inner_def, L2.inner_def,
    ← ((lateral L h).mp a).integral_comp' (fun p => ⟪component j v p, rotate L h (-a) φ p⟫)]
  apply integral_congr_ae
  filter_upwards [component_ae j ((lateral L h).act a v), (lateral L h).act_ae a v,
    ((lateral L h).mp a).quasiMeasurePreserving.ae (component_ae j v),
    ((lateral L h).mp a).quasiMeasurePreserving.ae (rotate_ae L h (-a) φ)] with p hp hq hr hs
  rw [hp, hq, hr, hs]
  change ⟪_, φ p⟫ = ⟪_, φ (side L (-a) (side L a p))⟫
  rw [← side_add, add_neg_cancel, side_zero]

variable {L h}

/-- For smooth periodic tests, y-shifts are differentiable in L² with
the ordinary y derivative. Their supports stay in a common bounded
strip, as does the support of each translated derivative. -/
def PeriodicTests (J : TestSpace (sectionMeasure L h)) : Prop :=
  ∀ φ ∈ J.jets, ∃ B, MeasurableSet B ∧ cyl (sectionMeasure L h) B ≠ ∞ ∧
    (∀ a, ∀ᵐ p ∂cyl (sectionMeasure L h), p ∉ B → rotate L h (-a) φ.1 p = 0) ∧
    ∀ a, ∃ ψ ∈ J.jets, ψ.1 = rotate L h (-a) φ.1 ∧
      HasDerivAt (fun s => rotate L h (-s) φ.1) (-(ψ.2 1)) a ∧
      (∀ᵐ p ∂cyl (sectionMeasure L h), p ∉ B → ψ.2 1 p = 0)


variable (P : Profile (sectionMeasure L h)) (J : TestSpace (sectionMeasure L h))
    {u : Field (sectionMeasure L h)} {G : Gradient (sectionMeasure L h)}

theorem lateral_weak (hp : PeriodicTests J) (hs : OnSphere P.reference u)
    (hw : J.WeakGradient (P.reference.wall u) G) (φ) (hφ : φ ∈ J.jets) (j : Fin 3) (a : ℝ) :
    HasDerivAt (fun s => test j φ.1 ((lateral L h).act s u))
      (test j φ.1 ((lateral L h).act a (G 1))) a := by
  obtain ⟨B, hB, hb, hf, hd⟩ := hp φ hφ
  obtain ⟨ψ, hψ, he, hder, hcut⟩ := hd a
  obtain ⟨w, hmw⟩ := cut_field (f := P.reference.wall u)
    (P.tails.meas.add (Lp.aestronglyMeasurable u)) hs hB hb j
  obtain ⟨r, hr⟩ := cut_field P.tails.meas P.tails.unit hB hb j
  let c := ∫ p, P.reference.r p j * φ.1 p ∂cyl (sectionMeasure L h)
  have e (s : ℝ) : (∫ p, P.reference.r p j * rotate L h (-s) φ.1 p
      ∂cyl (sectionMeasure L h)) = c := by
    rw [← ((lateral L h).mp s).integral_comp'
      (fun p => P.reference.r p j * rotate L h (-s) φ.1 p)]
    apply integral_congr_ae
    filter_upwards [((lateral L h).mp s).quasiMeasurePreserving.ae (rotate_ae L h (-s) φ.1)]
      with p h₁
    rw [h₁]
    change P.r p.1 j * φ.1 (side L (-s) (side L s p)) = _
    rw [← side_add, add_neg_cancel, side_zero]
    rfl
  have htest := ((hasDerivAt_const a w).inner ℝ hder).sub_const c
  refine (htest.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [inner_neg_right, inner_zero_left, add_zero, ← (hmw _ hcut).2, (hw ψ hψ 1 j).2,
      neg_neg, he, rotate_test]
  filter_upwards with s
  rw [rotate_test, L2.inner_def, ← (hmw _ (hf s)).2, ← e s,
    ← integral_sub (hmw _ (hf s)).1 (hr _ (hf s)).1]
  apply integral_congr_ae
  filter_upwards [component_ae j u] with p h₁
  rw [h₁, Real.inner_apply, Reference.wall, PiLp.add_apply]
  ring

theorem lateral_difference (hp : PeriodicTests J) (hs : OnSphere P.reference u)
    (hw : J.WeakGradient (P.reference.wall u) G) :
    (lateral L h).Difference (P.reference.wall u) (G 1) := by
  have hz (v : Field (sectionMeasure L h)) : (lateral L h).act 0 v = v := by
    apply Lp.ext
    filter_upwards [(lateral L h).act_ae 0 v] with p he
    exact he.trans (congrArg v (side_zero L p))
  have hc : Continuous (fun a => (lateral L h).act a (G 1)) :=
    continuous_pull L h (by simp) (G 1)
  have hd : HasDerivAt (fun a => (lateral L h).act a u)
      ((lateral L h).act 0 (G 1)) 0 :=
    J.strong_of_test hc (lateral_weak P J hp hs hw)
  rw [hz (G 1)] at hd
  refine ⟨fun a => (lateral L h).act a u - u, by simp only [hz, sub_self], hd.sub_const u, ?_⟩
  intro a
  filter_upwards [Lp.coeFn_sub ((lateral L h).act a u) u, (lateral L h).act_ae a u]
    with p h₁ h₂
  rw [h₁, Pi.sub_apply, h₂]
  unfold Reference.wall
  rw [show P.reference.r ((lateral L h).map a p) = P.reference.r p from rfl,
    add_sub_add_left_eq_sub]

/-- No flux-specific analytic premise remains. Periodicity enters
through the circle action and smooth scalar tests. -/
theorem planar_products (hp : PeriodicTests J)
    (hu : Integrable u (cyl (sectionMeasure L h))) (hs : OnSphere P.reference u)
    (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
    (hw : J.WeakGradient (P.reference.wall u) G) :
    PlanarProducts (lateral L h) P.reference u G := by
  have hx : (longitudinal (sectionMeasure L h)).Difference (P.reference.wall u) (G 0) := by
    have hd : HasDerivAt (fun a => P.reference.move a u) (G 0) 0 := by
      apply J.strong (shift_continuous L h _) _ (J.weak_wall P.tails hs hw)
      intro a b
      rw [← P.reference.move_add, P.reference.move_zero]
      unfold Reference.move
      abel
    refine ⟨fun a => P.reference.move a u - u, by simp, hd.sub_const u, ?_⟩
    intro a
    filter_upwards [P.reference.move_ae a u, Lp.coeFn_sub (P.reference.move a u) u]
      with p hp hq
    change _ = P.reference.wall u (shift a p) - P.reference.wall u p
    rw [← hp, hq, Pi.sub_apply]
    simp [Reference.wall]
  have hy := lateral_difference P J hp hs hw
  apply planar_of_differences P.tails hs hx hy
  intro i j hi hj
  have ht := P.tails.transverse_ae j hj u
  have hm := P.transverse_int hu j hj
  rcases hi with rfl | rfl
  · exact hx.component_L1 (line_flow L h) j _ ht hm (hg 0)
  · exact hy.component_L1 (lateral_flow L h) j _ ht hm (hg 1)

end Cylinder

end MicromagneticDynamicsLaw.Noether
