-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.NoetherTime
public import MicromagneticDynamicsLaw.NoetherSobolev

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Noether

open Set
open scoped NNReal
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]

lemma orbit_deriv {R : Reference ν} {v x : Field ν}
    (h : HasDerivAt (fun a => R.move a v) x 0) (a : ℝ) :
    HasDerivAt (fun z => R.move z v) (translate ν a x) a := by
  have hd := ((translate ν a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (R.step a)
  have hh := HasDerivAt.comp_sub_const a a
    (by simpa only [sub_self] using! hd :
     HasDerivAt (fun b => translate ν a (R.move b v) + R.step a) (translate ν a x) (a-a))
  apply hh.congr_of_eventuallyEq
  filter_upwards with y
  change R.move y v = R.move a (R.move (y-a) v)
  rw [R.move_add, add_sub_cancel]

lemma orbit_scaled {R : Reference ν} {v x : Field ν}
    (h : HasDerivAt (fun a => R.move a v) x 0) (c t : ℝ) :
    HasDerivAt (fun z => R.move (c*z) v) (c • translate ν (c*t) x) t := by
  simpa only [mul_one, Function.comp_def] using!
    (orbit_deriv h (c*t)).scomp t ((hasDerivAt_id' t).const_mul c)

lemma test_deriv {J : TestSpace ν} {φ : Scalar ν × (Fin 3 → Scalar ν)}
    (h : φ ∈ J.jets) (a : ℝ) :
    HasDerivAt (fun x => translate ν (-x) φ.1)
      (translate ν (-a) (-φ.2 0)) a := by
  have hd := (translate ν (-a)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (J.smooth φ h)
  have hh := HasDerivAt.comp_sub_const a a
    (by simpa only [sub_self] using! hd :
      HasDerivAt (fun b => translate ν (-a) (translate ν (-b) φ.1)) _ (a-a))
  apply hh.congr_of_eventuallyEq
  filter_upwards with y
  rw [translate_add, show -a + -(y-a) = -y by ring]

lemma test_scaled {J : TestSpace ν} {φ : Scalar ν × (Fin 3 → Scalar ν)}
    (h : φ ∈ J.jets) (c t : ℝ) :
    HasDerivAt (fun r => translate ν (-(c*r)) φ.1)
      (c • translate ν (-(c*t)) (-φ.2 0)) t := by
  simpa only [mul_one, Function.comp_def] using!
    (test_deriv h (c*t)).scomp t ((hasDerivAt_id' t).const_mul c)

lemma orbit_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (hd : ∀ x, HasDerivAt f (g x) x) (he : ∀ x, ‖g x‖ = ‖g 0‖) (T : ℝ) :
    AbsolutelyContinuousOnInterval f 0 T := by
  have hl : LipschitzWith ‖g 0‖₊ f := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    exact_mod_cast (he x).le
  exact hl.lipschitzOnWith.absolutelyContinuousOnInterval

open TestSpace

def observable (R : Reference ν) (v : ℝ → Field ν) (c : ℝ) (j : Fin 3) (φ : Scalar ν)
    (t : ℝ) := test j φ (R.move (c*t) (v t))

theorem split_observable (R : Reference ν) (v : ℝ → Field ν) (w : Field ν)
    (c : ℝ) (j : Fin 3) (φ : Scalar ν) (t : ℝ) :
    observable R v c j φ t =
      ⟪component j (v t - w), translate ν (-(c*t)) φ⟫ +
        test j φ (R.move (c*t) w) := by
  rw [observable, ← test_eq, ← test_translate, ← map_add]
  congr 1
  unfold Reference.move
  rw [map_sub]
  abel

theorem observable_ac {J : TestSpace ν} {φ : Scalar ν × (Fin 3 → Scalar ν)}
    {R : Reference ν} {v : ℝ → Field ν} {w x : Field ν} {T : ℝ}
    (h : φ ∈ J.jets) (hd : HasDerivAt (fun a => R.move a w) x 0)
    (hv : AbsolutelyContinuousOnInterval v 0 T) (c : ℝ) (j : Fin 3) :
    AbsolutelyContinuousOnInterval (observable R v c j φ.1) 0 T := by
  have hu := (((component j).lipschitzWith).comp_absolutelyContinuousOnInterval
    (hv.sub (show AbsolutelyContinuousOnInterval (fun _ => w) 0 T from
      orbit_ac (fun t => hasDerivAt_const t w) (fun _ => rfl) T)))
  have ht := orbit_ac (test_scaled h c) (by intro a; simp [norm_smul]) T
  have hm := orbit_ac (orbit_scaled hd c) (by intro a; simp [norm_smul]) T
  apply ((ac_pair hu ht).add ((test j φ.1).lipschitzWith.comp_absolutelyContinuousOnInterval hm)).congr
  intro t _
  exact (split_observable R v w c j φ.1 t).symm

theorem observable_deriv {J : TestSpace ν} {φ : Scalar ν × (Fin 3 → Scalar ν)}
    {R : Reference ν} {v : ℝ → Field ν} {x : Field ν} {c t : ℝ}
    (h : φ ∈ J.jets) (hd : HasDerivAt (fun a => R.move a (v t)) x 0)
    (hv : HasDerivAt v ((-c) • x) t) (j : Fin 3) :
    HasDerivAt (observable R v c j φ.1) 0 t := by
  have hu := (component j).hasFDerivAt.comp_hasDerivAt t (hv.sub_const (v t))
  have ht := hu.inner ℝ (test_scaled h c t)
  have hm := (test j φ.1).hasFDerivAt.comp_hasDerivAt t (orbit_scaled hd c t)
  refine ((ht.add hm).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall (split_observable R v (v t) c j φ.1))
  simp only [Function.comp_apply, sub_self, map_zero, inner_zero_left, zero_add, map_smul,
    real_inner_smul_left, test_eq, component_shift, translate_inner]
  ring

/-- A weak path satisfying the rigid residual transports the same wall
on every time slice of its continuous representative. -/
theorem frozen (J : TestSpace ν) (R : Reference ν) (v x : ℝ → Field ν) (c T : ℝ)
    (hT : 0 < T) (hv : AbsolutelyContinuousOnInterval v 0 T)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt (fun a => R.move a (v t)) (x t) 0 ∧ HasDerivAt v ((-c) • x t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : v t = R.move (-c*t) (v 0) := by
  have he : R.move (c*t) (v t) = v 0 := by
    rcases ht.1.eq_or_lt with he | hl
    · subst t
      simp
    let _ : NeZero ((volume : Measure ℝ).restrict (Ioc 0 T)) :=
      ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ioc, hT]⟩
    obtain ⟨s, hs, _⟩ := h.exists
    apply J.separates
    intro φ hφ j
    have ha := observable_ac (J := J) hφ hs hv c j
    have ha' : AbsolutelyContinuousOnInterval (observable R v c j φ.1) 0 t :=
      ha.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
    have hi : ∀ᵐ a ∂volume.restrict (Ioc 0 t), deriv (observable R v c j φ.1) a = 0 := by
      have hh := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) h
      filter_upwards [hh] with a hd
      exact (observable_deriv hφ hd.1 hd.2 j).deriv
    have hh := ha'.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hl.le, integral_eq_zero_of_ae hi] at hh
    simpa only [observable, mul_zero, R.move_zero] using (sub_eq_zero.mp hh.symm)
  rw [← he, R.move_add, neg_mul, neg_add_cancel, R.move_zero]

theorem frozen_ae (J : TestSpace ν) (R : Reference ν) (v x : ℝ → Field ν) (c T : ℝ)
    (hT : 0 < T) (hv : AbsolutelyContinuousOnInterval v 0 T)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt (fun a => R.move a (v t)) (x t) 0 ∧ HasDerivAt v ((-c) • x t) t)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂cyl ν, R.wall (v t) z = R.wall (v s) (shift (-c*(t-s)) z) := by
  have he : v t = R.move (-c*(t-s)) (v s) := by
    rw [frozen J R v x c T hT hv h ht, frozen J R v x c T hT hv h hs, R.move_add,
      show -c * (t-s) + -c*s = -c*t by ring]
  rw [he]
  exact R.move_ae _ _

end MicromagneticDynamicsLaw.Noether
