-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriJointDensity
public import MicromagneticDynamicsLaw.FerriBridgeRotation

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriJoint

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace

open Ferri.Bridge Asymptotics

namespace Density

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}
    (F : Density S) (U : Tails R)

include U in
/-- Chain rule for arbitrary differentiable L² paths on the two spheres. -/
theorem deriv {u w : ℝ → Space ν} {v z : Space ν} {t : ℝ}
    (hu : HasDerivAt u v t) (hw : HasDerivAt w z t)
    (hs : ∀ᶠ s in 𝓝 t, OnSphere R (u s)) (hr : ∀ᶠ s in 𝓝 t, OnSphere R (w s)) :
    HasDerivAt (fun s => F.energy R (u s) (w s))
      (F.variation R (u t) (w t) v z) t := by
  let g := F.gradient U hs.self_of_nhds hr.self_of_nhds
  have ho₁ : (fun s => ‖u s - u t‖ ^ 2) =o[𝓝 t] (fun s => s - t) := by
    simpa using (hu.sub_const (u t)).norm_sq.isLittleO
  have ho₂ : (fun s => ‖w s - w t‖ ^ 2) =o[𝓝 t] (fun s => s - t) := by
    simpa using (hw.sub_const (w t)).norm_sq.isLittleO
  let f := fun s => F.energy R (u s) (w s)
  let l := fun s => ⟪g.1, u s⟫ + ⟪g.2, -w s⟫
  have hb : (fun s => f s - f t - (l s - l t)) =O[𝓝 t]
      (fun s => ‖u s-u t‖^2 + ‖w s-w t‖^2) := by
    apply IsBigO.of_bound F.C
    filter_upwards [hs, hr] with s ha hb
    have h := F.remainder U hs.self_of_nhds hr.self_of_nhds ha hb
    change |f s - f t - (⟪g.1,u s-u t⟫ + ⟪g.2,-(w s-w t)⟫)| ≤ _ at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖u s-u t‖^2 + ‖w s-w t‖^2 by positivity)]
    have e : l s - l t = ⟪g.1,u s-u t⟫ + ⟪g.2,-(w s-w t)⟫ := by
      simp only [l, inner_sub_right, inner_neg_right]
      ring
    rw [e]
    exact h
  have hl : HasDerivAt l (⟪g.1,v⟫ + ⟪g.2,-z⟫) t :=
    ((hasDerivAt_const t g.1).inner ℝ hu).add
      ((hasDerivAt_const t g.2).inner ℝ hw.neg) |>.congr_deriv (by simp)
  rw [F.pairing U hs.self_of_nhds hr.self_of_nhds]
  apply HasDerivAt.of_isLittleO
  have ho : (fun s => ‖u s-u t‖^2 + ‖w s-w t‖^2) =o[𝓝 t] (fun s => s-t) :=
    ho₁.add ho₂
  simpa only [sub_add_sub_cancel] using (hb.trans_isLittleO ho).add hl.isLittleO

/-- On bounded subsets of the affine constraint the energy is Lipschitz
in the product L² norm. -/
theorem lipschitz (B : ℝ) :
    LipschitzOnWith (F.C * (4*‖U.core‖ + 8*|B|)).toNNReal
      (fun x : Space ν × Space ν => F.energy R x.1 x.2)
      {x | OnSphere R x.1 ∧ OnSphere R x.2 ∧ ‖x‖ ≤ B} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hC := F.nonneg
  let g := F.gradient U hy.1 hy.2.1
  have hB : ‖y‖ ≤ |B| := hy.2.2.trans (le_abs_self _)
  have hG : ‖g‖ ≤ F.C * (2*‖U.core‖ + 2*|B|) := by
    apply (F.gradient_bound U hy.1 hy.2.1).trans
    apply mul_le_mul_of_nonneg_left _ hC
    linarith [norm_add_le U.core y.1, norm_add_le U.core y.2, norm_fst_le y, norm_snd_le y]
  let d := x - y
  have hd : ‖d‖ ≤ 2*|B| := (norm_sub_le x y).trans (by linarith [hx.2.2, le_abs_self B])
  have sq (r : ℝ) (hr : r ≤ ‖d‖) (h : 0 ≤ r) : r^2 ≤ 2*|B| * ‖d‖ := by
    rw [sq]
    exact mul_le_mul (hr.trans hd) hr h (by positivity)
  have hq : ‖d.1‖^2 + ‖d.2‖^2 ≤ 4*|B| * ‖d‖ := by
    linarith only [sq _ (norm_fst_le d) (norm_nonneg _), sq _ (norm_snd_le d) (norm_nonneg _)]
  let l := ⟪g.1,d.1⟫ + ⟪g.2,-d.2⟫
  have hl : |l| ≤ 2 * (F.C * (2*‖U.core‖ + 2*|B|)) * ‖d‖ := by
    rw [mul_assoc (2 : ℝ) (F.C * _) _, two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_fst_le g).trans hG)
        (norm_fst_le d) (norm_nonneg _) (by positivity))
    · rw [inner_neg_right, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_snd_le g).trans hG)
        (norm_snd_le d) (norm_nonneg _) (by positivity))
  let a := F.energy R x.1 x.2 - F.energy R y.1 y.2
  have hr : |a - l| ≤ F.C * (‖d.1‖^2 + ‖d.2‖^2) :=
    F.remainder U hy.1 hy.2.1 hx.1 hx.2.1
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc
    |a| ≤ |a - l| + |l| := by simpa using abs_add_le (a-l) l
    _ ≤ F.C * (4*|B| * ‖d‖) + 2 * (F.C * (2*‖U.core‖ + 2*|B|)) * ‖d‖ :=
      add_le_add (hr.trans (mul_le_mul_of_nonneg_left hq hC)) hl
    _ = F.C * (4*‖U.core‖ + 8*|B|) * ‖d‖ := by ring

theorem ac_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    {u w : ℝ → E} (hu : AbsolutelyContinuousOnInterval u a b)
    (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t => (u t,w t)) a b := by
  have h₁ := (ContinuousLinearMap.inl ℝ E E).lipschitzWith.comp_absolutelyContinuousOnInterval hu
  have h₂ := (ContinuousLinearMap.inr ℝ E E).lipschitzWith.comp_absolutelyContinuousOnInterval hw
  apply (h₁.add h₂).congr
  intro t _
  change (u t, (0 : E)) + ((0 : E), w t) = (u t, w t)
  exact Prod.ext (add_zero (u t)) (zero_add (w t))

theorem ac_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {u w : ℝ → E} (A : E → Prop) (f : E → E → ℝ)
    (hl : ∀ B : ℝ, ∃ K, LipschitzOnWith K (fun x : E × E => f x.1 x.2)
      {x | A x.1 ∧ A x.2 ∧ ‖x‖ ≤ B})
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b)
    (hs : ∀ t ∈ Set.uIcc a b, A (u t)) (hr : ∀ t ∈ Set.uIcc a b, A (w t)) :
    AbsolutelyContinuousOnInterval (fun t => f (u t) (w t)) a b := by
  have h := ac_prod hu hw
  obtain ⟨B,hB⟩ := h.exists_bound
  obtain ⟨K,hK⟩ := hl B
  have hm : Set.MapsTo (fun t => (u t,w t)) (Set.uIcc a b)
      {x | A x.1 ∧ A x.2 ∧ ‖x‖ ≤ B} :=
    fun t ht => ⟨hs t ht,hr t ht,hB t ht⟩
  exact hK.comp_absolutelyContinuousOnInterval hm h

include U in
theorem ac {a b : ℝ} {u w : ℝ → Space ν}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b)
    (hs : ∀ t ∈ Set.uIcc a b, OnSphere R (u t))
    (hr : ∀ t ∈ Set.uIcc a b, OnSphere R (w t)) :
    AbsolutelyContinuousOnInterval (fun t => F.energy R (u t) (w t)) a b := by
  exact ac_of_lipschitz (OnSphere R) (F.energy R) (fun B => ⟨_, F.lipschitz U B⟩) hu hw hs hr

include U in
/-- The joint term contributes no net work under simultaneous translations. -/
theorem translation [SigmaFinite ν] (J : TestSpace ν)
    (hc : ∀ v : Space ν, Continuous (fun a => Noether.translate ν a v))
    {u w : Space ν} {g h k l : Gradient ν} (hu : OnSphere R u) (hw : OnSphere R w)
    (hg : J.WeakGradient (R.wall u) g) (hh : J.WeakGradient (R.wall w) h)
    (hk : H1 J.jets (g 0) k) (hl : H1 J.jets (h 0) l) :
    F.variation R u w (g 0) (h 0) = 0 := by
  have hd := F.deriv U (J.strong_wall U hc hu hg hk).value (J.strong_wall U hc hw hh hl).value
    (.of_forall fun a => hu.move a) (.of_forall fun a => hw.move a)
  have hz := hd.unique ((hasDerivAt_const (0:ℝ) (F.energy R u w)).congr_of_eventuallyEq
    (.of_forall fun a => F.invariant a u w))
  simpa using hz

/-- The azimuthal derivative rotates the two spins simultaneously. -/
theorem rotation {u w : Space ν} (hu : OnSphere R u) (hw : OnSphere R w) :
    HasDerivAt (fun θ => F.energy R (rotated U u θ) (rotated U w θ))
      (F.variation R u w (az U u) (az U w)) 0 := by
  simpa only [rotated_zero] using F.deriv U (rotated_deriv U u 0).value
    (rotated_deriv U w 0).value (.of_forall (rotated_sphere U hu))
    (.of_forall (rotated_sphere U hw))

end Density

end MicromagneticDynamicsLaw.FerriJoint
