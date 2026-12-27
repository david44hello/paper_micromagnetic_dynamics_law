-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierUniqueness

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

open Smooth Metric

/-- The second derivative at a local maximum is nonpositive. -/
private theorem max_second {F G : ℝ → ℝ} {r : ℝ}
    (hF : ∀ t, HasDerivAt F (G t) t) (hG : HasDerivAt G r 0)
    (hm : ∀ t, F t ≤ F 0) : r ≤ 0 := by
  have hmax : IsLocalMax F 0 := Eventually.of_forall hm
  have h₀ : G 0 = 0 := (hF 0).deriv.symm.trans hmax.deriv_eq_zero
  by_contra! hr
  have ht := hG.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have hp : ∀ᶠ t in 𝓝[>] 0, 0 < G t := by
    filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hr)] with t ht' he
    have hpos : 0 < t := ht'
    simp only [zero_add, h₀, sub_zero, smul_eq_mul] at he
    exact pos_of_mul_pos_right he (inv_pos.mpr hpos).le
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope F (mem_Ioi.mp hb)
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
  rw [(hF c).deriv, sub_zero] at hc'
  exact (he hc).not_ge (hc' ▸ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm b))
    (mem_Ioi.mp hb).le)

private theorem parabola_max {F : ℂ → ℝ} (hc : Continuous F)
    (hb : Bornology.IsBounded (range F)) {p : ℂ} (hp : 0 < F p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w, F p ≤ F w ∧ ∀ z, F z - ε * ‖z-p‖ ^ 2 ≤ F w - ε * ‖w-p‖ ^ 2 := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hb
  let R := √(|B| / ε)
  have hr : 0 ≤ R := by positivity
  let G (z : ℂ) := F z - ε * ‖z-p‖ ^ 2
  have hG : Continuous G := by unfold G; fun_prop
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall p R).exists_isMaxOn
    ⟨p, mem_closedBall_self hr⟩ hG.continuousOn
  have hv : F p ≤ F w - ε * ‖w-p‖ ^ 2 := by
    simpa [G] using hm (mem_closedBall_self hr)
  refine ⟨w, hv.trans (sub_le_self _ (by positivity)), fun z => ?_⟩
  by_cases hz : z ∈ closedBall p R
  · exact hm hz
  rw [mem_closedBall, dist_eq_norm_sub, not_le] at hz
  have h := pow_le_pow_left₀ hr hz.le 2
  rw [show R ^ 2 = |B| / ε from Real.sq_sqrt (by positivity), div_le_iff₀ hε] at h
  have hz' : F z ≤ B := (le_abs_self _).trans (hB _ (mem_range_self _))
  linarith [le_abs_self B]

/-- A bounded classical solution of ΔF = λF, λ > 0, vanishes.
The parabola argument uses a different center for each positive value. -/
theorem screened_nonpos {F X Z XX ZZ : ℂ → ℝ} {rate : ℝ} (hl : 0 < rate)
    (hc : Continuous F) (hb : Bornology.IsBounded (range F))
    (hx : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => F (w + s)) (X (w + t)) t)
    (hz : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => F (w + s * Complex.I)) (Z (w + t * Complex.I)) t)
    (hxx : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => X (w + s)) (XX (w + t)) t)
    (hzz : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => Z (w + s * Complex.I)) (ZZ (w + t * Complex.I)) t)
    (he : ∀ w, XX w + ZZ w = rate * F w) (p : ℂ) : F p ≤ 0 := by
  by_contra! hp
  let ε := rate * F p / 8
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨w,hw,hm⟩ := parabola_max hc hb hp hε
  have aux {f g : ℝ → ℝ} {a b D : ℝ}
      (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g D 0)
      (hmax : ∀ t, f t - ε * ((a+t)^2 + b^2) ≤ f 0 - ε * ((a+0)^2 + b^2)) :
      D - ε * 2 ≤ 0 := by
    refine max_second (G := fun t => g t - ε * (2 * (a+t))) ?_ ?_ hmax
    · intro t
      convert (hf t).sub (((((hasDerivAt_id' t).const_add a).pow 2).add_const
        (b^2)).const_mul ε) using 1
      simp
    · simpa using! hg.sub ((((hasDerivAt_id' (0 : ℝ)).const_add a).const_mul 2).const_mul ε)
  have h₁ : XX w - ε * 2 ≤ 0 := by
    refine aux (hx w) (by simpa using hxx w 0) (a := w.re - p.re) (b := w.im - p.im) ?_
    intro t
    have h := hm (w + t)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] at h
    simp only [Complex.ofReal_zero, add_zero]
    convert h using 1 <;> ring
  have h₂ : ZZ w - ε * 2 ≤ 0 := by
    refine aux (hz w) (by simpa using hzz w 0) (a := w.im - p.im) (b := w.re - p.re) ?_
    intro t
    have h := hm (w + t * Complex.I)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, add_zero] at h
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    convert h using 1 <;> ring
  unfold ε at h₁ h₂
  linarith [he w, mul_le_mul_of_nonneg_left hw hl.le, mul_pos hl hp]

def Screened (rate : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ φ ψ : Probe, (∫ p : Plane,
    (deriv (deriv φ.val) p.1 * ψ.val p.2 + φ.val p.1 * deriv (deriv ψ.val) p.2) * f p) =
    rate * ∫ p : Plane, φ.val p.1 * ψ.val p.2 * f p

theorem smooth_nonpos {rate C : ℝ} (hl : 0 < rate) {f : Plane → ℝ}
    (hf : LocallyIntegrable f) (hb : ∀ᵐ p, |f p| ≤ C) (he : Screened rate f)
    (u v : Smooth) (p : ℂ) : smooth f u v p ≤ 0 := by
  have hx (a b : Smooth) (w : ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => smooth f a b (w+s)) (smooth f a.d b (w+t)) t := by
    have h := (deriv_smooth hf a b (w+t)).comp_hasDerivAt t
      ((hasDerivAt_id' t).ofReal_comp.const_add w)
    simpa [Function.comp_def] using! h
  have hz (a b : Smooth) (w : ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => smooth f a b (w+s*Complex.I))
        (smooth f a b.d (w+t*Complex.I)) t := by
    have h := (deriv_smooth hf a b (w+t*Complex.I)).comp_hasDerivAt t
      (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_add w)
    simpa [Function.comp_def] using! h
  have hB : Bornology.IsBounded (range (smooth f u v)) :=
    smooth_bounded (g := 0) (C := C) MemLp.zero (by simpa using hb) u v
  refine screened_nonpos hl (smooth_contDiff hf u v).continuous hB
    (hx _ _) (hz _ _) (hx _ _) (hz _ _) ?_ p
  intro w
  unfold smooth
  rw [← integral_add (int hf u.d.d v w) (int hf u v.d.d w)]
  have ht := he (u.moved w.re) (v.moved w.im)
  simp only [second] at ht
  simp only [← add_mul]
  exact ht

theorem screened_zero {rate C : ℝ} (hl : 0 < rate) {f : Plane → ℝ}
    (hf : LocallyIntegrable f) (hb : ∀ᵐ p, |f p| ≤ C) (he : Screened rate f) :
    ∀ᵐ p, f p = 0 := by
  have he' : Screened rate (-f) := by
    intro φ ψ
    simp only [Pi.neg_apply, mul_neg, integral_neg, he φ ψ]
  have hs (u v : Smooth) (w : ℂ) : smooth f u v w = 0 := by
    have h := smooth_nonpos hl hf.neg (C := C) (by simpa using hb) he' u v w
    simp only [smooth, Pi.neg_apply, mul_neg, integral_neg, neg_nonpos] at h
    exact le_antisymm (smooth_nonpos hl hf hb he u v w) h
  filter_upwards [approximation_ae hf] with p hp
  apply tendsto_nhds_unique hp
  apply tendsto_const_nhds.congr
  intro n
  simpa only [smooth, kern, bumpTest, approximate, sub_eq_add_neg] using
    (hs (bumpTest n) (bumpTest n) ⟨-p.1,-p.2⟩).symm

end Periodic

end MicromagneticDynamicsLaw.Fourier
