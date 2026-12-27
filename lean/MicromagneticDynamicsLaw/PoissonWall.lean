-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.PoissonWall

open MeasureTheory Real Set Filter
open scoped Topology

/-- Poisson average in rescaled coordinates, including height zero. -/
def Q (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  (1 / π) * ∫ t : ℝ, f (x + s * t) / (1 + t ^ 2)

/-- Formula for the height derivative at positive heights. -/
def Qs (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  (1 / π) * ∫ t : ℝ, deriv f (x + s * t) * t / (1 + t ^ 2)

/-- Formula for the second height derivative at positive heights. -/
def Qss (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  (1 / π) * ∫ t : ℝ, deriv (deriv f) (x + s * t) * t ^ 2 / (1 + t ^ 2)

/-- Trace, differentiability, uniform bounds and end states of the Poisson
average for the orientation in §1. The height derivatives are only used
in the open upper half-plane. -/
structure Properties (f : ℝ → ℝ) : Prop where
  trace : ∀ x, Q f x 0 = f x
  cont : Continuous (fun p : ℝ × ℝ => Q f p.1 p.2)
  contX : Continuous (fun p : ℝ × ℝ => Q (deriv f) p.1 p.2)
  contXX : Continuous (fun p : ℝ × ℝ => Q (deriv (deriv f)) p.1 p.2)
  bound : ∃ B : ℝ, ∀ x s, |Q f x s| ≤ B
  boundX : ∃ B : ℝ, ∀ x s, |Q (deriv f) x s| ≤ B
  boundXX : ∃ B : ℝ, ∀ x s, |Q (deriv (deriv f)) x s| ≤ B
  dx : ∀ x s, HasDerivAt (fun y => Q f y s) (Q (deriv f) x s) x
  dxx : ∀ x s, HasDerivAt (fun y => Q (deriv f) y s) (Q (deriv (deriv f)) x s) x
  ds : ∀ x s, 0 < s → HasDerivAt (Q f x) (Qs f x s) s
  dss : ∀ x s, 0 < s → HasDerivAt (Qs f x) (Qss f x s) s
  contS : ∀ x, ContinuousOn (Qs f x) (Ioi 0)
  harmonic : ∀ x s, 0 < s → Q (deriv (deriv f)) x s + Qss f x s = 0
  left : ∀ s, Tendsto (fun x => Q f x s) atBot (𝓝 1)
  right : ∀ s, Tendsto (fun x => Q f x s) atTop (𝓝 (-1))
  leftX : ∀ s, Tendsto (fun x => Q (deriv f) x s) atBot (𝓝 0)
  rightX : ∀ s, Tendsto (fun x => Q (deriv f) x s) atTop (𝓝 0)

variable {f : ℝ → ℝ} {B : ℝ}

private theorem mass (a : ℝ) :
    (1 / π) * (∫ t : ℝ, a / (1 + t ^ 2)) = a := by
  simp_rw [div_eq_mul_inv, integral_const_mul, integral_univ_inv_one_add_sq]
  field_simp

/-- The trace identity is pointwise and requires no regularity. -/
@[simp] theorem Q_zero (f : ℝ → ℝ) (x : ℝ) : Q f x 0 = f x := by
  simpa only [Q, zero_mul, add_zero] using mass (f x)

private theorem majorant (b : ℝ) : Integrable (fun t : ℝ => b / (1 + t ^ 2)) := by
  simp only [div_eq_mul_inv]
  exact integrable_inv_one_add_sq.const_mul b

private theorem norm_le {a b : ℝ} (h : |a| ≤ b) (t : ℝ) :
    ‖a / (1 + t ^ 2)‖ ≤ b / (1 + t ^ 2) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right h ht.le

private theorem measurable (hf : Continuous f) (x s : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => f (x + s * t) / (1 + t ^ 2)) volume :=
  ((hf.comp (show Continuous (fun t : ℝ => x + s * t) by fun_prop)).div
    (by fun_prop) (fun t => by positivity)).aestronglyMeasurable

theorem integrable_Q (hf : Continuous f) (hb : ∀ y, |f y| ≤ B) (x s : ℝ) :
    Integrable (fun t : ℝ => f (x + s * t) / (1 + t ^ 2)) :=
  (majorant B).mono' (measurable hf x s)
    (Eventually.of_forall fun t => norm_le (hb _) t)

/-- The Poisson average preserves every uniform absolute bound. -/
theorem abs_Q_le (hb : ∀ y, |f y| ≤ B) (x s : ℝ) : |Q f x s| ≤ B := by
  rw [Q, abs_mul, abs_of_pos (show 0 < 1 / π by positivity), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (majorant B)
      (Eventually.of_forall fun t => norm_le (hb (x + s * t)) t))
    (by positivity : 0 ≤ 1 / π)).trans_eq (mass B)

/-- Joint continuity, including the boundary, by domination in rescaled coordinates. -/
theorem continuous_Q (hf : Continuous f) (hb : ∀ y, |f y| ≤ B) :
    Continuous (fun p : ℝ × ℝ => Q f p.1 p.2) := by
  refine continuous_const.mul (continuous_of_dominated
    (F := fun p : ℝ × ℝ => fun t : ℝ => f (p.1 + p.2 * t) / (1 + t ^ 2))
    (fun p => measurable hf p.1 p.2) (fun p => Eventually.of_forall fun t =>
      norm_le (hb _) t) (majorant B) (Eventually.of_forall fun t => ?_))
  exact (hf.comp (continuous_fst.add (continuous_snd.mul continuous_const))).div_const _

private theorem tendsto_Q {l : Filter ℝ} [l.IsCountablyGenerated]
    (hshift : ∀ c : ℝ, Tendsto (fun x : ℝ => x + c) l l)
    (hf : Continuous f) (hb : ∀ y, |f y| ≤ B) {a : ℝ} (hl : Tendsto f l (𝓝 a)) (s : ℝ) :
    Tendsto (fun x => Q f x s) l (𝓝 a) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun x t : ℝ => f (x + s * t) / (1 + t ^ 2))
    (f := fun t : ℝ => a / (1 + t ^ 2)) (l := l) (fun t : ℝ => B / (1 + t ^ 2))
    (Eventually.of_forall fun x => measurable hf x s)
    (Eventually.of_forall fun x => Eventually.of_forall fun t => norm_le (hb _) t)
    (majorant B) (Eventually.of_forall fun t => (hl.comp (hshift (s * t))).div_const _)
  simpa only [mass, Q] using h.const_mul (1 / π)

theorem tendsto_Q_atBot (hf : Continuous f) (hb : ∀ y, |f y| ≤ B) {a : ℝ}
    (hl : Tendsto f atBot (𝓝 a)) (s : ℝ) :
    Tendsto (fun x => Q f x s) atBot (𝓝 a) :=
  tendsto_Q (fun c => tendsto_atBot_add_const_right _ c tendsto_id) hf hb hl s

theorem tendsto_Q_atTop (hf : Continuous f) (hb : ∀ y, |f y| ≤ B) {a : ℝ}
    (hr : Tendsto f atTop (𝓝 a)) (s : ℝ) :
    Tendsto (fun x => Q f x s) atTop (𝓝 a) :=
  tendsto_Q (fun c => tendsto_atTop_add_const_right _ c tendsto_id) hf hb hr s

/-- Rescaled Poisson averages are even in the height. -/
theorem Q_neg_height (f : ℝ → ℝ) (x s : ℝ) : Q f x (-s) = Q f x s := by
  rw [Q, Q, ← integral_neg_eq_self (fun t : ℝ => f (x + s * t) / (1 + t ^ 2)) volume]
  simp only [neg_mul, mul_neg, neg_sq]

/-- The odd symmetry of the normal component in §1 persists at every height. -/
theorem Q_odd (ho : ∀ y, f (-y) = -f y) (x s : ℝ) : Q f (-x) s = -Q f x s := by
  rw [← Q_neg_height f (-x) s, Q, Q]
  have he (t : ℝ) : -x + -s * t = -(x + s * t) := by ring
  simp_rw [he, ho, neg_div, integral_neg, mul_neg]

private theorem compact_bound (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ b : ℝ, ∀ y, |f y| ≤ b := by
  obtain ⟨b, hb⟩ := (hc.abs.isCompact_range hf.abs).bddAbove
  exact ⟨b, fun y => hb ⟨y, rfl⟩⟩

private theorem compact_limits (hc : HasCompactSupport f) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hc
  exact ⟨tendsto_const_nhds.congr' (hc.filter_mono atBot_le_cocompact).symm,
    tendsto_const_nhds.congr' (hc.filter_mono atTop_le_cocompact).symm⟩

/-- Differentiation in the horizontal variable is valid even at height zero. -/
theorem hasDerivAt_Q_x (hf : ContDiff ℝ 1 f) (hb : ∀ y, |f y| ≤ B)
    (hc : HasCompactSupport (deriv f)) (x s : ℝ) :
    HasDerivAt (fun y => Q f y s) (Q (deriv f) x s) x := by
  obtain ⟨hd, hd'⟩ := contDiff_one_iff_deriv.mp hf
  obtain ⟨b, h⟩ := compact_bound hd' hc
  have hdiff (t y : ℝ) : HasDerivAt (fun z => f (z + s * t) / (1 + t ^ 2))
      (deriv f (y + s * t) / (1 + t ^ 2)) y := by
    simpa only [Function.comp_def, mul_one] using
      (((hd (y + s * t)).hasDerivAt.comp y ((hasDerivAt_id' y).add_const (s * t))).div_const
        (1 + t ^ 2))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t : ℝ => f (y + s * t) / (1 + t ^ 2))
    (F' := fun y t : ℝ => deriv f (y + s * t) / (1 + t ^ 2))
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall fun y => measurable hf.continuous y s)
    (integrable_Q hf.continuous hb x s) (measurable hd' x s)
    (Eventually.of_forall fun t y _ => norm_le (h _) t) (majorant b)
    (Eventually.of_forall fun t y _ => hdiff t y)).2.const_mul (1 / π)

private def weighted (g : ℝ → ℝ) (n : ℕ) (x u t : ℝ) :=
  g (x + u * t) * t ^ n / (1 + t ^ 2)

private theorem weighted_measurable (hf : Continuous f) (n : ℕ) (x u : ℝ) :
    AEStronglyMeasurable (weighted f n x u) volume := by
  apply Continuous.aestronglyMeasurable
  unfold weighted
  exact ((hf.comp (show Continuous (fun t : ℝ => x + u * t) by fun_prop)).mul
    (by fun_prop)).div (by fun_prop) (fun t => by positivity)

/-- On a strip bounded away from height zero, the factor tⁿ is absorbed
by the bounded compactly supported function y ↦ f(y)(y − x)ⁿ. -/
private theorem weighted_bound (hf : Continuous f) (hc : HasCompactSupport f)
    (n : ℕ) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, ∀ t u : ℝ, a < u → ‖weighted f n x u t‖ ≤ b / (1 + t ^ 2) := by
  obtain ⟨b, hb⟩ := compact_bound (f := fun y => f y * (y - x) ^ n)
    (hf.mul (by fun_prop)) (hc.mul_right (f' := fun y => (y - x) ^ n))
  refine ⟨b / a ^ n, fun t u hu => norm_le ?_ t⟩
  apply (le_div_iff₀ (pow_pos ha n)).mpr
  calc
    |f (x + u * t) * t ^ n| * a ^ n
        ≤ |f (x + u * t) * t ^ n| * u ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu.le n) (abs_nonneg _)
    _ = |f (x + u * t) * (x + u * t - x) ^ n| := by
      rw [add_sub_cancel_left, mul_pow, mul_comm (u ^ n), ← mul_assoc,
        abs_mul (_ * _), abs_of_pos (pow_pos (ha.trans hu) n)]
    _ ≤ b := hb (x + u * t)

private theorem weighted_integrable (hf : Continuous f) (hc : HasCompactSupport f)
    (n : ℕ) (x : ℝ) {s : ℝ} (hs : 0 < s) : Integrable (weighted f n x s) := by
  obtain ⟨b, hb⟩ := weighted_bound hf hc n x (half_pos hs)
  exact (majorant b).mono' (weighted_measurable hf n x s)
    (Eventually.of_forall fun t => hb t s (half_lt_self hs))

/-- Absolute convergence of the first height derivative formula. -/
theorem integrable_Qs (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport (deriv f))
    (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ => deriv f (x + s * t) * t / (1 + t ^ 2)) := by
  have hi := weighted_integrable hf.continuous_deriv_one hc 1 x hs
  unfold weighted at hi
  simpa only [pow_one] using hi

/-- Absolute convergence of the second height derivative formula. -/
theorem integrable_Qss (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport (deriv f))
    (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ => deriv (deriv f) (x + s * t) * t ^ 2 / (1 + t ^ 2)) := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  exact weighted_integrable hd.continuous_deriv_one hc.deriv 2 x hs

private theorem hasDerivAt_weighted (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport (deriv f))
    (n : ℕ) (x : ℝ) {s : ℝ} (hs : 0 < s) (hi : Integrable (weighted f n x s)) :
    HasDerivAt (fun u => ∫ t, weighted f n x u t)
      (∫ t, weighted (deriv f) (n + 1) x s t) s := by
  obtain ⟨hd, hd'⟩ := contDiff_one_iff_deriv.mp hf
  obtain ⟨b, hb⟩ := weighted_bound hd' hc (n + 1) x (half_pos hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weighted f n x) (F' := weighted (deriv f) (n + 1) x)
    (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun u => weighted_measurable hf.continuous n x u) hi
    (weighted_measurable hd' (n + 1) x s)
    (Eventually.of_forall fun t u hu => hb t u hu) (majorant b)
    (Eventually.of_forall fun t u _ => ?_)).2
  have hu := ((hasDerivAt_id' u).mul_const t).const_add x
  simpa only [weighted, Function.comp_def, one_mul, pow_succ' t n, ← mul_assoc] using
    ((((hd (x + u * t)).hasDerivAt.comp u hu).mul_const (t ^ n)).div_const (1 + t ^ 2))

/-- First height derivative, only for positive heights. -/
theorem hasDerivAt_Q_s (hf : ContDiff ℝ 1 f) (hb : ∀ y, |f y| ≤ B)
    (hc : HasCompactSupport (deriv f)) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Q f x) (Qs f x s) s := by
  have hi : Integrable (weighted f 0 x s) := by
    unfold weighted
    simpa only [pow_zero, mul_one] using integrable_Q hf.continuous hb x s
  unfold Q Qs
  simpa only [weighted, pow_zero, mul_one, zero_add, pow_one] using!
    (hasDerivAt_weighted hf hc 0 x hs hi).const_mul (1 / π)

/-- Second height derivative in the open upper half-plane. -/
theorem hasDerivAt_Qs_s (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport (deriv f))
    (x : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (Qs f x) (Qss f x s) s := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  unfold Qs Qss
  simpa only [weighted, pow_one, one_add_one_eq_two] using!
    (hasDerivAt_weighted hd hc.deriv 1 x hs
      (weighted_integrable hd.continuous hc 1 x hs)).const_mul (1 / π)

/-- The two factors in the Laplacian sum to the denominator. The
remaining real-line integral vanishes by the fundamental theorem of
calculus applied to the compactly supported first derivative. -/
theorem harmonic_Q (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport (deriv f))
    (x : ℝ) {s : ℝ} (hs : 0 < s) : Q (deriv (deriv f)) x s + Qss f x s = 0 := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  obtain ⟨hd₁, hd₂⟩ := contDiff_one_iff_deriv.mp hd
  obtain ⟨b, hb⟩ := compact_bound hd₂ hc.deriv
  have h₀ : (∫ y, deriv (deriv f) y) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun y => (hd₁ y).hasDerivAt)
      (hd₂.integrable_of_hasCompactSupport hc.deriv)
      (hd.continuous.integrable_of_hasCompactSupport hc)
  have h₁ : (∫ t : ℝ, deriv (deriv f) (x + s * t)) = 0 := by
    rw [Measure.integral_comp_mul_left (fun y => deriv (deriv f) (x + y)) s,
      integral_add_left_eq_self, h₀, smul_zero]
  have h₂ (t : ℝ) : deriv (deriv f) (x + s * t) / (1 + t ^ 2) +
      deriv (deriv f) (x + s * t) * t ^ 2 / (1 + t ^ 2) =
      deriv (deriv f) (x + s * t) := by
    have hp : 0 < 1 + t ^ 2 := by positivity
    field_simp
  rw [Q, Qss, ← mul_add, ← integral_add (integrable_Q hd₂ hb x s) (integrable_Qss hf hc x hs)]
  simp_rw [h₂, h₁, mul_zero]

/-- A first-moment formula for the height derivative. The two boundary
functions on the right both have compact support. -/
theorem Qs_eq_moment (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport (deriv f))
    (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Qs f x s =
      (Q (fun y => deriv f y * y) x s - x * Q (deriv f) x s) / s := by
  have hd := hf.continuous_deriv_one
  have hm : HasCompactSupport (fun y => deriv f y * y) :=
    hc.mul_right (f' := fun y => y)
  obtain ⟨b, hb⟩ := compact_bound hd hc
  obtain ⟨c, hc'⟩ := compact_bound (hd.mul continuous_id') hm
  have hi := integrable_Q (hd.mul continuous_id') hc' x s
  simp only [Pi.mul_apply] at hi
  have hj := (integrable_Q hd hb x s).const_mul x
  have he (t : ℝ) :
      deriv f (x + s * t) * (x + s * t) / (1 + t ^ 2) -
        x * (deriv f (x + s * t) / (1 + t ^ 2)) =
      s * (deriv f (x + s * t) * t / (1 + t ^ 2)) := by ring
  rw [Qs, Q, Q, mul_left_comm x, ← mul_sub, ← integral_const_mul x, ← integral_sub hi hj]
  simp_rw [he, integral_const_mul]
  field_simp

/-- The first height derivative is jointly continuous in the open half-plane. -/
theorem continuousOn_Qs (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport (deriv f)) :
    ContinuousOn (fun p : ℝ × ℝ => Qs f p.1 p.2) {p | 0 < p.2} := by
  have hd := hf.continuous_deriv_one
  have hm : HasCompactSupport (fun y => deriv f y * y) :=
    hc.mul_right (f' := fun y => y)
  obtain ⟨b, hb⟩ := compact_bound hd hc
  obtain ⟨c, hc'⟩ := compact_bound (hd.mul continuous_id') hm
  have hnum := (continuous_Q (hd.mul continuous_id') hc').sub
    (continuous_fst.mul (continuous_Q hd hb))
  have hden : ∀ p ∈ {p : ℝ × ℝ | 0 < p.2}, p.2 ≠ 0 := fun _ hp => ne_of_gt hp
  exact (hnum.continuousOn.div continuous_snd.continuousOn hden).congr
    (fun p hp => Qs_eq_moment hf hc p.1 hp)

/-- The second height derivative is jointly continuous in the open
half-plane by harmonicity. -/
theorem Properties.continuousOn_Qss (h : Properties f) :
    ContinuousOn (fun p : ℝ × ℝ => Qss f p.1 p.2) {p | 0 < p.2} := by
  refine h.contXX.neg.continuousOn.congr fun p hp => ?_
  exact eq_neg_of_add_eq_zero_right (h.harmonic p.1 p.2 hp)

/-- All scalar Poisson data for a bounded C² wall with compactly supported
first derivative and opposite end states. -/
theorem properties (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport (deriv f))
    (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hl : Tendsto f atBot (𝓝 1)) (hr : Tendsto f atTop (𝓝 (-1))) : Properties f := by
  obtain ⟨b, h⟩ := hb
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdd := hd.continuous_deriv_one
  obtain ⟨b₁, h₁⟩ := compact_bound hd.continuous hc
  obtain ⟨b₂, h₂⟩ := compact_bound hdd hc.deriv
  exact {
    trace := Q_zero f
    cont := continuous_Q hf.continuous h
    contX := continuous_Q hd.continuous h₁
    contXX := continuous_Q hdd h₂
    bound := ⟨b, abs_Q_le h⟩
    boundX := ⟨b₁, abs_Q_le h₁⟩
    boundXX := ⟨b₂, abs_Q_le h₂⟩
    dx := hasDerivAt_Q_x hf₁ h hc
    dxx := hasDerivAt_Q_x hd h₁ hc.deriv
    ds := fun x _ hs => hasDerivAt_Q_s hf₁ h hc x hs
    dss := fun x _ hs => hasDerivAt_Qs_s hf hc x hs
    contS := fun x _ hs => (hasDerivAt_Qs_s hf hc x hs).continuousAt.continuousWithinAt
    harmonic := fun x _ hs => harmonic_Q hf hc x hs
    left := tendsto_Q_atBot hf.continuous h hl
    right := tendsto_Q_atTop hf.continuous h hr
    leftX := tendsto_Q_atBot hd.continuous h₁ (compact_limits hc).1
    rightX := tendsto_Q_atTop hd.continuous h₁ (compact_limits hc).2 }

/-- Specialization to profiles with literal constant tails. In this case
boundedness, compact derivative support and the limits follow automatically. -/
theorem properties_of_tails (hf : ContDiff ℝ 2 f) {R : ℝ}
    (hl : ∀ x, x ≤ -R → f x = 1) (hr : ∀ x, R ≤ x → f x = -1) : Properties f := by
  have hc : HasCompactSupport (deriv f) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx => ?_
    rcases not_and_or.mp (mt mem_Icc.mpr hx) with h | h
    · have he : f =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [gt_mem_nhds (lt_of_not_ge h)] with y hy using hl y hy.le
      rw [he.deriv_eq, deriv_const]
    · have he : f =ᶠ[𝓝 x] (fun _ => -1) := by
        filter_upwards [lt_mem_nhds (lt_of_not_ge h)] with y hy using hr y hy.le
      rw [he.deriv_eq, deriv_const]
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine properties hf hc ⟨max b 1, fun x => ?_⟩ ?_ ?_
  · by_cases h : x ∈ Icc (-R) R
    · exact (hb x h).trans (le_max_left _ _)
    rcases not_and_or.mp (mt mem_Icc.mpr h) with he | he
    · simp [hl x (lt_of_not_ge he).le]
    · simp [hr x (lt_of_not_ge he).le]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-R)] with x hx using (hl x hx).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop R] with x hx using (hr x hx).symm

namespace Properties

/-- A horizontal slice cannot be constant, since its two limits disagree. -/
theorem nonconstant (h : Properties f) (s a : ℝ) : ∃ x, Q f x s ≠ a := by
  by_contra! hconst
  have hl := h.left s
  have hr := h.right s
  simp_rw [hconst] at hl hr
  have hl' : a = 1 := tendsto_nhds_unique tendsto_const_nhds hl
  have hr' : a = -1 := tendsto_nhds_unique tendsto_const_nhds hr
  linarith

/-- At each height, even zero, the horizontal derivative is nonzero somewhere. -/
theorem nonzeroX (h : Properties f) (s : ℝ) : ∃ x, Q (deriv f) x s ≠ 0 := by
  obtain ⟨x, hx⟩ := h.nonconstant s (Q f 0 s)
  by_contra! hzero
  exact hx (is_const_of_deriv_eq_zero (f := fun y => Q f y s)
    (fun y => (h.dx y s).differentiableAt)
    (fun y => (h.dx y s).deriv.trans (hzero y)) x 0)

/-- The classical Laplace equation, expressed with the actual second
partial derivatives of the average. -/
theorem laplacian (h : Properties f) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (fun y => Q f y s)) x + deriv (deriv (Q f x)) s = 0 := by
  have hx : deriv (fun y => Q f y s) = fun y => Q (deriv f) y s :=
    funext fun y => (h.dx y s).deriv
  have hu : deriv (Q f x) =ᶠ[𝓝 s] Qs f x := by
    filter_upwards [lt_mem_nhds hs] with u hu using (h.ds x u hu).deriv
  rw [hx, (h.dxx x s).deriv, hu.deriv_eq, (h.dss x s hs).deriv, h.harmonic x s hs]

end Properties

section SmoothWall

open scoped ContDiff

/-- An odd angle in [−π/2, π/2], with exact constant tails outside [−1,1]. -/
def wallAngle (x : ℝ) : ℝ := (π / 2) * (smoothTransition (-x) - smoothTransition x)

/-- A smooth, odd normal component with the end states of §1. -/
def wall (x : ℝ) : ℝ := sin (wallAngle x)

theorem wallAngle_smooth : ContDiff ℝ ∞ wallAngle := by
  unfold wallAngle
  fun_prop

theorem wall_smooth : ContDiff ℝ ∞ wall := wallAngle_smooth.sin

theorem wall_odd (x : ℝ) : wall (-x) = -wall x := by
  have he : wallAngle (-x) = -wallAngle x := by
    simp only [wallAngle, neg_neg, ← mul_neg, neg_sub]
  rw [wall, he, sin_neg, wall]

theorem wall_left (x : ℝ) (hx : x ≤ -1) : wall x = 1 := by
  rw [wall, wallAngle, smoothTransition.one_of_one_le (by linarith : 1 ≤ -x),
    smoothTransition.zero_of_nonpos (by linarith : x ≤ 0), sub_zero, mul_one, sin_pi_div_two]

theorem wall_right (x : ℝ) (hx : 1 ≤ x) : wall x = -1 := by
  simpa only [wall_odd, neg_neg] using
    congrArg Neg.neg (wall_left (-x) (neg_le_neg hx))

/-- The nonnegative transverse component from §1 is smooth across the
endpoints. This follows from the angle parametrization. -/
theorem wall_transverse (x : ℝ) : √(1 - wall x ^ 2) = cos (wallAngle x) := by
  have hlo : -1 ≤ smoothTransition (-x) - smoothTransition x := by
    linarith [smoothTransition.le_one x, smoothTransition.nonneg (-x)]
  have hhi : smoothTransition (-x) - smoothTransition x ≤ 1 := by
    linarith [smoothTransition.le_one (-x), smoothTransition.nonneg x]
  exact (cos_eq_sqrt_one_sub_sin_sq
    (by simpa only [mul_neg_one, wallAngle] using mul_le_mul_of_nonneg_left hlo pi_div_two_pos.le)
    (by simpa only [mul_one, wallAngle] using mul_le_mul_of_nonneg_left hhi pi_div_two_pos.le)).symm

theorem wall_transverse_smooth : ContDiff ℝ ∞ (fun x => √(1 - wall x ^ 2)) := by
  simp_rw [wall_transverse]
  exact wallAngle_smooth.cos

theorem wall_properties : Properties wall :=
  properties_of_tails (wall_smooth.of_le (by simp)) wall_left wall_right

/-- A nonvacuous smooth wall with a nonzero horizontal Poisson derivative
at every height. -/
theorem exists_wall :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ (fun x => √(1 - g x ^ 2)) ∧
      (∀ x, g (-x) = -g x) ∧ (∀ x, x ≤ -1 → g x = 1) ∧ (∀ x, 1 ≤ x → g x = -1) ∧
      Properties g ∧ (∀ s, ∃ x, Q (deriv g) x s ≠ 0) :=
  ⟨wall, wall_smooth, wall_transverse_smooth, wall_odd, wall_left, wall_right,
    wall_properties, wall_properties.nonzeroX⟩

end SmoothWall

end MicromagneticDynamicsLaw.PoissonWall
