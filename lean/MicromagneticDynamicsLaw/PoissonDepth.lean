-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.PoissonDepth

open MeasureTheory Set Filter
open scoped Topology

/-! # Depth derivatives of the Poisson slab potential

The two faces are at depths `-a` and `a`. The oriented interval in `W` includes
both the interior and the exterior, with negative orientation below the midplane.
-/

/-- Potential obtained by integrating a kernel between the two distances to the faces. -/
def W (a : ℝ) (q : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in |z - a|..|z + a|, q s

/-- Depth flux with the mean of the two traces at each face when `q` is continuous. -/
def T (a : ℝ) (q : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sign (z + a) * q |z + a| - Real.sign (z - a) * q |z - a|)

variable {a z : ℝ} {q r g : ℝ → ℝ}

theorem W_const_mul (a c : ℝ) (q : ℝ → ℝ) (z : ℝ) :
    W a (fun s ↦ c * q s) z = c * W a q z := by
  rw [W, W, intervalIntegral.integral_const_mul]
  ring

theorem W_neg (a : ℝ) (q : ℝ → ℝ) (z : ℝ) : W a q (-z) = -W a q z := by
  rw [W, W, show -z - a = -(z + a) by ring, show -z + a = -(z - a) by ring,
    abs_neg, abs_neg, intervalIntegral.integral_symm, mul_neg]

theorem T_neg (a : ℝ) (q : ℝ → ℝ) (z : ℝ) : T a q (-z) = T a q z := by
  rw [T, T, show -z - a = -(z + a) by ring, show -z + a = -(z - a) by ring,
    abs_neg, abs_neg, Real.sign_neg, Real.sign_neg]
  ring

/-- A kernel bounded at positive distances gives an interior bound proportional
to depth, and an exterior bound proportional to half-thickness. -/
theorem abs_W_le {M : ℝ} (hq : ∀ s : ℝ, 0 < s → |q s| ≤ M) (a z : ℝ) :
    |W a q z| ≤ M * min |z| |a| := by
  have hM := (abs_nonneg _).trans (hq 1 one_pos)
  have hlen : abs (|z + a| - |z - a|) ≤ 2 * min |z| |a| := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply le_min
    · have h := abs_abs_sub_abs_le (z + a) (-(z - a))
      rw [abs_neg, show z + a - -(z - a) = 2 * z by ring, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
      exact h
    · have h := abs_abs_sub_abs_le (z + a) (z - a)
      rw [show z + a - (z - a) = 2 * a by ring, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
      exact h
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := |z - a|) (b := |z + a|) (f := q) (C := M) fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hq s (lt_of_le_of_lt (le_min (abs_nonneg _) (abs_nonneg _)) hs.1)
  rw [Real.norm_eq_abs] at hi
  rw [W, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [hi.trans (mul_le_mul_of_nonneg_left hlen hM)]

theorem W_eq_sub (hq : Continuous q) (a z : ℝ) :
    W a q z = (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..|z + a|, q s) -
      ∫ s in (0 : ℝ)..|z - a|, q s) := by
  rw [intervalIntegral.integral_interval_sub_left (hq.intervalIntegrable _ _)
    (hq.intervalIntegrable _ _)]
  rfl

theorem continuous_W (hq : Continuous q) (a : ℝ) : Continuous (W a q) := by
  have hc : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, q s) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hq.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  rw [funext (W_eq_sub hq a)]
  exact continuous_const.mul ((hc.comp (continuous_id.add continuous_const).abs).sub
    (hc.comp (continuous_id.sub continuous_const).abs))

private theorem hasDerivAt_abs_sign {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ |u|) (Real.sign t) t := by
  rcases ht.lt_or_gt with h | h
  · rw [Real.sign_of_neg h]
    exact hasDerivAt_abs_neg h
  · rw [Real.sign_of_pos h]
    exact hasDerivAt_abs_pos h

/-- The potential has classical derivative `T` away from the two faces. -/
theorem hasDerivAt_W (hq : Continuous q) (hm : z ≠ -a) (hp : z ≠ a) :
    HasDerivAt (W a q) (T a q z) z := by
  have h₁ := (hasDerivAt_abs_sign (show z + a ≠ 0 from mt eq_neg_of_add_eq_zero_left hm)).comp
    z ((hasDerivAt_id' z).add_const a)
  have h₂ := (hasDerivAt_abs_sign (sub_ne_zero.mpr hp)).comp z ((hasDerivAt_id' z).sub_const a)
  have hd := (((hq.integral_hasStrictDerivAt 0 |z + a|).hasDerivAt.comp z h₁).sub
    ((hq.integral_hasStrictDerivAt 0 |z - a|).hasDerivAt.comp z h₂)).const_mul (1 / 2 : ℝ)
  rw [funext (W_eq_sub hq a), T]
  rw [mul_one, mul_one, mul_comm (q _), mul_comm (q _)] at hd
  exact hd

private theorem hasDerivAt_signed {t : ℝ} (ht : t ≠ 0)
    (hd : DifferentiableAt ℝ q |t|) :
    HasDerivAt (fun u : ℝ ↦ Real.sign u * q |u|) (deriv q |t|) t := by
  have hc := hd.hasDerivAt.comp t (hasDerivAt_abs_sign ht)
  rcases ht.lt_or_gt with h | h
  · rw [Real.sign_of_neg h] at hc
    apply (show HasDerivAt (fun u : ℝ ↦ -1 * q |u|) (deriv q |t|) t by
      simpa using hc.const_mul (-1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    rw [Real.sign_of_neg hu]
  · rw [Real.sign_of_pos h, mul_one] at hc
    apply (show HasDerivAt (fun u : ℝ ↦ q |u|) (deriv q |t|) t by
      exact hc).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    rw [Real.sign_of_pos hu, one_mul]

/-- Integrating the second derivative only between strictly positive distances
cancels the integration constant, without touching the derivative at zero. -/
theorem deriv_sub_eq_neg_integral (hr : Continuous r)
    (hdd : ∀ s : ℝ, 0 < s → HasDerivAt (deriv q) (-r s) s)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    deriv q v - deriv q u = -(∫ s in u..v, r s) := by
  rw [← intervalIntegral.integral_neg]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hdd s ((lt_min hu hv).trans_le hs.1)) (hr.neg.intervalIntegrable u v)).symm

/-- The regular part of the depth derivative of `T` is `-W a r`. -/
theorem hasDerivAt_T (hr : Continuous r)
    (hd : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ q s)
    (hdd : ∀ s : ℝ, 0 < s → HasDerivAt (deriv q) (-r s) s)
    (hm : z ≠ -a) (hp : z ≠ a) :
    HasDerivAt (T a q) (-W a r z) z := by
  have hm' : z + a ≠ 0 := mt eq_neg_of_add_eq_zero_left hm
  have hp' := sub_ne_zero.mpr hp
  have h₁ := (hasDerivAt_signed hm' (hd _ (abs_pos.mpr hm'))).comp z
    ((hasDerivAt_id' z).add_const a)
  have h₂ := (hasDerivAt_signed hp' (hd _ (abs_pos.mpr hp'))).comp z
    ((hasDerivAt_id' z).sub_const a)
  have h := (h₁.sub h₂).const_mul (1 / 2 : ℝ)
  rw [mul_one, mul_one, deriv_sub_eq_neg_integral hr hdd (abs_pos.mpr hp')
    (abs_pos.mpr hm'), mul_neg] at h
  exact h

/-- A compactly supported weight makes the potential integrable, including the exterior. -/
theorem integrable_W_mul (hq : Continuous q) (hg : Continuous g) (hgc : HasCompactSupport g)
    (a : ℝ) : Integrable (fun z ↦ W a q z * g z) :=
  ((continuous_W hq a).mul hg).integrable_of_hasCompactSupport hgc.mul_left

private theorem integrable_sign_mul {f u : ℝ → ℝ} (hu : Continuous u) (hf : Integrable f) :
    Integrable (fun z ↦ Real.sign (u z) * f z) := by
  have hp := hf.indicator (isOpen_lt continuous_const hu).measurableSet (s := {z | 0 < u z})
  have hn := hf.indicator (isOpen_lt hu continuous_const).measurableSet (s := {z | u z < 0})
  refine (hp.sub hn).congr (ae_of_all _ fun z ↦ ?_)
  rcases lt_trichotomy (u z) 0 with hz | hz | hz
  · simp [indicator, Real.sign_of_neg hz, hz, hz.not_gt]
  · simp [indicator, hz]
  · simp [indicator, Real.sign_of_pos hz, hz, hz.not_gt]

/-- A compactly supported weight makes the flux integrable across both jumps. -/
theorem integrable_T_mul (hq : Continuous q) (hg : Continuous g) (hgc : HasCompactSupport g)
    (a : ℝ) : Integrable (fun z ↦ T a q z * g z) := by
  have hi : ∀ u : ℝ → ℝ, Continuous u →
      Integrable (fun z ↦ Real.sign (u z) * (q |u z| * g z)) := by
    intro u hu
    exact integrable_sign_mul hu
      (((hq.comp hu.abs).mul hg).integrable_of_hasCompactSupport hgc.mul_left)
  simp only [T, mul_assoc, sub_mul]
  exact ((hi (fun z ↦ z + a) (continuous_id.add continuous_const)).sub
    (hi (fun z ↦ z - a) (continuous_id.sub continuous_const))).const_mul _

/-- Integration by parts at two faces. The continuous extensions `l`, `m`, `u`
give the traces from below, inside, and above. Only equality on open intervals
is required, so the values assigned at the two faces are immaterial. -/
private theorem parts_two_faces {f D l m u : ℝ → ℝ} (ha : 0 < a)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hf : ∀ z, z ≠ -a → z ≠ a → HasDerivAt f (D z) z)
    (hi : Integrable (fun z ↦ D z * g z)) (hj : Integrable (fun z ↦ f z * deriv g z))
    (hl : Continuous l) (hm : Continuous m) (hu : Continuous u)
    (hel : EqOn l f (Iio (-a))) (hem : EqOn m f (Ioo (-a) a)) (heu : EqOn u f (Ioi a)) :
    (∫ z, D z * g z) + (∫ z, f z * deriv g z) =
      (l (-a) - m (-a)) * g (-a) + (m a - u a) * g a := by
  let H := fun z ↦ D z * g z + f z * deriv g z
  have hint : Integrable H := hi.add hj
  have hder {p : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (he : EqOn p f s)
      {z : ℝ} (hz : z ∈ s) (hz₁ : z ≠ -a) (hz₂ : z ≠ a) :
      HasDerivAt (p * g) (H z) z := by
    apply ((hf z hz₁ hz₂).mul (hg.differentiable_one z).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hz] with y hy
    exact congrArg (· * g y) (he hy)
  have hlim (p : ℝ → ℝ) : Tendsto (p * g) (cocompact ℝ) (𝓝 0) := by
    have he := hasCompactSupport_iff_eventuallyEq.mp (show HasCompactSupport (p * g) from
      hgc.mul_left)
    rw [coclosedCompact_eq_cocompact] at he
    exact tendsto_const_nhds.congr' he.symm
  have hle : -a < a := by linarith
  have hL : (∫ z in Iic (-a), H z) = (l * g) (-a) - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto
      (hl.mul hg.continuous).continuousWithinAt
      (fun z hz ↦ hder isOpen_Iio hel hz (mem_Iio.mp hz).ne
        ((mem_Iio.mp hz).trans hle).ne)
      hint.integrableOn ((hlim l).mono_left atBot_le_cocompact)
  have hM : (∫ z in Ioc (-a) a, H z) = (m * g) a - (m * g) (-a) := by
    rw [← intervalIntegral.integral_of_le hle.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle.le
      (hm.mul hg.continuous).continuousOn
      (fun z hz ↦ hder isOpen_Ioo hem hz hz.1.ne' hz.2.ne) hint.intervalIntegrable
  have hU : (∫ z in Ioi a, H z) = 0 - (u * g) a :=
    integral_Ioi_of_hasDerivAt_of_tendsto
      (hu.mul hg.continuous).continuousWithinAt
      (fun z hz ↦ hder isOpen_Ioi heu hz (hle.trans (mem_Ioi.mp hz)).ne'
        (mem_Ioi.mp hz).ne')
      hint.integrableOn ((hlim u).mono_left atTop_le_cocompact)
  rw [← integral_add hi hj]
  change (∫ z, H z) = _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := a),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn,
    ← Iic_union_Ioc_eq_Iic hle.le,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
      hint.integrableOn, hL, hM, hU]
  simp only [Pi.mul_apply]
  ring

/-- First weak depth identity on the whole line. The potential has no jump. -/
theorem integral_W_mul_deriv (ha : 0 < a) (hq : Continuous q)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ z, W a q z * deriv g z) = -(∫ z, T a q z * g z) := by
  have hc := continuous_W hq a
  have h := parts_two_faces ha hg hgc (fun _ hm hp ↦ hasDerivAt_W hq hm hp)
    (integrable_T_mul hq hg.continuous hgc a)
    (integrable_W_mul hq hg.continuous_deriv_one hgc.deriv a)
    hc hc hc (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp only [sub_self, zero_mul, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm, h])

/-- Second weak depth identity on the whole line. The regular term comes
from `q'' = -r` on the positive half-line. The jumps of `T` are `q 0` at
`-a` and `-q 0` at `a`, and enter with opposite signs after integration by parts. -/
theorem integral_T_mul_deriv (ha : 0 < a) (hq : Continuous q) (hr : Continuous r)
    (hd : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ q s)
    (hdd : ∀ s : ℝ, 0 < s → HasDerivAt (deriv q) (-r s) s)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ z, T a q z * deriv g z) = (∫ z, W a r z * g z) + q 0 * (g a - g (-a)) := by
  let F := fun (b c z : ℝ) ↦ (1 / 2 : ℝ) * (b * q |z + a| - c * q |z - a|)
  have hc (b c : ℝ) : Continuous (F b c) := by
    unfold F
    fun_prop
  have hl : EqOn (F (-1) (-1)) (T a q) (Iio (-a)) := by
    intro z hz
    change z < -a at hz
    rw [T, Real.sign_of_neg (show z + a < 0 by linarith),
      Real.sign_of_neg (show z - a < 0 by linarith)]
  have hm : EqOn (F 1 (-1)) (T a q) (Ioo (-a) a) := by
    intro z hz
    rw [T, Real.sign_of_pos (show 0 < z + a by linarith [hz.1]),
      Real.sign_of_neg (sub_neg.mpr hz.2)]
  have hu : EqOn (F 1 1) (T a q) (Ioi a) := by
    intro z hz
    change a < z at hz
    rw [T, Real.sign_of_pos (show 0 < z + a by linarith), Real.sign_of_pos (sub_pos.mpr hz)]
  have hi : Integrable (fun z ↦ -W a r z * g z) := by
    simp only [neg_mul]
    exact (integrable_W_mul hr hg.continuous hgc a).neg
  have h := parts_two_faces ha hg hgc
    (fun _ h₁ h₂ ↦ hasDerivAt_T hr hd hdd h₁ h₂) hi
    (integrable_T_mul hq hg.continuous_deriv_one hgc.deriv a)
    (hc _ _) (hc _ _) (hc _ _) hl hm hu
  have lower : F (-1) (-1) (-a) - F 1 (-1) (-a) = -q 0 := by
    simp only [F, neg_add_cancel, abs_zero]
    ring
  have upper : F 1 (-1) a - F 1 1 a = q 0 := by
    simp only [F, sub_self, abs_zero]
    ring
  simp only [neg_mul, integral_neg, lower, upper] at h
  linarith

section Parameter

variable {Q Qx : ℝ → ℝ → ℝ}

/-- Joint continuity in the horizontal coordinate and depth, also through either face. -/
theorem continuous_W_param (hQ : Continuous (Function.uncurry Q)) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ W a (Q p.1) p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, Q p.1 s) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hQ
  simp_rw [fun p : ℝ × ℝ ↦ W_eq_sub (hQ.uncurry_left p.1) a p.2]
  exact continuous_const.mul
    ((hc.comp₂ continuous_fst (continuous_snd.add continuous_const).abs).sub
      (hc.comp₂ continuous_fst (continuous_snd.sub continuous_const).abs))

/-- The flux is jointly measurable even though it may jump at the faces. -/
theorem measurable_T_param (hQ : Continuous (Function.uncurry Q)) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ T a (Q p.1) p.2) := by
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet
      measurable_const (Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet
        measurable_const measurable_const)
  have h (u : ℝ × ℝ → ℝ) (hu : Continuous u) :
      Measurable (fun p ↦ Real.sign (u p) * Q p.1 |u p|) :=
    (hs.comp hu.measurable).mul (hQ.comp₂ continuous_fst hu.abs).measurable
  exact measurable_const.mul ((h (fun p ↦ p.2 + a) (continuous_snd.add continuous_const)).sub
    (h (fun p ↦ p.2 - a) (continuous_snd.sub continuous_const)))

/-- Differentiating in the horizontal variable only uses derivatives at positive
kernel depths. The local dominating constant is obtained on a compact rectangle. -/
theorem hasDerivAt_W_x_of_pos (hQ : ∀ x, Continuous (Q x))
    (hQx : Continuous (Function.uncurry Qx))
    (hd : ∀ x s, 0 < s → HasDerivAt (fun y ↦ Q y s) (Qx x s) x) (a x z : ℝ) :
    HasDerivAt (fun y ↦ W a (Q y) z) (W a (Qx x) z) x := by
  have hn : Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hk : IsCompact (Icc (x - 1) (x + 1) ×ˢ uIcc |z - a| |z + a|) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hQx.continuousOn
  have hi := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Q) (F' := Qx) (μ := volume) (a := |z - a|) (b := |z + a|)
    (bound := fun _ ↦ C) hn
    (Eventually.of_forall fun y ↦ (hQ y).aestronglyMeasurable)
    ((hQ x).intervalIntegrable _ _) (hQx.uncurry_left x).aestronglyMeasurable
    (ae_of_all _ fun s hs y hy ↦ hC (y, s) ⟨hy, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const
    (ae_of_all _ fun s hs y _ ↦ hd y s
      (lt_of_le_of_lt (le_min (abs_nonneg _) (abs_nonneg _)) hs.1))
  exact hi.2.const_mul (1 / 2 : ℝ)

/-- Horizontal differentiation of a jointly continuous kernel with continuous
horizontal derivative commutes with the slab operator. -/
theorem hasDerivAt_W_x (hQ : Continuous (Function.uncurry Q))
    (hQx : Continuous (Function.uncurry Qx))
    (hd : ∀ x s, HasDerivAt (fun y ↦ Q y s) (Qx x s) x) (a x z : ℝ) :
    HasDerivAt (fun y ↦ W a (Q y) z) (W a (Qx x) z) x :=
  hasDerivAt_W_x_of_pos (fun x ↦ hQ.uncurry_left x) hQx (fun x s _ ↦ hd x s) a x z

/-- Weak horizontal derivative at any fixed depth, including on the faces. -/
theorem integral_W_mul_deriv_x (hQ : Continuous (Function.uncurry Q))
    (hQx : Continuous (Function.uncurry Qx))
    (hd : ∀ x s, 0 < s → HasDerivAt (fun y ↦ Q y s) (Qx x s) x)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (a z : ℝ) :
    (∫ x, W a (Q x) z * deriv g x) = -(∫ x, W a (Qx x) z * g x) := by
  have hc : Continuous (fun x ↦ W a (Q x) z) :=
    (continuous_W_param hQ a).comp₂ continuous_id continuous_const
  have hc' : Continuous (fun x ↦ W a (Qx x) z) :=
    (continuous_W_param hQx a).comp₂ continuous_id continuous_const
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hasDerivAt_W_x_of_pos (fun y ↦ hQ.uncurry_left y) hQx hd a x z)
    (fun x _ ↦ (hg.differentiable_one x).hasDerivAt)
    ((hc.mul hg.continuous_deriv_one).integrable_of_hasCompactSupport hgc.deriv.mul_left)
    ((hc'.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    ((hc.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)

end Parameter

section Mode

/-- Real Poisson depth profile at spatial frequency of magnitude `k`. -/
def mode (k s : ℝ) : ℝ := Real.exp (-k * s)

theorem hasDerivAt_mode (k s : ℝ) :
    HasDerivAt (mode k) (-k * mode k s) s := by
  have h := ((hasDerivAt_id' s).const_mul (-k)).exp
  rw [mul_one, mul_comm] at h
  exact h

/-- The weak equation for an exponential mode has a unit source at the lower
face and a negative unit source at the upper face, including at zero frequency. -/
theorem integral_T_mode_mul_deriv (ha : 0 < a) (k : ℝ)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ z, T a (mode k) z * deriv g z) + k ^ 2 * (∫ z, W a (mode k) z * g z) =
      g a - g (-a) := by
  have hc : Continuous (mode k) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_mode k s).continuousAt
  have hd : deriv (mode k) = fun s ↦ -k * mode k s :=
    funext fun s ↦ (hasDerivAt_mode k s).deriv
  have hdd (s : ℝ) (_ : 0 < s) :
      HasDerivAt (deriv (mode k)) (-(-(k ^ 2) * mode k s)) s := by
    rw [hd, show -(-(k ^ 2) * mode k s) = -k * (-k * mode k s) by ring]
    exact (hasDerivAt_mode k s).const_mul _
  rw [integral_T_mul_deriv (r := fun s ↦ -(k ^ 2) * mode k s) ha hc (continuous_const.mul hc)
    (fun s _ ↦ (hasDerivAt_mode k s).differentiableAt) hdd hg hgc]
  have hm : mode k 0 = 1 := by simp [mode]
  simp only [W_const_mul, mul_assoc, integral_const_mul, hm]
  ring

/-- Closed form at nonzero frequency, valid inside and outside the slab. -/
theorem W_mode {k : ℝ} (hk : k ≠ 0) (a z : ℝ) :
    W a (mode k) z = (mode k |z - a| - mode k |z + a|) / (2 * k) := by
  have hd (s : ℝ) : HasDerivAt (fun t ↦ mode k t / (-k)) (mode k s) s := by
    have h := (hasDerivAt_mode k s).div_const (-k)
    rw [mul_comm, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hk)] at h
    exact h
  have hc : Continuous (mode k) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_mode k s).continuousAt
  rw [W, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable _ _)]
  field_simp
  ring

/-- The interior multiplier of Theorem 1.2 for nonzero frequency magnitude. -/
theorem W_mode_interior {k : ℝ} (hk : k ≠ 0) (hz : |z| ≤ a) :
    W a (mode k) z = Real.exp (-k * a) * Real.sinh (k * z) / k := by
  obtain ⟨hm, hp⟩ := abs_le.mp hz
  rw [W_mode hk, abs_of_nonpos (sub_nonpos.mpr hp),
    abs_of_nonneg (show 0 ≤ z + a by linarith), Real.sinh_eq, mode, mode,
    show -k * -(z - a) = -k * a + k * z by ring,
    show -k * (z + a) = -k * a + -(k * z) by ring, Real.exp_add, Real.exp_add]
  ring

/-- The zero frequency has interior multiplier `z`. -/
theorem W_mode_zero_interior (hz : |z| ≤ a) : W a (mode 0) z = z := by
  obtain ⟨hm, hp⟩ := abs_le.mp hz
  rw [W, abs_of_nonpos (sub_nonpos.mpr hp), abs_of_nonneg (show 0 ≤ z + a by linarith)]
  simp only [mode, neg_zero, zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The multiplier bound in the slab, extended to the exterior and to zero frequency. -/
theorem abs_W_mode_le {k : ℝ} (hk : 0 ≤ k) (a z : ℝ) :
    |W a (mode k) z| ≤ min |z| |a| := by
  have h (s : ℝ) (hs : 0 < s) : |mode k s| ≤ 1 := by
    rw [mode, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hs.le
  simpa only [one_mul] using abs_W_le h a z

end Mode

end MicromagneticDynamicsLaw.PoissonDepth
