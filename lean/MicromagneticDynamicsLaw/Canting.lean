-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Fields

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Canting

open WithLp
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma cross_bound (n x : Vec) : ‖J n x‖ ≤ ‖n‖ * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq, dot_eq, J_apply, cross_dot_cross,
      ← dot_eq, ← dot_eq, ← dot_eq, ← dot_eq, real_inner_comm x n,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]
    nlinarith [sq_nonneg ⟪x, n⟫]


def density (n : X → Vec) (x p : Field μ) (r : X) : ℝ := ⟪J (n r) (x r), p r⟫

theorem triple_integral (n : X → Vec) (x p : Field μ) (B : ℝ)
    (hh : 0 ≤ B) (hm : AEStronglyMeasurable n μ) (hb : ∀ᵐ r ∂μ, ‖n r‖ ≤ B) :
    Integrable (density n x p) μ ∧ |∫ r, density n x p r ∂μ| ≤ B * ‖x‖ * ‖p‖ := by
  have hmeas := continuous_J.comp_aestronglyMeasurable (hm.prodMk (Lp.aestronglyMeasurable x))
  change AEStronglyMeasurable (fun r => J (n r) (x r)) μ at hmeas
  have hturn : MemLp (fun r => J (n r) (x r)) 2 μ := by
    refine ((Lp.memLp x).const_smul B).of_le hmeas ?_
    filter_upwards [hb] with r hr
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ((norm_nonneg _).trans hr)]
    exact (cross_bound _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  let v : Field μ := hturn.toLp _
  have he : density n x p =ᵐ[μ] fun r => ⟪v r, p r⟫ := by
    filter_upwards [hturn.coeFn_toLp] with r hr
    exact congrArg (fun y => ⟪y, p r⟫) hr.symm
  have hnorm : ‖v‖ ≤ B * ‖x‖ := by
    rw [← Real.norm_of_nonneg hh, ← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hturn.coeFn_toLp, Lp.coeFn_smul B x, hb] with r hv hs hr
    change ‖hturn.toLp _ r‖ ≤ _
    rw [hv, hs, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hh]
    exact (cross_bound _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) v p).congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← L2.inner_def]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

lemma J_sum (a b x : Vec) : J (a + b) x = J a x + J b x := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  exact congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => L (ofLp x))
    (map_add crossProduct (ofLp a) (ofLp b))

lemma J_neg (a x : Vec) : J (-a) x = -J a x := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  exact congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => L (ofLp x))
    (map_neg crossProduct (ofLp a))

lemma sum_identity (n c x y p v : Vec) :
    ⟪J (n+c) (x+y), p+v⟫ + ⟪J (-n+c) (-x+y), -p+v⟫ =
      2 * (⟪J c x, p⟫ + ⟪J n y, p⟫ + ⟪J n x, v⟫ + ⟪J c y, v⟫) := by
  simp only [J_sum, J_neg, map_add, map_neg, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right]
  ring

/-- Theorem 1.5(b). n and c are the half difference and half sum.
The constant B may be any essential bound for the canting field. -/
theorem canting_estimate (n c : X → Vec) (x y p v : Field μ)
    (hn : AEStronglyMeasurable n μ) (hc : AEStronglyMeasurable c μ)
    (hplus : ∀ᵐ r ∂μ, ‖n r + c r‖ = 1) (hminus : ∀ᵐ r ∂μ, ‖-n r + c r‖ = 1)
    (B : ℝ) (hb : 0 ≤ B) (hcB : ∀ᵐ r ∂μ, ‖c r‖ ≤ B) :
    let P₁ := ∫ r, density (n+c) (x+y) (p+v) r ∂μ
    let P₂ := ∫ r, density (-n+c) (-x+y) (-p+v) r ∂μ
    P₁ + P₂ = 2 * ∫ r, (density c x p r + density n y p r +
      density n x v r + density c y v r) ∂μ ∧
    |P₁ + P₂| ≤ 2 * (B * ‖x‖ * ‖p‖ + ‖y‖ * ‖p‖ + ‖x‖ * ‖v‖ + B * ‖y‖ * ‖v‖) := by
  dsimp only
  have hn1 : ∀ᵐ r ∂μ, ‖n r‖ ≤ 1 := by
    filter_upwards [hplus, hminus] with r h1 h2
    have h := norm_sub_le (n r + c r) (-n r + c r)
    rw [h1, h2, show n r + c r - (-n r + c r) = n r + n r by abel,
      ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    linarith
  have hp := (triple_integral (n+c) (x+y) (p+v) 1 zero_le_one (hn.add hc)
    (hplus.mono fun _ h => h.le)).1
  have hm := (triple_integral (-n+c) (-x+y) (-p+v) 1 zero_le_one (hn.neg.add hc)
    (hminus.mono fun _ h => h.le)).1
  rw [← integral_add hp hm]
  have he : (fun r => density (n+c) (x+y) (p+v) r + density (-n+c) (-x+y) (-p+v) r)
      =ᵐ[μ] fun r => 2 * (density c x p r + density n y p r +
        density n x v r + density c y v r) := by
    filter_upwards [Lp.coeFn_add x y, Lp.coeFn_add p v, Lp.coeFn_add (-x) y,
      Lp.coeFn_add (-p) v, Lp.coeFn_neg x, Lp.coeFn_neg p] with r hx ht hx' ht' hn' hp'
    simp only [density, hx, ht, hx', ht', Pi.add_apply, hn', hp', Pi.neg_apply, sum_identity]
  rw [integral_congr_ae he, integral_const_mul]
  refine ⟨rfl, ?_⟩
  obtain ⟨ha, ha'⟩ := triple_integral c x p B hb hc hcB
  obtain ⟨hd, hd'⟩ := triple_integral n y p 1 zero_le_one hn hn1
  obtain ⟨he, he'⟩ := triple_integral n x v 1 zero_le_one hn hn1
  obtain ⟨hf, hf'⟩ := triple_integral c y v B hb hc hcB
  have had : Integrable (fun r => density c x p r + density n y p r) μ := ha.add hd
  have hade : Integrable (fun r => density c x p r + density n y p r + density n x v r) μ := had.add he
  rw [integral_add hade hf, integral_add had he, integral_add ha hd,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [one_mul] at hd' he'
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ hf')) (by norm_num)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha' hd')) he')

end MicromagneticDynamicsLaw.Canting
