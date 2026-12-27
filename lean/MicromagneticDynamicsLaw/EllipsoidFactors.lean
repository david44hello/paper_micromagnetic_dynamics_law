-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidField

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

open Set

/-- One factor of abc divided by the product of the three square roots. -/
def axisScale (d s : ℝ) : ℝ := d / √(s + d ^ 2)

def weight (a b c s : ℝ) : ℝ := axisScale a s * axisScale b s * axisScale c s

/-- Standard ellipsoidal demagnetizing-factor integrand for the axis of length d. -/
def kernel (a b c d s : ℝ) : ℝ := weight a b c s / (2 * (s + d ^ 2))

def factor (a b c d : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), kernel a b c d s

def factors (a b c : ℝ) : Demag :=
  ⟨factor a b c a, factor a b c b, factor a b c c⟩

variable {a b c d s : ℝ}

theorem kernel_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : ℝ) (hs : 0 < s) :
    0 < kernel a b c d s := by
  unfold kernel weight axisScale
  positivity

theorem axisScale_derivative (hd : 0 < d) (hs : 0 ≤ s) :
    HasDerivAt (axisScale d) (-axisScale d s / (2 * (s + d ^ 2))) s := by
  have hp : 0 < s + d ^ 2 := by positivity
  have hh : HasDerivAt (fun x : ℝ => x + d ^ 2) 1 s :=
    (hasDerivAt_id' s).add_const _
  have hr := hh.sqrt hp.ne'
  have hq := (hasDerivAt_const s d).div hr (Real.sqrt_pos.mpr hp).ne'
  convert hq using 1
  · rfl
  rw [Real.sq_sqrt hp.le]
  simp only [axisScale, div_eq_mul_inv, mul_inv]
  ring

def kernelSum (a b c s : ℝ) : ℝ :=
  kernel a b c a s + kernel a b c b s + kernel a b c c s

/-- The negative derivative of the common weight gives the trace density. -/
theorem weight_derivative (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 ≤ s) :
    HasDerivAt (fun x => -weight a b c x) (kernelSum a b c s) s := by
  have hh := (((axisScale_derivative ha hs).mul (axisScale_derivative hb hs)).mul
    (axisScale_derivative hc hs)).neg
  convert hh using 1
  · rfl
  simp only [kernelSum, kernel, weight, Pi.mul_apply]
  ring

theorem weight_limit (a b c : ℝ) : Tendsto (fun s => -weight a b c s) atTop (𝓝 0) := by
  have h (d : ℝ) : Tendsto (axisScale d) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => x + d ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun x => le_add_of_nonneg_right (sq_nonneg d)) tendsto_id
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hh)
  simpa only [weight, zero_mul, neg_zero] using (((h a).mul (h b)).mul (h c)).neg

theorem kernelSum_nonneg (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (s : ℝ)
    (hs : s ∈ Ioi (0 : ℝ)) : 0 ≤ kernelSum a b c s :=
  (add_pos (add_pos (kernel_pos ha hb hc a hs) (kernel_pos ha hb hc b hs))
    (kernel_pos ha hb hc c hs)).le

theorem kernelSum_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (kernelSum a b c) (Ioi (0 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hs => weight_derivative ha hb hc hs)
    (kernelSum_nonneg ha hb hc) (weight_limit a b c)

theorem integral_kernelSum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), kernelSum a b c s = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ hs => weight_derivative ha hb hc hs)
    (kernelSum_nonneg ha hb hc) (weight_limit a b c)]
  simp [weight, axisScale, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Real.sqrt_sq hc.le,
    ha.ne', hb.ne', hc.ne']

theorem kernel_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : d = a ∨ d = b ∨ d = c) :
    IntegrableOn (kernel a b c d) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (kernelSum_integrable ha hb hc) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold kernel weight axisScale
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos ha hb hc d hs)]
    have h₁ := kernel_pos ha hb hc a hs
    have h₂ := kernel_pos ha hb hc b hs
    have h₃ := kernel_pos ha hb hc c hs
    unfold kernelSum
    rcases hd with rfl | rfl | rfl <;> linarith

/-- The semiaxis integrals give a tensor of trace one. -/
theorem factors_trace (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (factors a b c).Nx + (factors a b c).Ny + (factors a b c).Nz = 1 := by
  have h₁ := kernel_integrable ha hb hc (d := a) (by simp)
  have h₂ := kernel_integrable ha hb hc (d := b) (by simp)
  have h₃ := kernel_integrable ha hb hc (d := c) (by simp)
  dsimp only [factors, factor]
  have h₁₂ : IntegrableOn (fun s => kernel a b c a s + kernel a b c b s) (Ioi (0 : ℝ)) :=
    h₁.add h₂
  rw [← integral_add h₁ h₂, ← integral_add h₁₂ h₃]
  exact integral_kernelSum ha hb hc

private theorem integral_pos_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hp : ∀ s, 0 < s → 0 < f s) : 0 < ∫ s in Ioi (0 : ℝ), f s := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (hp s hs).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae h hf, inter_eq_self_of_subset_right]
  · exact isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩
  · exact fun s hs => (hp s hs).ne'

theorem factor_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : d = a ∨ d = b ∨ d = c) : 0 < factor a b c d :=
  integral_pos_Ioi (kernel_integrable ha hb hc hd) (fun _ => kernel_pos ha hb hc d)

/-- A longer x semiaxis gives a strictly smaller x demagnetizing factor. -/
theorem factors_gap (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : b < a) :
    (factors a b c).Nx < (factors a b c).Ny := by
  have h₁ := kernel_integrable ha hb hc (d := a) (by simp)
  have h₂ := kernel_integrable ha hb hc (d := b) (by simp)
  dsimp only [factors, factor]
  rw [← sub_pos, ← integral_sub h₂ h₁]
  apply integral_pos_Ioi (h₂.sub h₁)
  intro s hs
  apply sub_pos.mpr
  have hw : 0 < weight a b c s := by unfold weight axisScale; positivity
  exact div_lt_div_of_pos_left hw (by positivity)
    (mul_lt_mul_of_pos_left (add_lt_add_right ((sq_lt_sq₀ hb.le ha.le).mpr hab) s) (by norm_num))

end MicromagneticDynamicsLaw.Ellipsoid
