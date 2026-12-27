-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIRobin

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-- Vertical product ∫ f ∂z g along a column. -/
def column (a b : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ r in a..b, f r * deriv g r

variable {a b : ℝ} {f g v w : ℝ → ℝ}

theorem column_swap (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    column a b f g = f b * g b - f a * g a - column a b g f := by
  unfold column
  rw [hf.integral_mul_deriv_eq_deriv_mul hg]
  simp_rw [mul_comm (deriv f _) (g _)]

theorem column_deriv (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hw : AbsolutelyContinuousOnInterval w a b) :
    HasDerivAt (fun t => column a b (fun r => f r + t * v r) (fun r => g r + t * w r))
      (column a b v g + column a b f w) 0 := by
  have he (t : ℝ) :
      column a b (fun r => f r + t * v r) (fun r => g r + t * w r) =
      column a b f g + t * (column a b v g + column a b f w) + t ^ 2 * column a b v w := by
    have h₁ := hg.intervalIntegrable_deriv.continuousOn_mul hf.continuousOn
    have h₂ := hg.intervalIntegrable_deriv.continuousOn_mul hv.continuousOn
    have h₃ := hw.intervalIntegrable_deriv.continuousOn_mul hf.continuousOn
    have h₄ := hw.intervalIntegrable_deriv.continuousOn_mul hv.continuousOn
    unfold column
    rw [← intervalIntegral.integral_add h₂ h₃, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h₁ ((h₂.add h₃).const_mul t),
      ← intervalIntegral.integral_add (h₁.add ((h₂.add h₃).const_mul t)) (h₄.const_mul (t^2))]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_differentiableAt, hw.ae_differentiableAt] with r h₁ h₂ hr
    have hr' := Set.uIoc_subset_uIcc hr
    have hd : deriv (fun s => g s + t * w s) r = deriv g r + t * deriv w r :=
      ((h₁ hr').hasDerivAt.add ((h₂ hr').hasDerivAt.const_mul t)).deriv
    rw [hd]
    ring
  simp_rw [he]
  have hi := hasDerivAt_id' (0 : ℝ)
  refine ((((hi.mul_const (column a b v g + column a b f w)).const_add
    (column a b f g))).add ((hi.pow 2).mul_const (column a b v w))).congr_deriv ?_
  norm_num

/-- Bulk DMI restricted to the terms with vertical derivatives. -/
def columnTwist (a b Db : ℝ) (m : ℝ → Vec) : ℝ :=
  Db * (column a b (fun r => m r 1) (fun r => m r 0) -
        column a b (fun r => m r 0) (fun r => m r 1))

/-- Vertical first variation for absolutely continuous components.
The top contribution is v · (m × z) and the bottom contribution is
v · (m × (-z)). The interior variation has a factor of two. -/
theorem twist_boundary {m η : ℝ → Vec}
    (hm : ∀ i, AbsolutelyContinuousOnInterval (fun r => m r i) a b)
    (hv : ∀ i, AbsolutelyContinuousOnInterval (fun r => η r i) a b) (Db : ℝ) :
    HasDerivAt (fun t : ℝ => columnTwist a b Db (fun r => m r + t • η r))
      (Db * (2 * (column a b (fun r => η r 1) (fun r => m r 0) -
                   column a b (fun r => η r 0) (fun r => m r 1)) +
        ⟪η b, J (m b) z⟫ + ⟪η a, J (m a) (-z)⟫)) 0 := by
  refine (((column_deriv (hm 1) (hm 0) (hv 1) (hv 0)).sub
    (column_deriv (hm 0) (hm 1) (hv 0) (hv 1))).const_mul Db).congr_deriv ?_
  apply congrArg (fun c : ℝ => Db * c)
  rw [column_swap (hm 1) (hv 0), column_swap (hm 0) (hv 1), map_neg, inner_neg_right,
    dot, dot, J_apply, J_apply]
  simp [cross_apply, z]
  ring

end MicromagneticDynamicsLaw.DMI
