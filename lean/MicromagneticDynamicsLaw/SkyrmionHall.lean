-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionDrive

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

/-- Rigid force balance with force divided by spin density. -/
def Force (D : Tensor) (α g : ℝ) (v f : Plane) : Prop :=
  α • D.act v - g • eps v = f

/-- Signed angles in the two oriented principal frames. -/
def firstAngle (v : Plane) : ℝ := Real.arctan (v.2 / v.1)

def secondAngle (w : Plane) : ℝ := Real.arctan (-w.1 / w.2)

def hallMean (v w : Plane) : ℝ :=
  Real.sqrt |Real.tan (firstAngle v) * Real.tan (secondAngle w)|

variable {D : Tensor} {α g f₁ f₂ : ℝ} {v w : Plane}

theorem Force.first (h : Force D α g v (f₁, 0)) (hα : 0 < α) (hD : D.Pos)
    (hd : D.xy = 0) (hf : f₁ ≠ 0) :
    v.1 ≠ 0 ∧ Real.tan (firstAngle v) = -g / (α * D.yy) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp [Tensor.act, eps, smul_eq_mul, hd] at hx hy
  have hp := hD.yy
  have hn : v.1 ≠ 0 := by
    intro hz
    have hz' : v.2 = 0 := by
      simp [hz, hα.ne', hp.ne'] at hy
      exact hy
    simp [hz, hz', hf.symm] at hx
  refine ⟨hn, ?_⟩
  rw [firstAngle, Real.tan_arctan, div_eq_div_iff hn (by positivity)]
  linarith

theorem Force.second (h : Force D α g w (0, f₂)) (hα : 0 < α) (hD : D.Pos)
    (hd : D.xy = 0) (hf : f₂ ≠ 0) :
    w.2 ≠ 0 ∧ Real.tan (secondAngle w) = -g / (α * D.xx) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp [Tensor.act, eps, smul_eq_mul, hd] at hx hy
  have hp := hD.1
  have hn : w.2 ≠ 0 := by
    intro hz
    have hz' : w.1 = 0 := by
      simp [hz, hα.ne', hp.ne'] at hx
      exact hx
    simp [hz, hz', hf.symm] at hy
  refine ⟨hn, ?_⟩
  rw [secondAngle, Real.tan_arctan, div_eq_div_iff hn (by positivity)]
  linarith

/-- Exact geometric mean for a common positive tensor and two nonzero axial forces. -/
theorem hall_identity (hα : 0 < α) (hD : D.Pos) (hd : D.xy = 0)
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hv : Force D α g v (f₁, 0)) (hw : Force D α g w (0, f₂)) :
    hallMean v w = |g| / (α * Real.sqrt D.det) := by
  have hx := hD.1
  have hy := hD.yy
  have hdet := hD.2
  have he : (-g / (α * D.yy)) * (-g / (α * D.xx)) = g^2 / (α^2 * D.det) := by
    rw [div_mul_div_comm]
    simp [Tensor.det, hd]
    ring
  rw [hallMean, (hv.first hα hD hd hf₁).2, (hw.second hα hD hd hf₂).2, he,
    abs_of_nonneg (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]

/-- The exact mean, BP ceiling and its equality criterion for charged rigid drives. -/
theorem Gram.PSD.hall {A : Gram} {Q h : ℝ} (hp : A.PSD)
    (hα : 0 < α) (hh : 0 < h) (hQ : Q ≠ 0) (hq : A.g = gyro Q h)
    (hd : A.D.xy = 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hv : Force A.D α A.g v (f₁, 0)) (hw : Force A.D α A.g w (0, f₂)) :
    hallMean v w = 4 * Real.pi * |Q| * h / (α * Real.sqrt A.D.det) ∧
    hallMean v w ≤ 1 / α ∧ (hallMean v w = 1 / α ↔ A.D.det = (gyro Q h)^2) := by
  have hg : A.g ≠ 0 := hq.symm ▸ gyro_ne hQ hh
  have hD := hp.pos hg
  have hdet := hD.2
  rw [hall_identity hα hD hd hf₁ hf₂ hv hw]
  refine ⟨by rw [hq, gyro_abs hh], ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hα, one_mul, mul_comm |A.g|]
    exact mul_le_mul_of_nonneg_left hp.bp_sqrt hα.le
  · rw [div_eq_div_iff (by positivity) hα.ne', one_mul, mul_comm |A.g|,
      mul_right_inj' hα.ne', ← hq]
    constructor
    · intro e
      rw [← Real.sq_sqrt hdet.le, ← e, sq_abs]
    · intro e
      rw [e, Real.sqrt_sq_eq_abs]

/-- The individual stiff-axis excess occurs exactly when the transverse
eigenvalue is smaller than the absolute gyro coefficient. -/
theorem Force.exceeds_iff (hv : Force D α g v (f₁, 0)) (hα : 0 < α) (hD : D.Pos)
    (hd : D.xy = 0) (hf : f₁ ≠ 0) :
    1 / α < |Real.tan (firstAngle v)| ↔ D.yy < |g| := by
  have hy := hD.yy
  rw [(hv.first hα hD hd hf).2, abs_div, abs_neg, abs_of_pos (mul_pos hα hy),
    div_lt_div_iff₀ hα (mul_pos hα hy), one_mul, mul_comm |g|, mul_lt_mul_iff_right₀ hα]

theorem Gram.PSD.isotropic {A : Gram} (hp : A.PSD) (hα : 0 < α) (hD : A.D.Pos)
    (hd : A.D.xy = 0) (hi : A.D.xx = A.D.yy) (hf : f₁ ≠ 0)
    (hv : Force A.D α A.g v (f₁, 0)) :
    |Real.tan (firstAngle v)| ≤ 1 / α := by
  rw [← not_lt, hv.exceeds_iff hα hD hd hf, not_lt]
  have he : A.D.det = A.D.yy^2 := by simp [Tensor.det, hd, hi, sq]
  simpa only [he, Real.sqrt_sq hD.yy.le] using hp.bp_sqrt

end MicromagneticDynamicsLaw.Skyrmion
