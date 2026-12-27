-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionTangent

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrate the nine independent entries of the Gram matrix. -/
def Gram.integrated (μ : Measure Ω) (A : Ω → Gram) : Gram :=
  ⟨⟨∫ x, (A x).D.xx ∂μ, ∫ x, (A x).D.xy ∂μ, ∫ x, (A x).D.yy ∂μ⟩,
    ∫ x, (A x).g ∂μ,
    (∫ x, (A x).C.1 ∂μ, ∫ x, (A x).C.2 ∂μ),
    (∫ x, (A x).P.1 ∂μ, ∫ x, (A x).P.2 ∂μ),
    ∫ x, (A x).Dt ∂μ⟩

namespace Frame

variable {μ : Measure Ω} {F : Ω → Frame H} {T : Ω → H}

/-- Square integrability of the spatial derivatives, their rotations and the time derivative. -/
structure Square (μ : Measure Ω) (F : Ω → Frame H) (T : Ω → H) : Prop where
  X : MemLp (fun x ↦ (F x).X) 2 μ
  Y : MemLp (fun x ↦ (F x).Y) 2 μ
  JX : MemLp (fun x ↦ (F x).JX) 2 μ
  JY : MemLp (fun x ↦ (F x).JY) 2 μ
  time : MemLp T 2 μ

private theorem inner_lift {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, ⟪f x, g x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Spatial or space-time L² frame with the original pointwise quarter turns. -/
def Square.lift (h : Square μ F T) : Frame (Lp H 2 μ) where
  X := h.X.toLp _
  Y := h.Y.toLp _
  JX := h.JX.toLp _
  JY := h.JY.toLp _
  isoXX := by simp only [inner_lift, isoXX]
  isoXY := by simp only [inner_lift, isoXY]
  isoYY := by simp only [inner_lift, isoYY]
  skewX := by simp only [inner_lift, skewX, integral_zero]
  skewY := by simp only [inner_lift, skewY, integral_zero]
  skewXY := by simp only [inner_lift, skewXY, integral_neg]

/-- Entrywise integral = Hilbert Gram matrix, including the signed C and P. -/
theorem Square.integrated (h : Square μ F T) :
    Gram.integrated μ (fun x ↦ (F x).gram (T x)) = h.lift.gram (h.time.toLp T) := by
  simp only [Gram.integrated, gram, lift, D, g, inner_lift, integral_neg]

theorem Square.psd (h : Square μ F T) :
    (Gram.integrated μ (fun x ↦ (F x).gram (T x))).PSD := by
  rw [h.integrated]
  exact h.lift.psd _

theorem Square.rigid_ae (h : Square μ F T) (v : Plane) :
    ⇑(h.lift.rigid v) =ᵐ[μ] fun x ↦ (F x).rigid v := by
  unfold Frame.rigid Square.lift
  filter_upwards [Lp.coeFn_neg (v.1 • h.X.toLp _ + v.2 • h.Y.toLp _),
    Lp.coeFn_add (v.1 • h.X.toLp _) (v.2 • h.Y.toLp _),
    Lp.coeFn_smul v.1 (h.X.toLp _), Lp.coeFn_smul v.2 (h.Y.toLp _),
    h.X.coeFn_toLp, h.Y.coeFn_toLp] with x hn ha hs hr hx hy
  simp only [hn, Pi.neg_apply, ha, Pi.add_apply, hs, hr, Pi.smul_apply, hx, hy]

/-- Constant-velocity rigid translation on a whole space-time window. -/
theorem Square.rigid (h : Square μ F T) (v : Plane)
    (hr : ∀ᵐ x ∂μ, T x = (F x).rigid v) :
    h.time.toLp T = h.lift.rigid v := by
  apply Lp.ext
  filter_upwards [h.time.coeFn_toLp, hr, h.rigid_ae v] with x ht hx hv
  exact ht.trans (hx.trans hv.symm)

end Frame

/-- Normalized Lebesgue measure on a positive time window. -/
def timeMeasure (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal r⁻¹ • volume.restrict (Set.Ioc 0 r)

theorem time_average (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ t, f t ∂timeMeasure r) = (∫ t in Set.Ioc 0 r, f t) / r := by
  rw [timeMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

def Gram.cesaro (A : ℝ → Gram) (r : ℝ) : Gram := Gram.integrated (timeMeasure r) A

theorem Frame.Square.normalized {F : ℝ → Frame H} {T : ℝ → H} {r : ℝ}
    (h : Frame.Square (volume.restrict (Set.Ioc 0 r)) F T) :
    Frame.Square (timeMeasure r) F T :=
  ⟨h.X.smul_measure ENNReal.ofReal_ne_top, h.Y.smul_measure ENNReal.ofReal_ne_top,
    h.JX.smul_measure ENNReal.ofReal_ne_top, h.JY.smul_measure ENNReal.ofReal_ne_top,
    h.time.smul_measure ENNReal.ofReal_ne_top⟩

theorem Frame.Square.cesaro_psd {F : ℝ → Frame H} {T : ℝ → H} {r : ℝ}
    (h : Frame.Square (volume.restrict (Set.Ioc 0 r)) F T) :
    (Gram.cesaro (fun t ↦ (F t).gram (T t)) r).PSD := h.normalized.psd

end MicromagneticDynamicsLaw.Skyrmion
