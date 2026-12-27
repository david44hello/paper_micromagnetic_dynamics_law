-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionHall
public import MicromagneticDynamicsLaw.SkyrmionLimit

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open Filter Topology

/-- A bounded real dipole component has vanishing mean change. -/
theorem dipole_rate {M : ℝ → ℝ} {B : ℝ} (hb : ∀ r, 0 ≤ r → |M r| ≤ B) :
    Tendsto (fun r ↦ (M r - M 0) / r) atTop (𝓝 0) := by
  apply tendsto_bdd_div_atTop_nhds_zero (b := -B - M 0) (B := B - M 0) _ _ tendsto_id
  · exact (eventually_ge_atTop 0).mono fun r hr ↦ sub_le_sub (abs_le.mp (hb r hr)).1 le_rfl
  · exact (eventually_ge_atTop 0).mono fun r hr ↦ sub_le_sub (abs_le.mp (hb r hr)).2 le_rfl

namespace Gram

variable {W : ℝ → Gram} {M : ℝ → Plane} {E : ℝ → ℝ} {u : Plane} {α s : ℝ}

/-- Window form of the integrated first-moment identity on the plane.
No periodic-cell dipole is used. -/
def MomentLaw (W : ℝ → Gram) (M : ℝ → Plane) : Prop :=
  ∀ r, 0 < r → (W r).P =
    (-(4 * Real.pi) * ((M r).2 - (M 0).2) / r, 4 * Real.pi * ((M r).1 - (M 0).1) / r)

theorem MomentLaw.flux_zero (hm : MomentLaw W M)
    (hb : ∃ B : ℝ, ∀ r, 0 ≤ r → ‖M r‖ ≤ B) :
    Tendsto (fun r ↦ (W r).P) atTop (𝓝 (0 : Plane)) := by
  obtain ⟨B, hB⟩ := hb
  have hx := dipole_rate (M := fun r ↦ (M r).1) (B := B) (fun r hr ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (M r)).trans (hB r hr))
  have hy := dipole_rate (M := fun r ↦ (M r).2) (B := B) (fun r hr ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (M r)).trans (hB r hr))
  have ht := (hy.const_mul (-(4 * Real.pi))).prodMk_nhds (hx.const_mul (4 * Real.pi))
  simp only [mul_zero, ← mul_div_assoc] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ (hm r hr).symm)

/-- The neutral dissipation limit follows directly from power, with no prior
assumption that the mean dissipation converges. -/
theorem Windows.neutral (hw : Windows W E α s u) (hs : 0 < s) (hα : 0 < α)
    (hm : MomentLaw W M) (hb : ∃ B : ℝ, ∀ r, 0 ≤ r → ‖M r‖ ≤ B)
    (he : Tendsto (fun r ↦ (E r - E 0) / r) atTop (𝓝 0)) :
    Tendsto (fun r ↦ (W r).P) atTop (𝓝 (0 : Plane)) ∧
    Tendsto (fun r ↦ (W r).Dt) atTop (𝓝 0) := by
  have hp := hm.flux_zero hb
  refine ⟨hp, ?_⟩
  have hu := (hp.fst_nhds.const_mul u.1).add (hp.snd_nhds.const_mul u.2)
  have ht := ((he.neg.div_const s).sub hu).div_const α
  simp only [neg_zero, zero_div, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hw' := hw.power r hr
  unfold dot at hw'
  rw [div_eq_iff hα.ne', sub_eq_iff_eq_add, div_eq_iff hs.ne']
  linarith

end Gram

variable {D : Tensor} {α f₁ f₂ : ℝ} {v w f : Plane}

theorem neutral_angles (hD : D.Pos) (hd : D.xy = 0) (hα : 0 < α)
    (hv : Force D α 0 v (f₁, 0)) (hw : Force D α 0 w (0, f₂)) :
    firstAngle v = 0 ∧ secondAngle w = 0 := by
  have hx := congrArg Prod.fst hw
  have hy := congrArg Prod.snd hv
  simp [Tensor.act, hd, hα.ne', hD.1.ne', hD.yy.ne', smul_eq_mul] at hx hy
  simp [firstAngle, secondAngle, hx, hy]

/-- With zero gyro coefficient the drift is determined purely by the applied
force and inverse dissipation tensor. A nonaxial drive need not be parallel to it. -/
theorem neutral_drift (hD : D.Pos) (hd : D.xy = 0) (hα : 0 < α)
    (hv : Force D α 0 v f) :
    v = (f.1 / (α * D.xx), f.2 / (α * D.yy)) ∧
    (cross f v ≠ 0 ↔ D.xx ≠ D.yy ∧ f.1 ≠ 0 ∧ f.2 ≠ 0) := by
  have hx := congrArg Prod.fst hv
  have hy := congrArg Prod.snd hv
  simp [Tensor.act, hd, smul_eq_mul] at hx hy
  have hp := hD.1
  have hq := hD.yy
  have he : v = (f.1 / (α * D.xx), f.2 / (α * D.yy)) := by
    ext <;> simp <;> field_simp <;> linarith
  refine ⟨he, ?_⟩
  have hc : cross f v = (D.xx - D.yy) * f.1 * f.2 / (α * D.xx * D.yy) := by
    rw [he]
    simp only [cross]
    field_simp
  rw [hc, div_ne_zero_iff, and_iff_left (by positivity : α * D.xx * D.yy ≠ 0),
    mul_ne_zero_iff, mul_ne_zero_iff, sub_ne_zero, and_assoc]

end MicromagneticDynamicsLaw.Skyrmion
