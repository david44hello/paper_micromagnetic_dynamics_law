-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Asymptotic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : Spin μ}

def fit (α s F c b D P : ℝ) :=
  (α * s / F) * (2 * c * ((F - s * P) / (α * s)) + 2 * b * P - (c^2 + b^2) * D)

theorem fit_max (α s F D P : ℝ) (ha : 0 < α) (hs : 0 < s) (hf : 0 < F) (hd : 0 < D) :
    let c := (F - s * P) / (α * s) / D
    let b := P / D
    fit α s F c b D P = floorValue α s F D P := by
  have hb : s * P + α * s * ((F - s * P) / (α * s)) = F := by
    rw [mul_div_cancel₀ _ (mul_pos ha hs).ne']; ring
  rw [floor_identity _ _ _ _ _ _ ha hs hf hd hb]
  dsimp only [fit]
  field_simp
  ring

theorem fit_gap (x p : Field μ) (α s F speed c b : ℝ) (ha : 0 < α) (hs : 0 < s)
    (ht : q.Tangent x) (hb : s * ⟪q.turn x,p⟫ + α * s * (-⟪x,p⟫) = F) :
    speed - fit α s F c b (‖x‖ ^ 2) ⟪q.turn x,p⟫ =
      defect α s F speed (‖p‖ ^ 2) + (α*s/F) * ‖p + c • x - b • q.turn x‖ ^ 2 := by
  have he : (F - s * ⟪q.turn x,p⟫) / (α*s) = -⟪x,p⟫ := by
    apply (div_eq_iff (mul_pos ha hs).ne').2
    linarith
  rw [fit, he, defect, show p + c • x = p - (-c) • x by simp,
    norm_shift _ _ _ (q.orth x) (q.isometry x ht)]
  ring

lemma fit_limit {ι : Type*} {l : Filter ι}
    {d p : ι → ℝ} {D P : ℝ} (α s F c b : ℝ)
    (hx : Tendsto d l (𝓝 D)) (hp : Tendsto p l (𝓝 P)) :
    Tendsto (fun i => fit α s F c b (d i) (p i)) l (𝓝 (fit α s F c b D P)) := by
  unfold fit
  exact (((((hp.const_mul s).const_sub F).div_const (α*s)).const_mul (2*c)).add
    (hp.const_mul (2*b)) |>.sub (hx.const_mul (c^2+b^2))).const_mul _

/-- The first equality in the long-time law. The residual uses fixed
coefficients determined by the limiting stiffness and phase flux.
The same statement applies along a common subsequence. -/
theorem mobility_equality_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {Y : Type*} [MeasurableSpace Y] {ν : ι → Measure Y}
    (Q : ∀ i, Spin (ν i)) (x p : ∀ i, Field (ν i))
    (v δ : ι → ℝ) (α s F D P V : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hf : 0 < F) (hd : 0 < D)
    (ht : ∀ᶠ i in l, (Q i).Tangent (x i))
    (hb : ∀ᶠ i in l, s * ⟪(Q i).turn (x i), p i⟫ + α * s * (-⟪x i, p i⟫) = F)
    (hw : ∀ᶠ i in l, α * s * ‖p i‖ ^ 2 ≤ F * (v i - δ i))
    (hv : Tendsto v l (𝓝 V)) (he : Tendsto δ l (𝓝 0))
    (hx : Tendsto (fun i => ‖x i‖ ^ 2) l (𝓝 D))
    (hp : Tendsto (fun i => ⟪(Q i).turn (x i), p i⟫) l (𝓝 P)) :
    let c := (F - s * P) / (α * s) / D
    let b := P / D
    V = floorValue α s F D P ↔
      Tendsto (fun i => defect α s F (v i - δ i) (‖p i‖ ^ 2)) l (𝓝 0) ∧
      Tendsto (fun i => ‖p i + c • x i - b • (Q i).turn (x i)‖ ^ 2) l (𝓝 0) := by
  intro c b
  have hlim : Tendsto
      (fun i => fit α s F c b (‖x i‖ ^ 2) ⟪(Q i).turn (x i), p i⟫)
      l (𝓝 (floorValue α s F D P)) := by
    have hfit : fit α s F c b D P = floorValue α s F D P := fit_max _ _ _ _ _ ha hs hf hd
    rw [← hfit]
    exact fit_limit _ _ _ _ _ hx hp
  have heq := (hv.sub he).sub hlim
  rw [sub_zero] at heq
  rw [← sub_eq_zero]
  refine split_limit (k := α * s / F) (by positivity) ?_ ?_ (.of_forall fun _ => sq_nonneg _) heq
  · filter_upwards [ht, hb] with i hi hi'
    exact fit_gap _ _ _ _ _ _ _ _ ha hs hi hi'
  · filter_upwards [hw] with i hi
    rw [defect, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hf, mul_comm (v i - δ i)]
    exact hi

end MicromagneticDynamicsLaw
