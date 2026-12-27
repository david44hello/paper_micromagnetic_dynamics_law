-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsFinite

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S ι : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {t : ι → ℝ} {M : ∀ i, Path ν (t i)} {l : Filter ι} {δ : ι → ℝ}
  {α s H X W V P R cap : ℝ}

/-- The hypotheses are eventual, so an arbitrary initial collection of
windows may be discarded. There is no assumption on convergence of
dissipation, torque, defect or either mean-square residual. -/
structure Means (M : ∀ i, Path ν (t i)) (l : Filter ι) (δ : ι → ℝ)
    (α s H X W V P : ℝ) : Prop where
  windows : ∀ᶠ i in l, Weak (M i) α s H (δ i)
  shift : Tendsto δ l (𝓝 0)
  phase : Tendsto (fun i => (M i).phase) l (𝓝 P)
  stiffness : Tendsto (fun i => (M i).stiffness) l (𝓝 X)
  width : Tendsto (fun i => (M i).width) l (𝓝 W)
  speed : Tendsto (fun i => (M i).speed) l (𝓝 V)

variable [l.NeBot] [IsFiniteMeasure ν]

theorem compatibility_limit (h : ∀ᶠ i in l, Geometry (M i))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W)) :
    let A := ν.real univ
    4 * A ^ 2 ≤ X * (A * W) ∧ 0 < X ∧ 0 < W := by
  intro A
  have hA : 0 < A := h.exists.choose_spec.area
  have hc : 4 * A ^ 2 ≤ X * (A * W) :=
    ge_of_tendsto (hx.mul (hw.const_mul A)) (h.mono fun _ hi => hi.compatibility)
  have hh := lt_of_lt_of_le (by positivity : 0 < 4 * A ^ 2) hc
  have hX := ge_of_tendsto hx (h.mono fun _ hi => hi.positive_pair.1.le)
  have hW := pos_of_mul_pos_right hh hX
  exact ⟨hc,pos_of_mul_pos_left hh hW.le,pos_of_mul_pos_right hW hA.le⟩

namespace Means
variable (h : Means M l δ α s H X W V P)
include h

omit [IsFiniteMeasure ν] in
theorem area : 0 < ν.real univ := h.windows.exists.choose_spec.area

theorem compatibility :
    4 * (ν.real univ) ^ 2 ≤ X * (ν.real univ * W) ∧ 0 < X ∧ 0 < W :=
  compatibility_limit (h.windows.mono fun _ hi => hi.toGeometry) h.stiffness h.width

theorem floor (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) :
    floorValue α s (2 * ν.real univ * H) X P ≤ V := by
  have hA := h.area
  exact floor_limit ha hs (by positivity) h.speed h.shift h.stiffness h.phase
    h.compatibility.2.1 (h.windows.mono fun _ hi => hi.floor ha hs hH)

/-- The weak U(1) law suffices on every branch of the envelope. -/
theorem capacity (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {τ : ι → ℝ} (hr : ∀ᶠ i in l, Rotation (M i) α s (τ i))
    (ht : Tendsto (fun i => τ i / (2 * ν.real univ * s)) l (𝓝 R))
    (hc : |R| ≤ cap) :
    V^2 + (V - R)^2 / α^2 ≤ H * W / (2*s) / α * V ∧
    0 ≤ V ∧ V ≤ envelope α (H * W / (2*s)) cap := by
  refine quadratic_limit ha h.speed ht h.shift ((h.width.const_mul H).div_const (2*s)) ?_ hc ?_
  · filter_upwards [h.windows] with i hi
    exact (div_pos (mul_pos hH hi.positive_pair.2) (by positivity)).le
  · filter_upwards [h.windows, hr] with i hi hi'
    exact hi.quadratic ha hs hi'

omit [IsFiniteMeasure ν] in
/-- The upper endpoint of the bracket does not require a torque limit. -/
theorem square (ha : 0 < α) (hs : 0 < s) :
    V ^ 2 ≤ ceilingSpeed α s H W * V := by
  have hu := le_of_tendsto_of_tendsto (h.speed.pow 2)
    (((h.width.const_mul H).div_const (2*α*s)).mul (h.speed.sub h.shift))
    (h.windows.mono fun _ hi => hi.square ha hs)
  rwa [sub_zero] at hu

omit [l.NeBot] in
/-- The profile coefficient may vary with the window. -/
theorem profile_limit {k : ι → ℝ} {K : ℝ} (hk : Tendsto k l (𝓝 K)) :
    Tendsto (fun i => profile (M i) (k i)) l
      (𝓝 (X - 4 * ν.real univ * K + K ^ 2 * (ν.real univ * W))) := by
  apply ((h.stiffness.sub (hk.const_mul (4 * ν.real univ))).add
    ((hk.pow 2).mul (h.width.const_mul (ν.real univ)))).congr'
  filter_upwards [h.windows] with i hi
  exact (hi.profile_expansion (k i)).symm

theorem profile_iff (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {k : ι → ℝ} (hk : Tendsto k l (𝓝 (2/W))) :
    floorSpeed α s H (ν.real univ) X = ceilingSpeed α s H W ↔
      Tendsto (fun i => profile (M i) (k i)) l (𝓝 0) := by
  obtain ⟨hX,hW⟩ := h.compatibility.2
  have hp := h.profile_limit hk
  rw [show X - 4 * ν.real univ * (2/W) + (2/W)^2 * (ν.real univ * W) =
    X - 4 * ν.real univ / W by field_simp; ring] at hp
  rw [speeds_eq_iff ha hs hH hX hW]
  exact ⟨fun he => he ▸ hp, fun hz => tendsto_nhds_unique hp hz⟩

end Means

namespace Means
variable (h : Means M l δ α s H X W V 0)
include h

theorem bracket (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) :
    floorSpeed α s H (ν.real univ) X ≤ V ∧ V ≤ ceilingSpeed α s H W := by
  have hA := h.area
  have hX := h.compatibility.2.1
  have hl := h.floor ha hs hH
  rw [floor_zero ha hs hH hA hX] at hl
  have hv := lt_of_lt_of_le (by unfold floorSpeed; positivity) hl
  have hu := h.square ha hs
  rw [sq] at hu
  exact ⟨hl, le_of_mul_le_mul_right hu hv⟩

/-- The coefficient in the motion residual can be the limiting floor,
or any converging estimate of it. No individual phase need vanish. -/
theorem motion_iff (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 (floorSpeed α s H (ν.real univ) X))) :
    V = floorSpeed α s H (ν.real univ) X ↔
      Tendsto (fun i => loss (M i) α s H (δ i)) l (𝓝 0) ∧
      Tendsto (fun i => motion (M i) (c i)) l (𝓝 0) := by
  let B := 2 * ν.real univ * H
  let C := floorSpeed α s H (ν.real univ) X
  have hA := h.area
  have hB : 0 < B := by unfold B; positivity
  have hX := h.compatibility.2.1
  have hfit : fit α s B C 0 X 0 = C := by
    have hm := fit_max α s B X 0 ha hs hB hX
    simp only [mul_zero, sub_zero, zero_div, div_div, B, floor_zero ha hs hH hA hX] at hm
    exact hm
  have hf : Tendsto (fun i => fit α s B (c i) 0 (M i).stiffness (M i).phase)
      l (𝓝 (fit α s B C 0 X 0)) := by
    simpa only [fit, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((((hc.const_mul 2).mul (((h.phase.const_mul s).const_sub B).div_const (α*s))).sub
      ((hc.pow 2).mul h.stiffness)).const_mul (α*s/B))
  rw [hfit] at hf
  have hg := (h.speed.sub h.shift).sub hf
  rw [sub_zero] at hg
  rw [← sub_eq_zero]
  refine split_limit (k := α*s/B) (by positivity) ?_
    (h.windows.mono fun _ hi => hi.loss_nonneg hH) ?_ hg
  · filter_upwards [h.windows] with i hi
    have he := fit_gap (M i).x (M i).p α s B ((M i).speed - δ i) (c i) 0 ha hs hi.dx hi.force
    rw [zero_smul, sub_zero] at he
    rw [motion_eq hi.positive]
    exact he
  · filter_upwards [h.windows] with i hi
    rw [motion_eq hi.positive]
    exact sq_nonneg _

end Means

end MicromagneticDynamicsLaw.Limits
