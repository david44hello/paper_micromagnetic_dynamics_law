-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsWindow

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}

def floorSpeed (α s H A X : ℝ) := (2 * A * H) / (α * s * X)
def ceilingSpeed (α s H W : ℝ) := H * W / (2 * α * s)

lemma ceiling_eq (α s H W : ℝ) :
    ceilingSpeed α s H W = H * W / (2 * s) / α := by unfold ceilingSpeed; ring

lemma floor_zero {A X : ℝ} (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hA : 0 < A) (hX : 0 < X) :
    floorValue α s (2 * A * H) X 0 = floorSpeed α s H A X := by
  have hf : 0 < 2 * A * H := by positivity
  rw [floor_identity α s _ X (2 * A * H / (α * s)) 0 ha hs hf hX
    (by rw [mul_zero, zero_add, mul_div_cancel₀ _ (mul_pos ha hs).ne'])]
  unfold floorSpeed
  field_simp
  ring

lemma speeds_eq_iff {A X W : ℝ} (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hX : 0 < X) (hW : 0 < W) :
    floorSpeed α s H A X = ceilingSpeed α s H W ↔ X - 4*A/W = 0 := by
  rw [floorSpeed, ceilingSpeed, sub_eq_zero]
  field_simp
  constructor <;> intro h <;> linarith

/-- Finite quadratic law with a possibly nonzero weak defect. -/
theorem Weak.quadratic (h : Weak m α s H δ) (ha : 0 < α) (hs : 0 < s)
    (hr : Rotation m α s τ) :
    m.speed ^ 2 + (m.speed - τ / (2*m.Sarea*s)) ^ 2 / α ^ 2 ≤
      H * m.width / (2*s) / α * (m.speed - δ) :=
  m.axis.quadratic _ _ _ _ _ _ _ ha hs h.area hr h.energy

theorem Weak.square (h : Weak m α s H δ) (ha : 0 < α) (hs : 0 < s) :
    m.speed ^ 2 ≤ ceilingSpeed α s H m.width * (m.speed - δ) := by
  let τ := 2 * m.Sarea * s * m.speed - α * s * ⟪m.axis.rot, m.p⟫
  have hr : Rotation m α s τ := (sub_add_cancel _ _).symm
  rw [ceiling_eq]
  exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (h.quadratic ha hs hr)

variable [IsFiniteMeasure ν]

/-- The admissible set of speeds is nonempty because it contains the
actual weak speed. Its greatest element is the exact piecewise root. -/
theorem Weak.upper (h : Weak m α s H δ) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hr : Rotation m α s τ) {cap : ℝ} (hc : |τ / (2*m.Sarea*s)| ≤ cap) :
    let b := H * m.width / (2*s)
    m.speed ≤ FiniteRoot.upper α b cap δ ∧
      IsGreatest (FiniteRoot.allowed α b cap δ) (FiniteRoot.upper α b cap δ) := by
  intro b
  have hq := h.quadratic ha hs hr
  have hb : 0 < b := div_pos (mul_pos hH h.positive_pair.2) (by positivity)
  have hi : m.speed ∈ FiniteRoot.allowed α b cap δ := by
    refine ⟨_, hc, ?_⟩
    change _ ≤ b / α * _ at hq
    have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg α)
    rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'), ← mul_assoc (α ^ 2) (b / α),
      show α ^ 2 * (b / α) = α * b by field_simp] at hmul
    exact hmul
  have hh := FiniteRoot.attained_upper _ _ _ _ ha hb ((abs_nonneg _).trans hc) ⟨_, hi⟩
  exact ⟨hh.2 hi,hh⟩

theorem Weak.floor (h : Weak m α s H δ) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) :
    floorValue α s (m.load H) m.stiffness m.phase ≤ m.speed - δ := by
  have hx : m.x ≠ 0 := by
    intro hz
    have := h.positive_pair.1
    simp [Path.stiffness, hz] at this
  exact (mobility m.x m.p _ _ _ _ ha hs (h.load_pos hH) hx h.dx h.force h.energy).1

/-- Both bounds at zero phase and zero energy change. -/
theorem Weak.bracket (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hp : m.phase = 0) :
    floorSpeed α s H m.Sarea m.stiffness ≤ m.speed ∧
    m.speed ≤ ceilingSpeed α s H m.width := by
  have hl := h.floor ha hs hH
  rw [hp, Path.load, floor_zero ha hs hH h.area h.positive_pair.1, sub_zero] at hl
  have hv := lt_of_lt_of_le (show 0 < floorSpeed α s H m.Sarea m.stiffness by
    have := h.area
    have := h.positive_pair.1
    unfold floorSpeed
    positivity) hl
  have hq := h.square ha hs
  rw [sub_zero, sq] at hq
  exact ⟨hl, le_of_mul_le_mul_right hq hv⟩


lemma speed_ratio {V A X W : ℝ} (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hA : 0 < A) (hX : 0 < X) (hW : 0 < W)
    (hc : 4 * A ^ 2 ≤ X * (A * W)) (hv : V = floorSpeed α s H A X) :
    V / (H * W / (2*s) / α) = 4 * A / (X * W) ∧ 4 * A / (X * W) ≤ 1 := by
  constructor
  · rw [hv, floorSpeed]
    field_simp
    norm_num
  · rw [div_le_iff₀ (by positivity), one_mul]
    apply le_of_mul_le_mul_left _ hA
    linarith only [hc]

/-- Translation alone fixes the speed, vanishing phase flux and the
ratio in Theorem 1.2(a), even before imposing a zero energy shift. -/
theorem Weak.rigid (h : Weak m α s H δ) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {c : ℝ} (ht : m.p = (-c) • m.x) :
    m.speed = c ∧ m.phase = 0 ∧ m.speed = floorSpeed α s H m.Sarea m.stiffness ∧
    m.speed / (H * m.width / (2*s) / α) = 4 * m.Sarea / (m.stiffness * m.width) ∧
    4 * m.Sarea / (m.stiffness * m.width) ≤ 1 := by
  have hS := h.area
  have hv : m.speed = c := by
    rw [Path.speed, Axis.velocity, ht, real_inner_smul_right, h.jump]
    field_simp
  have hp : m.phase = 0 := by
    rw [Path.phase, ht, real_inner_smul_right, real_inner_comm, m.q.orth, mul_zero]
  obtain ⟨hX,hW⟩ := h.positive_pair
  have hl : m.speed = floorSpeed α s H m.Sarea m.stiffness := by
    have hf := h.force
    rw [hp, Path.correlation, ht, real_inner_smul_right, real_inner_self_eq_norm_sq] at hf
    rw [hv, floorSpeed, eq_div_iff (by positivity)]
    change c * (α * s * ‖m.x‖ ^ 2) = m.load H
    linarith only [hf]
  exact ⟨hv,hp,hl,speed_ratio ha hs hH hS hX hW h.compatibility hl⟩

/-- A longitudinal first-order profile equation fixes its own scale. -/
theorem Geometry.scale (g : Geometry m) {k : ℝ} (hx : m.x = (-k) • m.axis.axial) :
    k = 2 / m.width := by
  have hj := g.jump
  rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq, m.axis.axial_norm,
    ← m.axis.width_formula m.Sarea g.area] at hj
  rw [eq_div_iff g.positive_pair.2.ne']
  apply mul_left_cancel₀ g.area.ne'
  unfold Path.width
  linarith only [hj]

/-- The gap above the aligned floor splits into two nonnegative terms. -/
theorem Weak.aligned_gap (h : Weak m α s H δ) (ha : 0 < α) (hs : 0 < s)
    (hH : 0 < H) (hp : m.phase = 0) :
    let c := floorSpeed α s H m.Sarea m.stiffness
    m.speed - δ - c = loss m α s H δ + (α*s/m.load H) * motion m c := by
  intro c
  have he := fit_gap m.x m.p α s (m.load H) (m.speed - δ) c 0 ha hs h.dx h.force
  have hf : fit α s (m.load H) c 0 m.stiffness 0 = c := by
    have hmax := fit_max α s (m.load H) m.stiffness 0 ha hs (h.load_pos hH) h.positive_pair.1
    simp only [mul_zero, sub_zero, zero_div, div_div, Path.load,
      floor_zero ha hs hH h.area h.positive_pair.1] at hmax
    exact hmax
  change m.speed - δ - fit α s (m.load H) c 0 m.stiffness m.phase = _ at he
  rw [hp, hf, zero_smul, sub_zero] at he
  rw [motion_eq h.positive]
  exact he

/-- Joint equality for weak solutions. A zero defect follows from
equality and is also forced by the two field equations at zero shift. -/
theorem Weak.finite_iff (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hp : m.phase = 0) :
    let c := floorSpeed α s H m.Sarea m.stiffness
    (m.speed = c ∧ m.speed = ceilingSpeed α s H m.width) ↔
      loss m α s H 0 = 0 ∧ m.p = (-c) • m.x ∧ m.x = (-(2 / m.width)) • m.axis.axial := by
  intro c
  have hgap := h.aligned_gap ha hs hH hp
  dsimp only at hgap
  rw [sub_zero, motion_eq h.positive] at hgap
  have hk : 0 < α*s/m.load H := div_pos (mul_pos ha hs) (h.load_pos hH)
  have hv : m.speed = c ↔ loss m α s H 0 = 0 ∧ m.p = (-c) • m.x := by
    rw [← sub_eq_zero, hgap, add_eq_zero_iff_of_nonneg (h.loss_nonneg hH)
      (mul_nonneg hk.le (sq_nonneg _)), mul_eq_zero, or_iff_right hk.ne',
      sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg, neg_smul]
  have hw : c = ceilingSpeed α s H m.width ↔ m.x = (-(2 / m.width)) • m.axis.axial := by
    rw [speeds_eq_iff ha hs hH h.positive_pair.1 h.positive_pair.2, ← h.profile_min,
      profile_eq h.positive, sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg, neg_smul]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(hv.mp a).1, (hv.mp a).2, hw.mp (a.symm.trans b)⟩
  · rintro ⟨d,p,x⟩
    have eq := hv.mpr ⟨d,p⟩
    exact ⟨eq, eq.trans (hw.mpr x)⟩

theorem Weak.of_residuals (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {c k : ℝ} (ht : m.p = (-c) • m.x) (hx : m.x = (-k) • m.axis.axial) :
    m.speed = c ∧ k = 2/m.width ∧ m.phase = 0 ∧ loss m α s H 0 = 0 ∧
    m.speed = floorSpeed α s H m.Sarea m.stiffness ∧
    m.speed = ceilingSpeed α s H m.width := by
  obtain ⟨hv,hp,hl,_⟩ := h.rigid ha hs hH ht
  have hk := h.scale hx
  rw [hk] at hx
  have hq := h.profile_min
  rw [profile_eq h.positive, hx, neg_smul, neg_add_cancel, norm_zero, zero_pow (by decide)] at hq
  have hu := hl.trans ((speeds_eq_iff ha hs hH h.positive_pair.1 h.positive_pair.2).mpr hq.symm)
  exact ⟨hv,hk,hp,((h.finite_iff ha hs hH hp).mp ⟨hl,hu⟩).1,hl,hu⟩

end MicromagneticDynamicsLaw.Limits
