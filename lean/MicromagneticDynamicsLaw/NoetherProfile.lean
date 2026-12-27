-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherVariation

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Construct the affine chart and its L² radial correction from a
reference profile constant outside a bounded interval. -/

open Set
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]

def ez : Spin := EuclideanSpace.single 2 1

def pole (x : ℝ) : Spin := if x ≤ 0 then ez else -ez

@[simp] theorem ez_norm : ‖ez‖ = 1 := by simp [ez, EuclideanSpace.single]
@[simp] theorem pole_norm (x : ℝ) : ‖pole x‖ = 1 := by simp [pole]; split <;> simp
@[simp] theorem pole_x (x : ℝ) : pole x 0 = 0 := by
  unfold pole
  split <;> simp [ez, EuclideanSpace.single]

@[simp] theorem pole_y (x : ℝ) : pole x 1 = 0 := by
  unfold pole
  split <;> simp [ez, EuclideanSpace.single]

theorem pole_meas : Measurable pole :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem strip_mem {f : ℝ × S → Spin} (hf : AEStronglyMeasurable f (cyl ν))
    (L : ℝ) (hb : ∀ p, ‖f p‖ ≤ 2) (hs : ∀ p, L < |p.1| → f p = 0) (q : ℝ≥0∞) :
    MemLp f q (cyl ν) := by
  let B : Set (ℝ × S) := Icc (-L) L ×ˢ univ
  have hm : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  have hn : cyl ν B ≠ ∞ := by
    unfold cyl B
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_Icc_lt_top.ne) (measure_ne_top ν _)
  refine (memLp_indicator_const q hm.nullMeasurableSet (2 : ℝ) (.inr hn)).of_le hf ?_
  filter_upwards with p
  by_cases h : p ∈ B
  · rw [indicator_of_mem h]
    simpa using hb p
  · have he : L < |p.1| := lt_of_not_ge fun hp => h ⟨abs_le.mp hp, mem_univ _⟩
    rw [hs p he, norm_zero]
    exact norm_nonneg _

/-- Input profile and reference-field bounds. Continuity of the profile
suffices for the affine chart. Boundedness and oddness of the field and
the interior L² estimate for its x component are analytic inputs. -/
structure Profile (ν : Measure S) where
  r : ℝ → Spin
  cont : Continuous r
  unit : ∀ x, ‖r x‖ = 1
  r_x : ∀ x, r x 0 = 0
  r_z : ∀ x, r (-x) 2 = -r x 2
  L : ℝ
  positive : 0 < L
  left : ∀ x, x ≤ -L → r x = ez
  right : ∀ x, L ≤ x → r x = -ez
  H : ℝ × S → Spin
  meas : AEStronglyMeasurable H (cyl ν)
  bound : ℝ
  bdd : ∀ᵐ p ∂cyl ν, ‖H p‖ ≤ bound
  H_x : MemLp (fun p => H p 0) 2 (cyl ν)
  H_y : ∀ᵐ p ∂cyl ν, H p 1 = 0
  H_z : ∀ᵐ p ∂cyl ν, H (flipX p) 2 = -H p 2

namespace Profile

variable (P : Profile ν)

def increment (a : ℝ) (p : ℝ × S) : Spin := P.r (p.1 + a) - P.r p.1

theorem increment_mem (a : ℝ) (q : ℝ≥0∞) : MemLp (P.increment a) q (cyl ν) := by
  have hm : Measurable (P.increment a) :=
    (P.cont.measurable.comp (measurable_fst.add measurable_const)).sub
      (P.cont.measurable.comp measurable_fst)
  apply strip_mem hm.aestronglyMeasurable (P.L + |a|) _ _ q
  · intro p
    unfold increment
    exact (norm_sub_le _ _).trans (by rw [P.unit, P.unit]; norm_num)
  · intro p hp
    unfold increment
    rcases lt_abs.mp hp with h | h
    · rw [P.right _ (by linarith [neg_le_abs a]), P.right _ (by linarith [abs_nonneg a]),
        sub_self]
    · rw [P.left _ (by linarith [le_abs_self a]), P.left _ (by linarith [abs_nonneg a]),
        sub_self]

def reference : Reference ν where
  r p := P.r p.1
  H := P.H
  step a := (P.increment_mem a 2).toLp _
  step_eq a := (P.increment_mem a 2).coeFn_toLp
  step_int a := (memLp_one_iff_integrable.mp (P.increment_mem a 1)).congr
    (P.increment_mem a 2).coeFn_toLp.symm
  r_x p := P.r_x p.1
  r_z p := P.r_z p.1
  H_y := P.H_y
  H_z := P.H_z
  H_meas := P.meas
  bound := P.bound
  H_bdd := P.bdd

theorem core_mem : MemLp (fun p => P.r p.1 - pole p.1) 2 (cyl ν) := by
  apply strip_mem ((P.cont.measurable.comp measurable_fst).sub
    (pole_meas.comp measurable_fst)).aestronglyMeasurable P.L _ _ 2
  · intro p
    change ‖P.r p.1 - pole p.1‖ ≤ 2
    exact (norm_sub_le _ _).trans (by rw [P.unit, pole_norm]; norm_num)
  · intro p hp
    change P.r p.1 - pole p.1 = 0
    unfold pole
    rcases lt_abs.mp hp with h | h
    · rw [ite_eq_right (show ¬p.1 ≤ 0 by linarith [P.positive]), P.right _ h.le, sub_self]
    · rw [ite_eq_left (show p.1 ≤ 0 by linarith [P.positive]), P.left _ (by linarith), sub_self]

def radial (p : ℝ × S) : ℝ := P.H p 2 * pole p.1 2

omit [IsFiniteMeasure ν] in
theorem radial_mem : MemLp P.radial ∞ (cyl ν) := by
  have hm : AEStronglyMeasurable (fun p => P.H p 2) (cyl ν) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_aestronglyMeasurable P.meas
  have hn : AEStronglyMeasurable (fun p : ℝ × S => pole p.1 2) (cyl ν) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_aestronglyMeasurable
      (pole_meas.comp measurable_fst).aestronglyMeasurable
  apply memLp_top_of_bound (hm.mul hn) P.bound
  filter_upwards [P.bdd] with p hp
  change ‖P.H p 2 * pole p.1 2‖ ≤ P.bound
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((PiLp.norm_apply_le (pole p.1) 2).trans_eq (pole_norm _))).trans
      ((PiLp.norm_apply_le (P.H p) 2).trans hp)

theorem residual_mem :
    MemLp (fun p => P.H p - P.radial p • P.r p.1) 2 (cyl ν) := by
  have hx : MemLp (fun p => P.H p - P.radial p • pole p.1) 2 (cyl ν) := by
    refine P.H_x.of_le (P.meas.sub (P.radial_mem.aestronglyMeasurable.smul
      (pole_meas.comp measurable_fst).aestronglyMeasurable)) ?_
    filter_upwards [P.H_y] with p hp
    have e : P.H p - P.radial p • pole p.1 = EuclideanSpace.single 0 (P.H p 0) := by
      ext i
      fin_cases i <;> simp [radial, pole, ez, EuclideanSpace.single, hp]
        <;> split <;> simp
    rw [e]
    simp [EuclideanSpace.single]
  have ht : MemLp (fun p => P.radial p • (P.r p.1 - pole p.1)) 2 (cyl ν) :=
    P.radial_mem.smul P.core_mem
  apply (hx.sub ht).ae_eq
  filter_upwards with p
  simp only [Pi.sub_apply, smul_sub]
  abel

def tails : Tails P.reference where
  axis p := pole p.1
  axis_norm p := pole_norm _
  axis_x p := pole_x _
  axis_y p := pole_y _
  core := P.core_mem.toLp _
  core_eq := P.core_mem.coeFn_toLp.symm
  meas := (P.cont.measurable.comp measurable_fst).aestronglyMeasurable
  unit := .of_forall fun p => P.unit p.1
  b := P.radial_mem.toLp _
  residual := P.residual_mem.toLp _
  residual_eq := by
    filter_upwards [P.radial_mem.coeFn_toLp, P.residual_mem.coeFn_toLp] with p hp hq
    rw [hp, hq]
    rfl

end Profile

end MicromagneticDynamicsLaw.Noether
