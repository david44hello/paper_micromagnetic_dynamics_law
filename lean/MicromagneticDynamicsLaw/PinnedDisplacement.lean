-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedIncrement

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! The time integral of the measured speed is the displacement.
This step also allows the work of the uniform applied field to be
expressed by the endpoint positions without an L² axial field. -/

open scoped ENNReal

variable {S K : Type*} [MeasurableSpace S] {ν : Measure S}
  {R : Noether.Reference ν} {U : Noether.Tails R} {m : Motion ν} {T : ℝ}

/-- The signed axial moment is a linear plus quadratic form in the
spatial L² increment. The weight is the sign of the reference pole. -/
theorem position_ac (ho : Ferri.Bridge.Oriented U)
    (ha : AbsolutelyContinuousOnInterval m.u 0 T)
    (hs : ∀ t ∈ uIcc 0 T, Noether.OnSphere R (m.u t)) :
    AbsolutelyContinuousOnInterval (position m) 0 T := by
  let σ (p : ℝ × S) : ℝ := if p.1 ≤ 0 then 1 else -1
  have hm : Measurable σ :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const)
      measurable_const measurable_const
  have hb : MemLp σ ∞ (Noether.cyl ν) := by
    apply memLp_top_of_bound hm.aestronglyMeasurable 1
    filter_upwards with p
    unfold σ
    split <;> simp
  let b := hb.toLp σ
  let W := Noether.weight (E := Vec) b
  have hc : AbsolutelyContinuousOnInterval (fun t => W (m.u t)) 0 T :=
    W.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have hq := ((Noether.ac_fixed (-(W U.core)) ha).sub
    ((Noether.ac_pair hc ha).const_mul (1/2 : ℝ))).const_mul ((2 * area ν)⁻¹)
  apply hq.congr
  intro t ht
  simp only [Pi.sub_apply, position, div_eq_inv_mul]
  apply congrArg ((2 * area ν)⁻¹ * ·)
  have hi : Integrable (fun y => -⟪W U.core y, m.u t y⟫) (Noether.cyl ν) :=
    (L2.integrable_inner (𝕜 := ℝ) (W U.core) (m.u t)).neg
  rw [inner_neg_left,L2.inner_def,L2.inner_def,← integral_neg,← integral_const_mul,
    ← integral_sub hi
      ((L2.integrable_inner (𝕜 := ℝ) (W (m.u t)) (m.u t)).const_mul _)]
  apply integral_congr_ae
  have hx : ∀ᵐ p ∂Noether.cyl ν, b p = σ p := hb.coeFn_toLp
  filter_upwards [hx, U.core_eq, U.unit, hs t ht, Noether.weight_ae b U.core,
    Noether.weight_ae b (m.u t)] with p he hk hr hu h₁ h₂
  have hz : Ferri.axis = σ p • U.axis p := by
    rw [ho, Noether.pole, Ferri.Bridge.ez_axis]
    unfold σ
    split <;> simp
  have hh := Ferri.Bridge.chord hr hu
  rw [Noether.Reference.wall,add_sub_cancel_left] at hh
  dsimp only [W]
  rw [h₁,h₂,he,← hk,hz,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,inner_sub_left,hh,real_inner_self_eq_norm_sq]
  ring

variable [IsFiniteMeasure ν] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {Jt : Noether.TestSpace ν}
  {D : Drive ν} {pin : ℝ → Space ν} {V : ℝ → ℝ}

theorem Solution.displacement (h : Solution F Jt D m pin V T) (bg : Background F)
    {a b : ℝ} (h₀ : 0 ≤ a) (hab : a ≤ b) (hT : b ≤ T) :
    (∫ t in a..b, speed m t) = position m b - position m a :=
  increment_of_ac (position_ac (m := m) bg.orientation h.ac.value
    (by rw [uIcc_of_le h.positive.le]; exact h.sphere))
    ((h.instantaneous bg).mono fun _ ht => ht.velocity) h₀ hab hT

end MicromagneticDynamicsLaw.Pinned
