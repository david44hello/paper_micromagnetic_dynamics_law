-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.WallLaw
public import MicromagneticDynamicsLaw.Asymptotic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Wall

open Set
open Theorem1
variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    [IsFiniteMeasure ν] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {F : Noether.Film ν K} {T : ℝ} {J : Noether.TestSpace ν}

namespace Path
variable {m : Path ν T} {α s u H β : ℝ}

theorem master_bound (h : m.Regular F J) (he : m.Ends) (ha : 0 < α) (hs : 0 < s)
    {pin sot : Field (filmMeasure T ν)} (hd : m.Driven α β s u H pin sot) :
    let B := m.load H + β * s * u * m.stiffness + ⟪sot, m.x⟫ + ⟪pin, m.x⟫
    α * s * m.dissipation ≥ (1 / (α * s * m.stiffness)) *
      ((α ^ 2 / (1 + α ^ 2)) * B ^ 2 +
        (1 + α ^ 2) * (s * m.phase - B / (1 + α ^ 2)) ^ 2) := by
  exact unified_force_dissipation_floor _ _ _ _ _ _ _ ha hs
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (nonzero h he).1))
    (force_and_power h he hd).1
    (by simpa only [correlation, phase, stiffness, dissipation, neg_sq] using
      m.q.bessel m.x m.p (tangent_space_time h).1)

theorem drive_balance (h : m.Regular F J) (he : m.Ends) (hs : 0 < s)
    (hd : m.Driven α 0 s u 0 0 0) :
    s * m.phase + α * s * m.correlation = 0 ∧
    α * m.dissipation = -u * m.phase - m.change F / (s * T) ∧
    m.correlation ^ 2 + m.phase ^ 2 ≤ m.stiffness * m.dissipation ∧
    (2 * m.Sarea * m.speed)^2 ≤ m.Sarea * m.width * m.dissipation := by
  obtain ⟨h1,h2⟩ := force_and_power h he hd
  simp only [load, mul_zero, zero_mul, add_zero, sub_zero, inner_zero_left] at h1 h2
  refine ⟨h1, ?_, ?_, m.axis.flux_bound _ _ h.area⟩
  · apply mul_left_cancel₀ hs.ne'
    rw [mul_sub, show s * (m.change F / (s * T)) = m.change F / T by
      rw [mul_div_assoc', mul_div_mul_left _ _ hs.ne']]
    linarith
  · simpa only [correlation, phase, stiffness, dissipation, neg_sq] using
      m.q.bessel m.x m.p (tangent_space_time h).1

variable {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ}

/-- Theorem 1.1(c) along any family of positive windows with common
limits and sublinear internal energy change. -/
theorem current_limit (M : ∀ i, Path ν (t i))
    (ha : 0 < α) (hs : 0 < s) (hS : 0 < ν.real univ)
    (h : ∀ᶠ i in l, (M i).Regular F J ∧ (M i).Ends ∧ (M i).Driven α 0 s u 0 0 0)
    {P D X W V : ℝ}
    (hp : Tendsto (fun i => (M i).phase) l (𝓝 P))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hd : Tendsto (fun i => (M i).dissipation) l (𝓝 D))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V))
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0)) :
    u * P ≤ 0 ∧ |P| ≤ α / (1 + α ^ 2) * |u| * X ∧ (P = 0 → D = 0) ∧ (D = 0 → V = 0) := by
  have hδ : Tendsto (fun i => (M i).change F / (s * t i)) l (𝓝 0) := by
    simpa only [div_div, zero_div, mul_comm (t _)] using he.div_const s
  refine adiabatic_limit ha hs hS hp hx hd hw hv hδ
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ => sq_nonneg _) ?_ ?_ ?_
  · filter_upwards [h] with i hi
    exact (drive_balance hi.1 hi.2.1 hs hi.2.2).2.1.le
  · filter_upwards [h] with i hi
    exact (drive_balance hi.1 hi.2.1 hs hi.2.2).2.2.2
  · filter_upwards [h] with i hi
    have hb := drive_balance hi.1 hi.2.1 hs hi.2.2
    exact ⟨_, hb.1, hb.2.2.1⟩

/-- Theorem 1.1(b) along convergent windows. -/
theorem field_limit (M : ∀ i, Path ν (t i))
    (ha : 0 < α) (hs : 0 < s) (hS : 0 < ν.real univ) (hH : 0 < H)
    (h : ∀ᶠ i in l, (M i).Regular F J ∧ (M i).Ends ∧ (M i).Driven α 0 s 0 H 0 0)
    {P X V : ℝ} (hX : 0 < X)
    (hp : Tendsto (fun i => (M i).phase) l (𝓝 P))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V))
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0)) :
    let B := 2 * ν.real univ * H
    floorValue α s B X P ≤ V ∧
    (α / (1 + α ^ 2)) * (B / (s * X)) ≤ floorValue α s B X P ∧
    (floorValue α s B X P = (α / (1 + α ^ 2)) * (B / (s * X)) ↔
      s * P = B / (1 + α ^ 2)) := by
  let B := 2 * ν.real univ * H
  have hB : 0 < B := by unfold B; positivity
  have hδ : Tendsto (fun i => (M i).change F / (B * t i)) l (𝓝 0) := by
    simpa only [div_div, zero_div, mul_comm (t _)] using he.div_const B
  refine ⟨floor_limit ha hs hB hv hδ hx hp hX ?_, second_equality _ _ _ _ _ ha hs hB hX⟩
  filter_upwards [h] with i hi
  exact (mobility_and_capacity hi.1 hi.2.1 ha hs hH hi.2.2).1

end Path

end MicromagneticDynamicsLaw.Wall
