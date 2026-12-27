-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Wall

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Wall

open Set
variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {F : Noether.Film ν K} {T : ℝ} {J : Noether.TestSpace ν}

namespace Path

variable {m : Path ν T}

theorem jump [IsFiniteMeasure ν] (h : m.Regular F J) (he : m.Ends) :
    ⟪m.axis.axial, m.x⟫ = -(2 * m.Sarea) := by
  have hi := m.axis.axial_integrable m.x (tangent_space_time h).1
  rw [m.axis.axial_pair m.x (tangent_space_time h).1, window_integral h.positive hi]
  unfold filmMeasure window at hi
  rw [integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr h.positive))
    ENNReal.ofReal_ne_top] at hi
  have hint : (∫ t in (0:ℝ)..T, ∫ y, ⟪m.axis.z, m.x (t,y)⟫ ∂Noether.cyl ν) =
      ∫ _t in (0:ℝ)..T, -(2 * m.Sarea) := by
    rw [intervalIntegral.integral_of_le h.positive.le, intervalIntegral.integral_of_le h.positive.le]
    apply integral_congr_ae
    filter_upwards [on_window he, hi.prod_right_ae] with t ht ht'
    refine (integral_prod_symm _ ht').trans ?_
    calc
      _ = ∫ _ : S, (-2:ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [ht, ht'.prod_left_ae] with y hy hy'
        obtain ⟨f, _, h1, h2, h3, h4⟩ := hy
        exact integrate_trace f _ h1 h2 hy' h3 h4
      _ = _ := by rw [integral_const, smul_eq_mul, Sarea]; ring
  rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_div_cancel_left₀ _ h.positive.ne']

def speed (m : Path ν T) := m.axis.velocity m.Sarea m.p
def phase (m : Path ν T) := ⟪m.q.turn m.x, m.p⟫
def stiffness (m : Path ν T) := ‖m.x‖ ^ 2
def dissipation (m : Path ν T) := ‖m.p‖ ^ 2
def correlation (m : Path ν T) := -⟪m.x, m.p⟫
def width (m : Path ν T) := m.axis.width m.Sarea
def torque (m : Path ν T) := ⟪m.g, m.axis.rot⟫
def load (m : Path ν T) (H : ℝ) := 2 * m.Sarea * H

theorem velocity_integral (h : m.Regular F J) :
    m.speed = ((∫ t in (0:ℝ)..T, ∫ y, ⟪m.axis.z, m.p (t,y)⟫ ∂Noether.cyl ν) / T)
      / (2 * m.Sarea) := by
  have ht := (tangent_space_time h).2
  rw [speed, Axis.velocity, m.axis.axial_pair m.p ht, window_integral h.positive
    (m.axis.axial_integrable m.p ht)]

/-- The normalized space-time equation for current u and applied load
H = μ₀ Mₛ H_z, with separate pinning and spin-orbit contributions. -/
def Driven (m : Path ν T) (α β s u H : ℝ) (pin sot : Field (filmMeasure T ν)) : Prop :=
  m.q.Force m.p (u • m.x) m.g pin (H • m.axis.axial) sot α β s

theorem of_gilbert (h : m.Regular F J) (α β s u H γ : ℝ)
    (pin sot : Field (filmMeasure T ν)) (eff : ℝ × ℝ × S → Vec)
    (pol : Vec) (d : ℝ × ℝ × S → ℝ)
    (heff : ∀ᵐ r ∂filmMeasure T ν, (s * γ) • tangent (m.q.m r) (eff r) =
      -m.g r - pin r + H • tangent (m.q.m r) m.axis.z)
    (hd : ∀ᵐ r ∂filmMeasure T ν, sot r = (s * (γ * d r)) • MicromagneticDynamicsLaw.J (m.q.m r) pol)
    (hllg : ∀ᵐ r ∂filmMeasure T ν, Gilbert (m.q.m r) (m.p r) (u • m.x r) (eff r) pol α β γ (d r)) :
    m.Driven α β s u H pin sot := by
  obtain ⟨hx,hp⟩ := tangent_space_time h
  refine m.q.force_of_gilbert m.p _ _ _ _ _ eff pol d _ _ _ γ hp ?_ ?_ hd ?_
  · filter_upwards [hx, Lp.coeFn_smul u m.x] with r hr hs
    simp only [hs, Pi.smul_apply, real_inner_smul_right, hr, mul_zero]
  · filter_upwards [heff, Lp.coeFn_smul H m.axis.axial, m.axis.axial_ae] with r hr hs ha
    simp only [hs, Pi.smul_apply, ha, hr]
  · filter_upwards [hllg, Lp.coeFn_smul u m.x] with r hr hs
    simpa only [hs, Pi.smul_apply] using hr

theorem nonzero [IsFiniteMeasure ν] (h : m.Regular F J) (he : m.Ends) :
    m.x ≠ 0 ∧ 0 < m.width := by
  have hj := jump h he
  have hh := m.axis.stiffness_width m.x _ h.area hj
  have hS := h.area
  have hw : 0 ≤ m.width := div_nonneg (sq_nonneg _) hS.le
  constructor
  · intro hz
    rw [hz, inner_zero_right] at hj
    linarith
  · apply lt_of_le_of_ne hw
    intro hz
    change 4 * m.Sarea ^ 2 ≤ ‖m.x‖ ^ 2 * (m.Sarea * m.width) at hh
    rw [← hz, mul_zero, mul_zero] at hh
    nlinarith

theorem force_and_power [IsFiniteMeasure ν] (h : m.Regular F J) (he : m.Ends)
    {α β s u H : ℝ} {pin sot : Field (filmMeasure T ν)}
    (hd : m.Driven α β s u H pin sot) :
    s * m.phase + α * s * m.correlation =
      m.load H + β * s * u * m.stiffness + ⟪sot, m.x⟫ + ⟪pin, m.x⟫ ∧
    m.change F / T + ⟪pin, m.p⟫ + α * s * m.dissipation + s * u * m.phase -
      β * s * u * m.correlation = m.load H * m.speed - ⟪sot, m.p⟫ := by
  have hw := m.q.wall_tests _ _ _ _ _ _ _ _ _ _ hd (noether h)
  rw [power h, real_inner_smul_left, real_inner_smul_left, jump h he,
    ← m.axis.velocity_formula m.Sarea h.area m.p] at hw
  unfold phase correlation load stiffness dissipation speed
  constructor <;> linarith only [hw.1, hw.2]

/-- Theorems 1.1(b), 1.2(a) and 1.2(e) on a common window. -/
theorem mobility_and_capacity [IsFiniteMeasure ν] (h : m.Regular F J) (he : m.Ends)
    {α s H : ℝ} (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hd : m.Driven α 0 s 0 H 0 0) :
    let δ := m.change F / (m.load H * T)
    let τ := m.torque / (2 * m.Sarea * s)
    let b := H * m.width / (2 * s)
    floorValue α s (m.load H) m.stiffness m.phase ≤ m.speed - δ ∧
    (m.speed - δ = floorValue α s (m.load H) m.stiffness m.phase ↔
      ∃ c d : ℝ, ∀ᵐ r ∂filmMeasure T ν, m.p r = (-c) • m.x r +
        d • MicromagneticDynamicsLaw.J (m.q.m r) (m.x r)) ∧
    m.speed ^ 2 + (m.speed - τ) ^ 2 / α ^ 2 ≤ b / α * (m.speed - δ) ∧
    4 * m.Sarea ^ 2 ≤ m.stiffness * (m.Sarea * m.width) := by
  have ht := (tangent_space_time h).1
  have hj := jump h he
  unfold Driven at hd
  rw [zero_smul] at hd
  obtain ⟨hl, heq, hu⟩ := m.axis.field_laws _ _ _ _ _ _ _ ha hs h.area hH ht hd (noether h) hj
  have shift : ⟪m.g, m.p⟫ / (2 * m.Sarea * H) = m.change F / (m.load H * T) := by
    rw [power h, load]; ring
  rw [shift] at hl heq hu
  exact ⟨hl, heq, hu, m.axis.stiffness_width _ _ h.area hj⟩
end Path

end MicromagneticDynamicsLaw.Wall
