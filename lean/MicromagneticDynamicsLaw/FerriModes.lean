-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriLinear

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Waves

open Complex

def plane (k ω : ℝ) (a : ℂ) (x t : ℝ) := a * Complex.exp (I * (k*x-ω*t))

theorem time_deriv (k ω : ℝ) (a : ℂ) (x t : ℝ) :
    deriv (plane k ω a x) t = -I * ω * plane k ω a x t := by
  have h := ((((hasDerivAt_id' t).ofReal_comp.const_mul (ω:ℂ)).const_sub
    ((k:ℂ)*x)).const_mul I).cexp.const_mul a
  unfold plane
  convert h.deriv using 1
  push_cast
  ring

theorem space_deriv (k ω : ℝ) (a : ℂ) (t : ℝ) :
    deriv (fun x => plane k ω a x t) = fun x => I * k * plane k ω a x t := by
  funext x
  have h := ((((hasDerivAt_id' x).ofReal_comp.const_mul (k:ℂ)).sub_const
    ((ω:ℂ)*t)).const_mul I).cexp.const_mul a
  unfold plane
  convert h.deriv using 1
  push_cast
  ring

theorem laplace (k ω : ℝ) (a : ℂ) (x t : ℝ) :
    deriv (deriv (fun y => plane k ω a y t)) x = -(k:ℂ)^2 * plane k ω a x t := by
  rw [space_deriv]
  have he : (fun y => I * k * plane k ω a y t) =
      (fun y => plane k ω (I*k*a) y t) := by funext y; unfold plane; ring
  rw [he, space_deriv]
  unfold plane
  linear_combination ((k:ℂ)^2*a*Complex.exp (I * (k*x-ω*t))) * Complex.I_sq

namespace Medium
variable (d : Medium)

def diag (k : ℝ) := 2*d.A*k^2+d.J+2*d.K
def off (k : ℝ) := d.J+2*d.B*k^2

/-- Linearized force evaluated on plane waves, with actual derivatives. -/
def mode (σ k ω : ℝ) (a b : ℂ) (x t : ℝ) :=
  d.linear σ (plane k ω a x t) (plane k ω b x t) (deriv (plane k ω a x) t)
    (deriv (deriv (fun y => plane k ω a y t)) x)
    (deriv (deriv (fun y => plane k ω b y t)) x)

theorem mode_eq (σ k ω : ℝ) (a b : ℂ) (x t : ℝ) :
    d.mode σ k ω a b x t =
    (((d.diag k + σ*d.s*ω : ℝ) : ℂ)*a + (d.off k : ℂ)*b) *
      Complex.exp (I * (k*x-ω*t)) := by
  unfold mode linear changeField diag off
  rw [time_deriv, laplace, laplace]
  simp only [plane, Complex.real_smul]
  push_cast
  linear_combination (-((d.s:ℂ)*σ*ω*a*Complex.exp (I * (k*x-ω*t)))) * Complex.I_sq

theorem mode_iff (σ k ω : ℝ) (a b : ℂ) :
    (∀ x t, d.mode σ k ω a b x t = 0) ↔
    ((d.diag k + σ*d.s*ω : ℝ) : ℂ)*a + (d.off k : ℂ)*b = 0 := by
  constructor
  · intro he
    simpa [mode_eq] using he 0 0
  · intro he x t
    rw [mode_eq, he, zero_mul]

/-- Nontrivial modes on both sublattices, allowing arbitrary complex phase. -/
def HasWave (k ω : ℝ) : Prop :=
  ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ x t, d.mode 1 k ω a b x t = 0) ∧ (∀ x t, d.mode (-1) k ω b a x t = 0)

theorem secular_complex (r s b : ℂ) :
    (∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ r*x + b*y = 0 ∧ s*y + b*x = 0) ↔ r*s-b^2 = 0 := by
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    rcases hxy with h | h
    · apply (mul_eq_zero.mp (show (r*s-b^2)*x = 0 by
        linear_combination s * hx - b * hy)).resolve_right h
    · apply (mul_eq_zero.mp (show (r*s-b^2)*y = 0 by
        linear_combination r * hy - b * hx)).resolve_right h
  · intro h
    by_cases hr : r = 0
    · have hb : b = 0 := by
        rw [hr, zero_mul, zero_sub, neg_eq_zero] at h
        exact sq_eq_zero_iff.mp h
      exact ⟨1,0,Or.inl one_ne_zero, by simp [hr], by simp [hb]⟩
    exact ⟨-b,r,Or.inr hr,by ring,by linear_combination h⟩

/-- The full two-by-two secular equation, including zero wave number. -/
theorem secular (k ω : ℝ) :
    d.HasWave k ω ↔ (d.s*ω)^2 = d.diag k^2 - d.off k^2 := by
  unfold HasWave
  simp_rw [mode_iff]
  rw [secular_complex]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith only [h]

def eff := 2*(d.A-d.B)
def plus := 2*(d.A+d.B)
def speed := Real.sqrt (2*d.eff*d.J) / d.s
def freq (k : ℝ) := d.speed * |k| * Real.sqrt (1+d.plus/(2*d.J)*k^2)

/-- Positivity assumptions for the conservative spin-wave branch. -/
structure Stable : Prop where
  coercive : |d.B| < d.A
  exchange : 0 < d.J
  spin : 0 < d.s

variable {d}

theorem Stable.pos (h : d.Stable) : 0 < d.eff ∧ 0 < d.plus := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h.coercive
  unfold eff plus
  constructor <;> linarith

theorem Stable.freq_sq (h : d.Stable) (hz : d.K = 0) (k : ℝ) :
    (d.s*d.freq k)^2 = d.diag k^2 - d.off k^2 := by
  have hj := h.exchange
  have hs := h.spin
  obtain ⟨he,hp⟩ := h.pos
  unfold freq speed
  rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    sq_abs, Real.sq_sqrt (by positivity)]
  unfold eff plus diag off
  rw [hz]
  field_simp
  ring

/-- Exact nonnegative dispersion branch with mixed exchange. -/
theorem Stable.dispersion (h : d.Stable) (hz : d.K = 0) (k : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    d.HasWave k ω ↔ ω = d.freq k := by
  rw [secular, ← h.freq_sq hz, sq_eq_sq₀ (mul_nonneg h.spin.le hω)
    (mul_nonneg h.spin.le (show 0 ≤ d.freq k by
      unfold freq speed
      have := h.spin
      positivity)), mul_right_inj' h.spin.ne']

theorem Stable.gap (h : d.Stable) (hK : 0 < d.K) {ω : ℝ} (hω : 0 ≤ ω) :
    d.HasWave 0 ω ↔ d.s*ω = Real.sqrt (4*d.K*(d.J+d.K)) := by
  have hj := h.exchange
  rw [secular, show d.diag 0^2 - d.off 0^2 = 4*d.K*(d.J+d.K) by unfold diag off; ring,
    ← sq_eq_sq₀ (mul_nonneg h.spin.le hω) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- The large-wave-number coefficient, as a two-sided limit in |k|. -/
theorem Stable.high_frequency (h : d.Stable) {ι : Type*} {l : Filter ι}
    {k : ι → ℝ} (hk : Tendsto (fun i => |k i|) l atTop) :
    Tendsto (fun i => d.freq (k i) / (k i)^2) l (𝓝 (Real.sqrt (d.eff*d.plus)/d.s)) := by
  have hj := h.exchange
  have hs := h.spin
  obtain ⟨he,hp⟩ := h.pos
  have ht : Tendsto (fun i => (k i)^2) l atTop := by
    simpa only [Function.comp_def, sq_abs] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hk
  have heq : Real.sqrt (d.eff*d.plus)/d.s =
      d.speed * Real.sqrt (0 + d.plus/(2*d.J)) := by
    unfold speed
    rw [zero_add, div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  rw [heq]
  refine (((ht.const_div_atTop 1).add_const (d.plus/(2*d.J))).sqrt.const_mul d.speed).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  have hn : k i ≠ 0 := abs_pos.mp hi
  change d.speed * Real.sqrt (1/(k i)^2+d.plus/(2*d.J)) = _
  rw [show 1/(k i)^2+d.plus/(2*d.J) = (1+d.plus/(2*d.J)*(k i)^2)/(k i)^2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]
  unfold freq
  generalize Real.sqrt (1+d.plus/(2*d.J)*(k i)^2) = z
  rw [← sq_abs (k i)]
  field_simp

end Medium
end Waves

end MicromagneticDynamicsLaw.Ferri
