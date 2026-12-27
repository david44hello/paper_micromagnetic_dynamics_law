-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriCylinder

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Sigma

/-- A transverse fundamental cell with finite measure ν. Fields are
evaluated on an extension, allowing periodic continuation in y. -/
abbrev Plane := ℝ × ℝ
abbrev Profile := Plane → ℝ → V

def dilate (a : ℝ) (n : Profile) : Profile := fun y x => n y (a*x)

def long (n : Profile) (y : Plane) (x : ℝ) := ‖deriv (n y) x‖^2

def trans (n : Profile) (y : Plane) (x : ℝ) :=
  ‖deriv (fun r => n (r,y.2) x) y.1‖^2 + ‖deriv (fun r => n (y.1,r) x) y.2‖^2

def anis (n : Profile) (y : Plane) (x : ℝ) := 1 - ⟪axis,n y x⟫^2

def total (ν : Measure Plane) (f : Plane → ℝ → ℝ) := ∫ y, ∫ x, f y x ∂volume ∂ν

def action (ν : Measure Plane) (A K c v : ℝ) (n : Profile) :=
  -(A*(1-v^2/c^2)*total ν (long n) + A*total ν (trans n) + K*total ν (anis n))

variable {ν : Measure Plane} {a A K c v : ℝ} {n : Profile}

theorem scale_total (ν : Measure Plane) (ha : 0 < a) (f : Plane → ℝ → ℝ) :
    total ν (fun y x => f y (a*x)) = a⁻¹ * total ν f := by
  unfold total
  simp_rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul,
    integral_const_mul]

theorem scale_long (ν : Measure Plane) (ha : 0 < a) (n : Profile) :
    total ν (long (dilate a n)) = a * total ν (long n) := by
  have eq : long (dilate a n) = fun y x => a^2 * long n y (a*x) := by
    funext y x
    unfold long dilate
    rw [deriv_comp_mul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [eq, show total ν (fun y x => a^2 * long n y (a*x)) =
      a^2 * total ν (fun y x => long n y (a*x)) by
    unfold total
    simp_rw [integral_const_mul], scale_total ν ha]
  field_simp

theorem scale_trans (ν : Measure Plane) (ha : 0 < a) (n : Profile) :
    total ν (trans (dilate a n)) = a⁻¹ * total ν (trans n) :=
  scale_total ν ha (trans n)

theorem scale_anis (ν : Measure Plane) (ha : 0 < a) (n : Profile) :
    total ν (anis (dilate a n)) = a⁻¹ * total ν (anis n) :=
  scale_total ν ha (anis n)

/-- First variation obtained from the actual longitudinal change of variables. -/
theorem first_variation (ν : Measure Plane) (A K c v : ℝ) (n : Profile) :
    HasDerivAt (fun a => action ν A K c v (dilate a n))
      (A*total ν (trans n) + K*total ν (anis n) -
        A*(1-v^2/c^2)*total ν (long n)) 1 := by
  let L := A*(1-v^2/c^2)*total ν (long n)
  let R := A*total ν (trans n) + K*total ν (anis n)
  have der : HasDerivAt (fun t : ℝ => -(t*L + t⁻¹*R)) (R-L) 1 := by
    have h := (((hasDerivAt_id' (1:ℝ)).mul_const L).add
      (((hasDerivAt_id' (1:ℝ)).inv (by norm_num)).mul_const R)).neg
    convert h using 1
    norm_num
    ring
  apply der.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  unfold action L R
  rw [scale_long ν ht, scale_trans ν ht, scale_anis ν ht]
  ring

/-- Derrick–Pohozaev identity. -/
theorem pohozaev
    (hs : HasDerivAt (fun a => action ν A K c v (dilate a n)) 0 1) :
    A*(1-v^2/c^2)*total ν (long n) = A*total ν (trans n) + K*total ν (anis n) :=
  (sub_eq_zero.mp ((first_variation ν A K c v n).unique hs)).symm

/-- Full spatial integrability of the energy densities and the end states
on almost all longitudinal lines. -/
structure FiniteWall (ν : Measure Plane) (n : Profile) : Prop where
  unit : ∀ᵐ y ∂ν, ∀ x, ‖n y x‖ = 1
  cont : ∀ᵐ y ∂ν, Continuous (fun x => ⟪axis,n y x⟫)
  left : ∀ᵐ y ∂ν, Tendsto (fun x => ⟪axis,n y x⟫) atBot (𝓝 1)
  right : ∀ᵐ y ∂ν, Tendsto (fun x => ⟪axis,n y x⟫) atTop (𝓝 (-1))
  ix : Integrable (Function.uncurry (long n)) (cylinder ν)
  iy : Integrable (Function.uncurry (trans n)) (cylinder ν)
  iz : Integrable (Function.uncurry (anis n)) (cylinder ν)

theorem line_pos {u : ℝ → V} (hu : ∀ x, ‖u x‖ = 1)
    (hc : Continuous (fun x => ⟪axis,u x⟫))
    (hl : Tendsto (fun x => ⟪axis,u x⟫) atBot (𝓝 1))
    (hr : Tendsto (fun x => ⟪axis,u x⟫) atTop (𝓝 (-1)))
    (hi : Integrable (fun x => 1 - ⟪axis,u x⟫^2)) :
    0 < ∫ x, 1 - ⟪axis,u x⟫^2 := by
  obtain ⟨x,hx⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) hc
    (hr.eventually (ge_mem_nhds (show (-1:ℝ) < 0 by norm_num))).exists
    (hl.eventually (le_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  have ha : ‖axis‖ = 1 := by norm_num [axis, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := x)
    (continuous_const.sub (hc.pow 2)) hi ?_ ?_
  · intro t
    have hb := abs_real_inner_le_norm axis (u t)
    rw [ha, hu, one_mul] at hb
    change 0 ≤ 1 - ⟪axis,u t⟫^2
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪axis,u t⟫]
  · rw [show ⟪axis,u x⟫ = 0 from hx]
    norm_num

section FiniteMeasure
variable [IsFiniteMeasure ν]

theorem FiniteWall.positive (h : FiniteWall ν n) (hν : ν Set.univ ≠ 0) :
    0 < total ν (anis n) := by
  have hp : ∀ᵐ y ∂ν, 0 < ∫ x, anis n y x := by
    filter_upwards [h.unit, h.cont, h.left, h.right, h.iz.prod_right_ae]
      with y hu hc hl hr hi
    exact line_pos hu hc hl hr hi
  have he : Function.support (fun y => ∫ x, anis n y x) =ᵐ[ν] Set.univ := by
    filter_upwards [hp] with y hy
    exact ⟨fun _ => Set.mem_univ _, fun _ => hy.ne'⟩
  exact (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hx => hx.le)
    h.iz.integral_prod_left).mpr ((measure_congr he).symm ▸ pos_of_ne_zero hν)

/-- Strict speed ceiling for a finite-energy wall stationary under the
longitudinal inner variation. Both gradient integrals are nonnegative by
construction. Positive anisotropy follows from the end states. -/
theorem FiniteWall.ceiling (h : FiniteWall ν n) (hν : ν Set.univ ≠ 0)
    (hA : 0 < A) (hK : 0 < K) (hc : 0 < c)
    (hs : HasDerivAt (fun a => action ν A K c v (dilate a n)) 0 1) :
    0 < A*total ν (trans n) + K*total ν (anis n) ∧
    0 < total ν (long n) ∧ 0 < 1-v^2/c^2 ∧ |v| < c := by
  have ht : 0 ≤ total ν (trans n) := integral_nonneg fun _ =>
    integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hl : 0 ≤ total ν (long n) := integral_nonneg fun _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hp := add_pos_of_nonneg_of_pos (mul_nonneg hA.le ht) (mul_pos hK (h.positive hν))
  refine ⟨hp, ?_⟩
  rw [← pohozaev hs] at hp
  have hm := pos_of_mul_pos_left hp hl
  have hz := pos_of_mul_pos_right hm hA.le
  refine ⟨pos_of_mul_pos_right hp hm.le, hz, ?_⟩
  have hv := (div_lt_one (sq_pos_of_pos hc)).mp (sub_pos.mp hz)
  nlinarith [sq_abs v, abs_nonneg v]

end FiniteMeasure

def factor (c v : ℝ) := Real.sqrt (1 - v^2/c^2)

def energy (ν : Measure Plane) (A K : ℝ) (n : Profile) :=
  A*total ν (long n) + A*total ν (trans n) + K*total ν (anis n)

/-- Exact coordinate transformation of the whole action, for every profile. -/
theorem lorentz_action (ν : Measure Plane) (A K : ℝ) (n : Profile)
    (hz : 0 < 1-v^2/c^2) :
    action ν A K c v n = -factor c v * energy ν A K (dilate (factor c v) n) := by
  have hp : 0 < factor c v := Real.sqrt_pos.mpr hz
  have hs : (factor c v)^2 = 1-v^2/c^2 := Real.sq_sqrt hz.le
  unfold action energy
  rw [scale_long ν hp, scale_trans ν hp, scale_anis ν hp, ← hs]
  field_simp

/-- Stationarity transfers along any family of admissible variations. -/
theorem static_variation (hz : 0 < 1-v^2/c^2) {u : ℝ → Profile}
    (hs : HasDerivAt (fun t => action ν A K c v (u t)) 0 0) :
    HasDerivAt (fun t => energy ν A K (dilate (factor c v) (u t))) 0 0 := by
  have hp : 0 < factor c v := Real.sqrt_pos.mpr hz
  have eq : (fun t => energy ν A K (dilate (factor c v) (u t))) =
      (fun t => action ν A K c v (u t) / (-factor c v)) := by
    funext t
    rw [lorentz_action ν A K _ hz, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hp.ne')]
  rw [eq]
  simpa using hs.div_const (-factor c v)

/-- Width defined by integrated transverse magnetization squared per twice
the cross-sectional area. -/
def width (ν : Measure Plane) (n : Profile) := total ν (anis n)/(2*ν.real Set.univ)

theorem contraction (ν : Measure Plane) (n : Profile) (hz : 0 < 1-v^2/c^2) :
    width ν n = width ν (dilate (factor c v) n) * factor c v := by
  have hp : 0 < factor c v := Real.sqrt_pos.mpr hz
  unfold width
  rw [scale_anis ν hp]
  rw [mul_div_assoc, mul_comm _ (factor c v), ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- Classical constrained Euler–Lagrange operator, with the common factor
two removed. Tangential projection removes the Lagrange multiplier. -/
def euler (A K c v : ℝ) (n : Profile) (y : Plane) (x : ℝ) :=
  tangent (n y x)
    ((A*(1-v^2/c^2)) • deriv (deriv (n y)) x +
      A • (deriv (deriv (fun r => n (r,y.2) x)) y.1 +
        deriv (deriv (fun r => n (y.1,r) x)) y.2) +
      (K*⟪axis,n y x⟫) • axis)

theorem scale_second (a : ℝ) (u : ℝ → V) (x : ℝ) :
    deriv (deriv (fun t => u (a*t))) x = (a^2) • deriv (deriv u) (a*x) := by
  have he : deriv (fun t => u (a*t)) = fun t => a • deriv u (a*t) :=
    funext (deriv_comp_mul_left a u)
  rw [he, deriv_fun_const_smul_field, deriv_comp_mul_left, smul_smul, sq]

theorem static_euler (hz : 0 < 1-v^2/c^2)
    (he : ∀ y x, euler A K c v n y x = 0) :
    ∀ y x, euler A K c 0 (dilate (factor c v) n) y x = 0 := by
  intro y x
  have hs : (factor c v)^2 = 1-v^2/c^2 := Real.sq_sqrt hz.le
  unfold euler dilate
  rw [scale_second, hs, smul_smul, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, mul_one]
  exact he y (factor c v*x)

end Sigma

end MicromagneticDynamicsLaw.Ferri
