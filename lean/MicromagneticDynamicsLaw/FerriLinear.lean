-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriFields

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Waves

/-- Transverse complex coordinates identify multiplication by i with
the action of the positive axial cross product. -/
def xy : ℂ →ₗ[ℝ] V where
  toFun z := WithLp.toLp 2 ![z.re,z.im,0]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp

theorem xy_injective : Function.Injective xy := by
  intro u v h
  exact Complex.ext (congrArg (fun w : V => w 0) h) (congrArg (fun w : V => w 1) h)

theorem axial_xy (z : ℂ) : ⟪axis, xy z⟫ = 0 := by
  simp [xy, axis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem cross_xy (z : ℂ) : cross axis (xy z) = xy (Complex.I*z) := by
  ext i
  fin_cases i <;> simp [xy, axis, cross, cross_apply]

theorem axial_unit : ⟪axis,axis⟫ = 1 := by
  norm_num [axis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.norm_eq, Fin.sum_univ_succ]

theorem cross_expand (σ ε : ℝ) (u p : ℂ) :
    cross (σ • axis + ε • xy u) (ε • xy p) =
      ε • (σ • xy (Complex.I*p)) + ε^2 • cross (xy u) (xy p) := by
  rw [← cross_xy]
  ext i
  fin_cases i <;> simp [xy, axis, cross, cross_apply] <;> ring

/-- Coefficients in a homogeneous compensated magnet. B is the mixed
exchange coefficient. K = 0 gives the exchange-only model. -/
structure Medium where
  A : ℝ
  B : ℝ
  J : ℝ
  K : ℝ
  s : ℝ

namespace Medium
variable (d : Medium)

/-- One undamped zero-field equation in force form, with longitudinal
Laplacians for waves constant on the cross-section. -/
def residual (m n p xx yy : V) : V :=
  d.s • cross m p - tangent m
    ((2*d.A) • xx + (2*d.B) • yy - d.J • n + (2*d.K*⟪axis,m⟫) • axis)

/-- First-order tangent perturbations at the two opposite poles. The affine
curves compute the differential of the ambient residual on tangent data. -/
def perturb (σ : ℝ) (u w p xx yy : ℂ) (ε : ℝ) : V :=
  d.residual (σ • axis + ε • xy u) ((-σ) • axis + ε • xy w)
    (ε • xy p) (ε • xy xx) (ε • xy yy)

def changeField (w xx yy : ℂ) : ℂ :=
  (2*d.A) • xx + (2*d.B) • yy - d.J • w

def linear (σ : ℝ) (u w p xx yy : ℂ) : ℂ :=
  d.s • (σ • (Complex.I*p)) -
    (d.changeField w xx yy - (d.J+2*d.K) • u)

theorem field_eq (σ ε : ℝ) (u w xx yy : ℂ) :
    (2*d.A) • ε • xy xx + (2*d.B) • ε • xy yy -
      d.J • ((-σ) • axis + ε • xy w) + (2*d.K*⟪axis,σ • axis + ε • xy u⟫) • axis =
    ((d.J+2*d.K)*σ) • axis + ε • xy (d.changeField w xx yy) := by
  simp only [inner_add_right, real_inner_smul_right, axial_unit, axial_xy,
    changeField, map_add, map_sub, map_smul]
  module

theorem perturb_zero {σ : ℝ} (hs : σ^2 = 1) (u w p xx yy : ℂ) :
    d.perturb σ u w p xx yy 0 = 0 := by
  unfold perturb residual
  rw [d.field_eq, cross_expand]
  simp only [zero_smul, zero_pow (by norm_num : 2 ≠ 0), smul_zero, add_zero,
    tangent, real_inner_smul_left, real_inner_smul_right, axial_unit, mul_one]
  rw [show (d.J+2*d.K)*σ*σ = d.J+2*d.K by linear_combination (d.J+2*d.K) * hs,
    smul_smul, sub_self, sub_self]

/-- Actual derivative of the vector force residual at either pole. -/
theorem linearization {σ : ℝ} (hs : σ^2 = 1) (u w p xx yy : ℂ) :
    HasDerivAt (d.perturb σ u w p xx yy) (xy (d.linear σ u w p xx yy)) 0 := by
  let m₀ := σ • axis
  let h₀ := ((d.J+2*d.K)*σ) • axis
  let b := xy (d.changeField w xx yy)
  have hm : HasDerivAt (fun ε : ℝ => m₀ + ε • xy u) (xy u) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (xy u)).const_add m₀)
  have hf : HasDerivAt (fun ε : ℝ => h₀ + ε • b) b 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add h₀)
  have hi : HasDerivAt (fun ε : ℝ => ⟪m₀ + ε • xy u,h₀ + ε • b⟫) 0 0 := by
    simpa [m₀,h₀,b, real_inner_smul_right, real_inner_smul_left, real_inner_comm axis (xy u),
      axial_xy] using! (hm.inner ℝ hf)
  have hh : ⟪m₀,h₀⟫ = d.J+2*d.K := by
    rw [show m₀ = σ • axis from rfl, show h₀ = ((d.J+2*d.K)*σ) • axis from rfl, real_inner_smul_left,
      real_inner_smul_right, axial_unit]
    linear_combination (d.J+2*d.K) * hs
  have hp : HasDerivAt (fun ε : ℝ => tangent (m₀ + ε • xy u) (h₀ + ε • b))
      (b - (d.J+2*d.K) • xy u) 0 := by
    simpa only [tangent, hh, zero_smul, add_zero, zero_add] using! hf.sub (hi.smul hm)
  have hc : HasDerivAt (fun ε : ℝ => cross (σ • axis + ε • xy u) (ε • xy p))
      (σ • xy (Complex.I*p)) 0 := by
    simp_rw [cross_expand]
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (σ • xy (Complex.I*p))).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).smul_const (cross (xy u) (xy p))))
  unfold perturb residual linear
  simp_rw [d.field_eq, map_sub, map_smul]
  exact (hc.const_smul d.s).sub hp

end Medium
end Waves

end MicromagneticDynamicsLaw.Ferri
