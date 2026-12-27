-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Confocal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

theorem V_smooth (s : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (A.V C s i) :=
  (contDiff_const.mul (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff).mul
    (C.smooth.comp (A.q_smooth s))

theorem D_q (s : ℝ) (x : Vec) (j : Fin 3) :
    D j (A.q s) x = 2 * x j / (s + A.d j ^ 2) := by
  let l (i : Fin 3) : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have h (i : Fin 3) : HasFDerivAt (fun y : Vec => (y i)^2 / (s + A.d i ^ 2))
      ((s + A.d i ^ 2)⁻¹ • ((2 * x i) • l i)) x := by
    simpa [div_eq_inv_mul, l] using (((l i).hasFDerivAt (x := x)).pow 2).const_mul
      (s + A.d i ^ 2)⁻¹
  unfold D q
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).fderiv]
  simp [l, e, div_eq_inv_mul]

theorem D_V (s : ℝ) (x : Vec) (i j : Fin 3) :
    D j (A.V C s i) x =
      A.K i s * (if j = i then 1 else 0) * C.χ (A.q s x) +
      A.K i s * x i * (deriv C.χ (A.q s x) * (2 * x j / (s + A.d j ^ 2))) := by
  have hq := (A.q_smooth s).differentiable (by simp) x
  have hχ := (C.smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hq.hasFDerivAt
  have hi := ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (A.K i s)
  have he : fderiv ℝ (A.q s) x (e j) = _ := A.D_q s x j
  unfold D
  have eq : A.V C s i = (fun y => A.K i s * (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) y) *
      (C.χ ∘ A.q s) := rfl
  rw [eq, (hi.mul hχ).fderiv]
  simp [he, show (e j) i = (if j = i then 1 else 0) by simp [e, eq_comm], mul_comm, mul_left_comm, add_comm]

theorem symmetry (s : ℝ) (x : Vec) (i j : Fin 3) :
    D j (A.V C s i) x = D i (A.V C s j) x := by
  by_cases h : i = j
  · rw [h]
  simp only [D_V, ite_eq_right h, ite_eq_right (Ne.symm h), K, kernel, div_eq_mul_inv, mul_inv_rev]
  ring

theorem q_deriv (x : Vec) (hs : 0 ≤ s) :
    HasDerivAt (fun t => A.q t x)
      (∑ i, -(x i ^ 2) / (s + A.d i ^ 2)^2) s := by
  unfold q
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_const s (x i ^ 2)).div ((hasDerivAt_id' s).add_const (A.d i ^ 2)) (A.denom hs i).ne') using 1
  simp

theorem ρ_deriv (x : Vec) (hs : 0 ≤ s) :
    HasDerivAt (fun t => A.ρ C t x) (A.rate C s x) s := by
  have hw : HasDerivAt A.w (-(∑ i, A.K i s)) s := by
    have h := (weight_derivative A.ha A.hb A.hc hs).neg
    change HasDerivAt (fun x => - -weight A.a A.b A.c x) _ s at h
    simpa [w, K, Fin.sum_univ_succ, d, kernelSum, add_assoc] using h
  apply (hw.mul ((C.smooth.differentiable (by simp) _).hasDerivAt.comp s
      (A.q_deriv x hs))).congr_deriv
  simp only [rate, D_V, ite_true, mul_one, Function.comp_apply, K, kernel, w,
    Fin.sum_univ_succ, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
