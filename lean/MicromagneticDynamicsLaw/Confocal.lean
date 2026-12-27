-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FullSpace
public import MicromagneticDynamicsLaw.Ellipsoid

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal

open FullSpace Set
open scoped ContDiff

/-- Semiaxes of the starting ellipsoid. -/
structure Axes where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

/-- Smooth approximation from inside, constant on the smaller sublevel r. -/
structure Cut where
  χ : ℝ → ℝ
  r : ℝ
  smooth : ContDiff ℝ ∞ χ
  range : ∀ q, χ q ∈ Icc (0:ℝ) 1
  inside : ∀ {q}, q < r → χ q = 1
  outside : ∀ {q}, 1 ≤ q → χ q = 0

namespace Axes
variable (A : Axes)

def d : Fin 3 → ℝ := ![A.a, A.b, A.c]
def q (s : ℝ) (x : Vec) := ∑ i, x i ^ 2 / (s + (A.d i) ^ 2)
def w := weight A.a A.b A.c
def K (i : Fin 3) := kernel A.a A.b A.c (A.d i)
def Ω := body A.a A.b A.c
def N := factors A.a A.b A.c

def ρ (C : Cut) (s : ℝ) (x : Vec) := A.w s * C.χ (A.q s x)
def V (C : Cut) (s : ℝ) (i : Fin 3) (x : Vec) := A.K i s * x i * C.χ (A.q s x)
def rate (C : Cut) (s : ℝ) (x : Vec) := -(∑ i, D i (A.V C s i) x)

theorem d_pos (i : Fin 3) : 0 < A.d i := by
  fin_cases i
  · exact A.ha
  · exact A.hb
  · exact A.hc

theorem denom {s : ℝ} (hs : 0 ≤ s) (i : Fin 3) : 0 < s + (A.d i)^2 :=
  add_pos_of_nonneg_of_pos hs (sq_pos_of_pos (A.d_pos i))

theorem body_eq : A.Ω = {x | A.q 0 x < 1} := by
  ext x
  simp [Ω, body, q, Fin.sum_univ_succ, d, div_pow, add_assoc]

theorem w_zero : A.w 0 = 1 := by
  simp [w, weight, axisScale, Real.sqrt_sq A.ha.le, Real.sqrt_sq A.hb.le,
    Real.sqrt_sq A.hc.le, A.ha.ne', A.hb.ne', A.hc.ne']

theorem q_anti (x : Vec) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : A.q t x ≤ A.q s x := by
  apply Finset.sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_left (sq_nonneg _) (A.denom hs i) (by gcongr)

theorem q_smooth (s : ℝ) : ContDiff ℝ ∞ (A.q s) := by
  unfold q
  fun_prop

end Axes

end MicromagneticDynamicsLaw.Ellipsoid.Confocal
