-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Shape
public import MicromagneticDynamicsLaw.Walker

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Sharp

open Real
open scoped Matrix

/-- One absolutely continuous representative on a longitudinal line,
with the two oriented end states and the column of weak derivatives. -/
structure Line (m dx : ℝ → Vec) where
  f : ℝ → Vec
  agrees : ∀ᵐ x, m x = f x
  unit : ∀ x, ‖f x‖ = 1
  ac : ∀ j a b, AbsolutelyContinuousOnInterval (fun x => f x j) a b
  derivative : ∀ᵐ x, ∀ j, HasDerivAt (fun r => f r j) (dx x j) x
  left : Tendsto (fun x => f x 2) atBot (𝓝 1)
  right : Tendsto (fun x => f x 2) atTop (𝓝 (-1))

def canonical (Δ c : ℝ) (e : Vec) (x : ℝ) :=
  (cosh ((x-c)/Δ))⁻¹ • e - tanh ((x-c)/Δ) • Walker.ez

lemma axial_dot (v : Vec) : ⟪v, Walker.ez⟫ = v 2 := by
  simp [Walker.ez, EuclideanSpace.single, dot_eq]

lemma ez_unit : ‖Walker.ez‖ = 1 := by
  simp [Walker.ez, EuclideanSpace.single]

theorem Line.shape {m dx : ℝ → Vec} (l : Line m dx) {Δ : ℝ} (hd : 0 < Δ)
    (h : ∀ᵐ x, dx x = (-(1/Δ)) • tangent (m x) Walker.ez) :
    ∃ c : ℝ, ∃ e : Vec, ‖e‖ = 1 ∧ e 2 = 0 ∧ ∀ᵐ x, m x = canonical Δ c e x := by
  have hb (x : ℝ) : |l.f x 2| ≤ 1 := by
    simpa only [l.unit, ez_unit, axial_dot, one_mul] using abs_real_inner_le_norm (l.f x) Walker.ez
  have hdx : ∀ᵐ x, dx x = (-(1/Δ)) • (Walker.ez - l.f x 2 • l.f x) := by
    filter_upwards [h, l.agrees] with x hx hm
    rw [hx, tangent, hm, axial_dot]
  have h2 : ∀ᵐ x, HasDerivAt (fun y => l.f y 2) (-(1 - l.f x 2 ^ 2) / Δ) x := by
    filter_upwards [hdx, l.derivative] with x hx hv
    apply (hv 2).congr_deriv
    rw [hx]
    simp [Walker.ez, EuclideanSpace.single]
    ring
  obtain ⟨c,hc⟩ := logistic_shape _ Δ hd (l.ac 2) hb h2 l.left l.right
  have hc0 : l.f c 2 = 0 := by simpa using hc c
  have hj (j : Fin 3) (hz : Walker.ez j = 0) (x : ℝ) :
      l.f x j = (cosh ((x-c)/Δ))⁻¹ * l.f c j := by
    refine transverse_shape (fun r => l.f r j) Δ c (l.ac j) ?_ x
    filter_upwards [hdx, l.derivative] with r hr hv
    apply (hv j).congr_deriv
    rw [hr, hc r]
    simp [hz]
    ring
  refine ⟨c,l.f c,l.unit c,hc0,?_⟩
  filter_upwards [l.agrees] with x hm
  rw [hm]
  ext i
  fin_cases i
  · simpa [canonical, Walker.ez, EuclideanSpace.single] using hj 0
      (by simp [Walker.ez, EuclideanSpace.single]) x
  · simpa [canonical, Walker.ez, EuclideanSpace.single] using hj 1
      (by simp [Walker.ez, EuclideanSpace.single]) x
  · simp [canonical, Walker.ez, EuclideanSpace.single, hc x, hc0]

end MicromagneticDynamicsLaw.Sharp
