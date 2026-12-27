-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionAverage

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open MeasureTheory Matrix WithLp
open scoped RealInnerProductSpace

abbrev Spin := EuclideanSpace ℝ (Fin 3)

namespace Spin

/-- Pointwise magnetization cross product in three real dimensions. -/
def rot (m X : Spin) : Spin := toLp 2 (ofLp m ⨯₃ ofLp X)

theorem triple (m X Y : Spin) :
    ⟪rot m X, Y⟫ = ofLp m ⬝ᵥ (ofLp X ⨯₃ ofLp Y) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, rot, triple_product_permutation (ofLp Y)]

theorem inner_rot (m X Y : Spin) :
    ⟪rot m X, rot m Y⟫ = ⟪m, m⟫ * ⟪X, Y⟫ - ⟪X, m⟫ * ⟪m, Y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct m m]
  simp [rot, EuclideanSpace.inner_eq_star_dotProduct, cross_dot_cross]

theorem skew (m X Y : Spin) : ⟪X, rot m Y⟫ = -⟪rot m X, Y⟫ := by
  rw [real_inner_comm, triple, triple, ← dotProduct_neg, cross_anticomm]

/-- Tangent data at a unit magnetization. The time derivative can be supplied
separately since the Gram estimate holds even without time tangency. -/
def frame (m X Y : Spin) (hm : ‖m‖ = 1) (hx : ⟪m, X⟫ = 0) (hy : ⟪m, Y⟫ = 0) :
    Frame Spin where
  X := X
  Y := Y
  JX := rot m X
  JY := rot m Y
  isoXX := by rw [inner_rot]; simp [hm, hx]
  isoXY := by rw [inner_rot]; simp [hm, hy]
  isoYY := by rw [inner_rot]; simp [hm, hy]
  skewX := by rw [triple, cross_self, dotProduct_zero]
  skewY := by rw [triple, cross_self, dotProduct_zero]
  skewXY := skew m X Y

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integrated record in ordinary spin dot and scalar triple products. -/
def data (μ : Measure Ω) (m X Y T : Ω → Spin) : Gram :=
  ⟨⟨∫ x, ‖X x‖^2 ∂μ, ∫ x, ⟪X x, Y x⟫ ∂μ, ∫ x, ‖Y x‖^2 ∂μ⟩,
    ∫ x, ofLp (m x) ⬝ᵥ (ofLp (X x) ⨯₃ ofLp (Y x)) ∂μ,
    (-(∫ x, ⟪X x, T x⟫ ∂μ), -(∫ x, ⟪Y x, T x⟫ ∂μ)),
    (∫ x, ofLp (m x) ⬝ᵥ (ofLp (X x) ⨯₃ ofLp (T x)) ∂μ,
     ∫ x, ofLp (m x) ⬝ᵥ (ofLp (Y x) ⨯₃ ofLp (T x)) ∂μ),
    ∫ x, ‖T x‖^2 ∂μ⟩

theorem data_eq (μ : Measure Ω) (m X Y T : Ω → Spin) (hm : ∀ x, ‖m x‖ = 1)
    (hx : ∀ x, ⟪m x, X x⟫ = 0) (hy : ∀ x, ⟪m x, Y x⟫ = 0) :
    data μ m X Y T = Gram.integrated μ
      (fun x ↦ (frame (m x) (X x) (Y x) (hm x) (hx x) (hy x)).gram (T x)) := by
  simp only [data, Gram.integrated, Frame.gram, Frame.D, Frame.g, frame,
    integral_neg, real_inner_self_eq_norm_sq, triple]

theorem data_psd (μ : Measure Ω) (m X Y T : Ω → Spin) (hm : ∀ x, ‖m x‖ = 1)
    (hx : ∀ x, ⟪m x, X x⟫ = 0) (hy : ∀ x, ⟪m x, Y x⟫ = 0)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hT : MemLp T 2 μ)
    (hjX : AEStronglyMeasurable (fun x ↦ rot (m x) (X x)) μ)
    (hjY : AEStronglyMeasurable (fun x ↦ rot (m x) (Y x)) μ) :
    (data μ m X Y T).PSD := by
  rw [data_eq μ m X Y T hm hx hy]
  apply Frame.Square.psd
  refine ⟨hX, hY, hX.mono hjX ?_, hY.mono hjY ?_, hT⟩
  · exact Filter.Eventually.of_forall fun x ↦ le_of_eq (by
      have he := (frame (m x) (X x) (Y x) (hm x) (hx x) (hy x)).isoXX
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he)
  · exact Filter.Eventually.of_forall fun x ↦ le_of_eq (by
      have he := (frame (m x) (X x) (Y x) (hm x) (hx x) (hy x)).isoYY
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he)

end Spin

end MicromagneticDynamicsLaw.Skyrmion
