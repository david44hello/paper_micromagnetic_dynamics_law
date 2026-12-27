-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ConfocalPhysical

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

/-- The interior pairing equals the whole-space squared-norm definition
for every square-integrable zero extension and its Maxwell field. -/
theorem energy_norm {Hd : (Vec → Vec) → Vec → Vec} {Ms : ℝ}
    (H : A.MaxwellField Ms Hd) (μ₀ : ℝ) (m : Vec → Vec)
    (hm : MemLp (A.Ω.indicator m) 2) :
    demagEnergy A.Ω μ₀ Ms Hd m =
      μ₀ * Ms ^ 2 / 2 * ‖gradients.starProjection (hm.toLp _)‖ ^ 2 := by
  let f := hm.toLp _
  let P := gradients.starProjection f
  have h := Submodule.starProjection_inner_eq_zero f P (gradients.starProjection_apply_mem f)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  have hp : ⟪f,P⟫ = ‖P‖^2 := sub_eq_zero.mp h
  have he : (∫ x in A.Ω, ⟪m x,Hd m x⟫) = -(Ms * ⟪f,P⟫) := by
    rw [← integral_indicator A.Ω_meas, L2.inner_def, ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [H m hm, hm.coeFn_toLp] with x hx he
    change Hd m x = -(Ms • P x) at hx
    change f x = A.Ω.indicator m x at he
    rw [he]
    by_cases hu : x ∈ A.Ω
    · simp [hu,hx,real_inner_smul_right]
    · simp [hu]
  unfold demagEnergy
  rw [he,hp]
  change -(μ₀ * Ms / 2) * -(Ms * ‖P‖ ^ 2) = μ₀ * Ms^2 / 2 * ‖P‖ ^ 2
  ring

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
