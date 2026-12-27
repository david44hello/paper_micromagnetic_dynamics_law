-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Vectors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

/-- The derivative of a unit representative on a line through the point. -/
def SpinDerivative (m v : Vec) : Prop :=
  ∃ f : ℝ → Vec, f 0 = m ∧ HasDerivAt f v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ = 1

lemma SpinDerivative.tangent_at {m v : Vec} (h : SpinDerivative m v) :
    ‖m‖ = 1 ∧ ⟪m, v⟫ = 0 := by
  obtain ⟨f, rfl, hf, hunit⟩ := h
  refine ⟨hunit.self_of_nhds, ?_⟩
  have hc : (fun t => ⟪f t, f t⟫) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    filter_upwards [hunit] with t ht
    rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have hz := ((hf.inner ℝ hf).congr_of_eventuallyEq hc.symm).unique (hasDerivAt_const _ _)
  rw [real_inner_comm (f 0) v] at hz
  linarith

/-- Force and response laws at every common point of differentiability of
unit line representatives. The components of the drift are arbitrary. -/
theorem gilbert_derivatives (m p : Vec) (X : Fin 3 → Vec) (u H pol : Vec)
    (α β γ d s μM : ℝ) (G : Vec)
    (ht : SpinDerivative m p) (hx : ∀ i, SpinDerivative m (X i))
    (hs : s * γ = μM) (hG : μM • tangent m H = -G)
    (h : Gilbert m p (∑ i, u i • X i) H pol α β γ d) :
    s • (J m p + α • p) + s • (J m (∑ i, u i • X i) + β • ∑ i, u i • X i) =
      -G - (μM*d) • J m pol ∧
    (u = 0 → d = 0 →
      (1 + α ^ 2) • p = (-γ) • J m H + (α * γ) • tangent m H ∧
      (1 + α ^ 2) * ‖p‖ ^ 2 = γ ^ 2 * ‖tangent m H‖ ^ 2) := by
  obtain ⟨hm, hp⟩ := ht.tangent_at
  have ha : ⟪m, ∑ i, u i • X i⟫ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, (hx i).tangent_at.2, mul_zero]
  constructor
  · rw [← smul_add, force_form _ _ _ _ _ _ _ _ _ hm hp ha h, smul_sub, smul_smul,
        smul_smul, ← mul_assoc, hs, hG]
  · rintro rfl rfl
    apply field_response m p H α γ hm hp
    simpa [Gilbert] using h

end MicromagneticDynamicsLaw
