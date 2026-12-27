-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FlatLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Flat

open Set Real
open scoped ContDiff

variable {a : ℝ} (ha : 0 < a)

/-- A global derivative bound follows from compact support of the correction. -/
theorem derivative_bound : ∃ C : ℝ, ∀ z, ‖deriv (flatten ha) z‖ ≤ C := by
  let g := flatten ha - id
  have hk : HasCompactSupport g := by
    have hc : HasCompactSupport (correction ha) := (cap ha).hasCompactSupport.mul_right
    have hg : g = correction ha - (correction ha ∘ (-id)) := by
      funext z
      simp only [g,Pi.sub_apply,id_eq,flatten,Function.comp_apply,Pi.neg_apply]
      ring
    rw [hg]
    exact hc.sub (hc.comp_homeomorph (Homeomorph.neg _))
  have hs : ContDiff ℝ 1 g := ((smooth ha).sub contDiff_id).of_le (by simp)
  obtain ⟨C,hC⟩ := (hk.deriv : IsCompact (tsupport (deriv g))).exists_bound_of_continuousOn
    (hs.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0 + 1,fun z => ?_⟩
  have h1 : ‖deriv g z‖ ≤ max C 0 := by
    by_cases hz : z ∈ tsupport (deriv g)
    · exact (hC _ hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact le_max_right _ _
  have he : deriv (flatten ha) z = deriv g z + 1 := by
    rw [show g = flatten ha - id from rfl,deriv_sub ((smooth ha).differentiable (by simp) z)
      (differentiableAt_id),deriv_id,sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h1 (by simp))

theorem depth_derivative (d δ z x : ℝ) :
    deriv (fun w => twist d δ (flatten ha w) x) z =
      deriv (flatten ha) z • deriv (fun w => twist d δ w x) (flatten ha z) := by
  let f := fun w => twist d δ w x
  have ht : Differentiable ℝ f :=
    ((twist_smooth d δ).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
      (by simp)
  exact ((ht _).hasDerivAt.scomp z (((smooth ha).differentiable (by simp) z).hasDerivAt)).deriv

/-- The modified transverse profile and the two nonzero derivative columns
are integrable and square integrable. The longitudinal component is unchanged. -/
theorem finite {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {d : ℝ} (hd : 0 < d) (δ : ℝ) :
    finiteNorms (slab ν a) (fun q => twist d δ (flatten ha q.2.1) q.2.2) ∧
    finiteNorms (slab ν a) (fun q => deriv (twist d δ (flatten ha q.2.1)) q.2.2) ∧
    finiteNorms (slab ν a) (fun q => deriv (fun z => twist d δ (flatten ha z) q.2.2) q.2.1) := by
  have he := finite_envelope ν a hd
  have hs := sech_smooth.continuous
  have ht := tanh_smooth.continuous
  have hp : Continuous direction := by unfold direction; fun_prop
  have hf := (smooth ha).continuous
  have hc : ContDiff ℝ 1 (flatten ha) := (smooth ha).of_le (by simp)
  have hdf := hc.continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := derivative_bound ha
  refine ⟨he.dominated ?_ 1 ?_, he.dominated ?_ |1 / d| ?_,
    he.dominated ?_ (C * |1 / δ|) ?_⟩
  · exact (((neumann ha d δ).2.1.continuous).measurable.comp measurable_snd).aestronglyMeasurable
  · intro q
    rw [twist_factor, norm_mul, direction_norm, Complex.norm_real]
  · simp_rw [twist_dx]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro q
    rw [twist_dx, norm_mul, direction_norm, one_mul, Complex.norm_real, envelope,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, mul_comm _ |1 / d|]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_lt_one _).le) (abs_nonneg _)
  · simp_rw [depth_derivative, twist_dz]
    unfold envelope
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro q
    rw [depth_derivative, norm_smul,twist_dz]
    simp only [norm_mul, Complex.norm_I, direction_norm, one_mul, mul_one, Complex.norm_real]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul (hC _) _ (by positivity) ((norm_nonneg _).trans (hC 0))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sech_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sech_le_one _)

end MicromagneticDynamicsLaw.Fourier.Flat
