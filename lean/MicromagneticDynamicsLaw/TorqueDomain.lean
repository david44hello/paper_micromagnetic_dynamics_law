-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Stray
public import MicromagneticDynamicsLaw.DynamicsBridgeFields

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

/-! Theorem 1.2(b) on an arbitrary measurable three-dimensional body.
No space-time continuity or wall geometry is used. -/

namespace Body

abbrev Exterior := Field (volume : Measure Vec)

variable {Ω : Set Vec} {z : Vec} {m : ℝ × Vec → Vec}

/-- Lift jointly measurable slices to a measurable L² curve, filling
the exceptional times with zero without imposing any pointwise bounds. -/
theorem lift {f : ℝ × Vec → Vec} {ν : Measure ℝ} (hf : Measurable f)
    (hi : ∀ᵐ t ∂ν, MemLp (fun x => f (t,x)) 2 (volume : Measure Vec)) :
    ∃ r : ℝ → Exterior, StronglyMeasurable r ∧
      ∀ᵐ t ∂ν, ∀ᵐ x, r t x = f (t,x) := by
  classical
  let bad := {t | ¬ MemLp (fun x => f (t,x)) 2 (volume : Measure Vec)}
  let N := toMeasurable ν bad
  have hn : ν N = 0 := (measure_toMeasurable (μ := ν) bad).trans (ae_iff.mp hi)
  let g : ℝ × Vec → Vec := (Prod.fst ⁻¹' Nᶜ).indicator f
  have hg : Measurable g :=
    hf.indicator (measurable_fst (measurableSet_toMeasurable ν bad).compl)
  have hs (t : ℝ) : MemLp (fun x => g (t,x)) 2 (volume : Measure Vec) := by
    by_cases ht : t ∈ N
    · simp [g,ht]
    · have hm : MemLp (fun x => f (t,x)) 2 (volume : Measure Vec) :=
        of_not_not fun h => ht (subset_toMeasurable ν bad h)
      simpa [g,ht] using hm
  let r : ℝ → Exterior := fun t => (hs t).toLp _
  refine ⟨r,?_,?_⟩
  · have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    have : SecondCountableTopology Exterior := Lp.SecondCountableTopology
    apply Dynamics.Bridge.measurable_dist_sq
    intro w
    have eq : (fun t => ‖r t - w‖ ^ 2) = fun t => ∫ x, ‖g (t,x) - w x‖ ^ 2 := by
      funext t
      rw [norm_formula]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (r t) w, (hs t).coeFn_toLp] with x hx he
      change r t x = _ at he
      rw [hx, Pi.sub_apply, he]
    rw [eq]
    have hm : StronglyMeasurable (fun p : ℝ × Vec => ‖g p - w p.2‖ ^ 2) :=
      (hg.stronglyMeasurable.sub ((Lp.stronglyMeasurable w).comp_measurable measurable_snd)).norm.pow _
    exact (hm.integral_prod_right' (ν := (volume : Measure Vec))).measurable
  · filter_upwards [show ∀ᵐ t ∂ν, t ∉ N from ae_iff.mpr (by simpa using hn)] with t ht
    filter_upwards [(hs t).coeFn_toLp] with x hx
    change r t x = _ at hx
    rw [hx]
    simp [g,ht]

def tilt (z : Vec) (m : ℝ × Vec → Vec) (p : ℝ × Vec) :=
  1 - ⟪z,m p⟫^2

def generator (Ω : Set Vec) (z : Vec) (m : ℝ × Vec → Vec) (p : ℝ × Vec) :=
  Ω.indicator (fun x => J z (m (p.1,x))) p.2

theorem generator_sq (hz : ‖z‖ = 1) {t : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict Ω, ‖m (t,x)‖ = 1) :
    ∀ᵐ x ∂volume.restrict Ω, ‖J z (m (t,x))‖ ^ 2 = tilt z m (t,x) := by
  filter_upwards [hu] with x hx
  rw [← real_inner_self_eq_norm_sq, J_inner _ _ _ hz, real_inner_self_eq_norm_sq, hx,
    one_pow, real_inner_comm z (m (t,x)), tilt, sq]

theorem generator_mem (hΩ : MeasurableSet Ω) (hz : ‖z‖ = 1) (hm : Measurable m)
    {t : ℝ} (hu : ∀ᵐ x ∂volume.restrict Ω, ‖m (t,x)‖ = 1)
    (hi : IntegrableOn (fun x => tilt z m (t,x)) Ω) :
    MemLp (fun x => generator Ω z m (t,x)) 2 (volume : Measure Vec) := by
  change MemLp (Ω.indicator (fun x => J z (m (t,x)))) 2 volume
  rw [memLp_indicator_iff_restrict hΩ.nullMeasurableSet]
  have hme : Measurable (fun x => J z (m (t,x))) := (J z).toContinuousLinearMap.continuous.measurable.comp
    (hm.comp (measurable_const.prodMk measurable_id))
  exact (memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr
    (hi.congr ((generator_sq hz hu).mono fun _ hx => hx.symm))

theorem generator_norm (hΩ : MeasurableSet Ω) (hz : ‖z‖ = 1) {t : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict Ω, ‖m (t,x)‖ = 1)
    {r : Exterior} (hr : ∀ᵐ x, r x = generator Ω z m (t,x)) :
    ‖r‖^2 = ∫ x in Ω, tilt z m (t,x) := by
  rw [norm_formula, ← integral_indicator hΩ]
  apply integral_congr_ae
  filter_upwards [hr, (ae_restrict_iff' hΩ).mp (generator_sq hz hu)] with x hx he
  rw [hx,generator]
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h,indicator_of_mem h,he h]
  · simp [h]

def transverse (z : Vec) (r : Exterior) :=
  -(J z).toContinuousLinearMap.compLpL 2 (volume : Measure Vec) r

theorem transverse_ae (hz : ‖z‖ = 1) {t : ℝ} {r : Exterior}
    (hr : ∀ᵐ x, r x = generator Ω z m (t,x)) :
    ∀ᵐ x, transverse z r x = Ω.indicator (fun y => tangent z (m (t,y))) x := by
  filter_upwards [hr, (J z).toContinuousLinearMap.coeFn_compLp r,
    Lp.coeFn_neg ((J z).toContinuousLinearMap.compLp r)] with x hx he hn
  change transverse z r x = _ at hn
  rw [hn, Pi.neg_apply, he]
  change -J z (r x) = _
  rw [hx, generator]
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h,indicator_of_mem h,J_sq _ _ hz,neg_neg]
  · simp [h]

theorem projection (K : Submodule ℝ Exterior) [K.HasOrthogonalProjection]
    (hz : ‖z‖ = 1) {t : ℝ} {r : Exterior}
    (hr : ∀ᵐ x, r x = generator Ω z m (t,x)) (c : ℝ) (hc : 0 ≤ c) :
    |c * ⟪r,K.starProjection (transverse z r)⟫| ≤ c / 2 * ‖r‖^2 := by
  let q : Spin (volume : Measure Vec) :=
    ⟨fun _ => z, aestronglyMeasurable_const, .of_forall fun _ => hz⟩
  have he : transverse z r = -(q.turn r) := by
    unfold transverse
    congr 1
    apply Lp.ext
    filter_upwards [(J z).toContinuousLinearMap.coeFn_compLp r, q.turn_ae r] with x hx hy
    exact hx.trans hy.symm
  have ht : q.Tangent r := by
    filter_upwards [hr] with x hx
    change ⟪z,r x⟫ = 0
    rw [hx,generator]
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h,real_inner_comm,J_orth_left]
    · simp [h]
  have hn : ‖r‖ = ‖transverse z r‖ := by
    rw [he,norm_neg]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (q.isometry r ht)).symm
  have h := (Projection.projection_torque K (transverse z r) r
    (by rw [he,inner_neg_right,q.orth,neg_zero]) hn).1
  rw [← hn] at h
  rw [abs_mul, abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_left h hc]

/-- The half bound and its averaged velocity form for arbitrary 3D bodies,
including unbounded ones. The two fields in the exterior projection are
the actual zero extensions. Their existence and torque integrability
follow from joint measurability and integrability of the transverse mass. -/
theorem averaged (K : Submodule ℝ Exterior) [K.HasOrthogonalProjection]
    (hΩ : MeasurableSet Ω) (hz : ‖z‖ = 1) (hm : Measurable m)
    {T A μ₀ Ms γe : ℝ} (hT : 0 < T) (ha : 0 < A)
    (hp : 0 < μ₀) (hs : 0 < Ms) (hg : 0 < γe)
    (hu : ∀ᵐ p ∂(volume.restrict (Ioc 0 T)).prod (volume.restrict Ω), ‖m p‖ = 1)
    (hi : Integrable (tilt z m) ((volume.restrict (Ioc 0 T)).prod (volume.restrict Ω))) :
    let mass := fun t => ∫ x in Ω, 1 - ⟪z,m (t,x)⟫^2
    let W := ((∫ t in Ioc 0 T, mass t) / T) / A
    ∃ r v : ℝ → Exterior, StronglyMeasurable r ∧ StronglyMeasurable v ∧
      let τ := fun t => μ₀ * Ms^2 * ⟪r t,K.starProjection (v t)⟫
      (∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (∀ᵐ x, r t x = Ω.indicator (fun y => J z (m (t,y))) x ∧
          v t x = Ω.indicator (fun y => tangent z (m (t,y))) x) ∧
        |τ t| ≤ μ₀ * Ms^2 / 2 * mass t) ∧
      IntegrableOn τ (Ioc 0 T) ∧
      |((∫ t in Ioc 0 T, τ t) / T) / (2*A*(Ms/γe))| ≤ (μ₀*γe)*Ms*W/4 := by
  intro mass W
  have hgen : Measurable (generator Ω z m) := by
    change Measurable ((Prod.snd ⁻¹' Ω).indicator (fun p : ℝ × Vec => J z (m p)))
    exact ((J z).toContinuousLinearMap.continuous.measurable.comp hm).indicator
      (measurable_snd hΩ)
  have hus := Measure.ae_ae_of_ae_prod hu
  obtain ⟨r,hr,he⟩ := lift (ν := volume.restrict (Ioc 0 T)) hgen
    ((hus.and hi.prod_right_ae).mono fun t ht => generator_mem hΩ hz hm ht.1 ht.2)
  let v := fun t => transverse z (r t)
  have hv : StronglyMeasurable v := by
    unfold v transverse
    exact (((J z).toContinuousLinearMap.compLpL 2 (volume : Measure Vec)).continuous.comp_stronglyMeasurable hr).neg
  let τ := fun t => μ₀ * Ms^2 * ⟪r t,K.starProjection (v t)⟫
  have ht : StronglyMeasurable τ :=
    stronglyMeasurable_const.mul (hr.inner (K.starProjection.continuous.comp_stronglyMeasurable hv))
  have hcap : ∀ᵐ t ∂volume.restrict (Ioc 0 T), |τ t| ≤ μ₀ * Ms^2 / 2 * mass t := by
    filter_upwards [hus, he] with t hunit hj
    have h := projection K hz hj (μ₀*Ms^2) (by positivity)
    rw [generator_norm hΩ hz hunit hj] at h
    exact h
  have hbound : IntegrableOn (fun t => μ₀ * Ms^2 / 2 * mass t) (Ioc 0 T) :=
    hi.integral_prod_left.const_mul _
  have hτ : IntegrableOn τ (Ioc 0 T) :=
    hbound.mono' ht.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hcap)
  refine ⟨r,v,hr,hv,?_,hτ,?_⟩
  · filter_upwards [he,hcap] with t hj hc
    exact ⟨hj.and (transverse_ae hz hj),hc⟩
  · have h : |∫ t in Ioc 0 T, τ t| ≤ μ₀ * Ms^2 / 2 * ∫ t in Ioc 0 T, mass t := by
      rw [← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono_ae hτ.abs hbound hcap)
    rw [abs_div,abs_div,abs_of_pos hT,abs_of_pos (by positivity : 0 < 2*A*(Ms/γe))]
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hT.le)
      (by positivity : 0 ≤ 2*A*(Ms/γe))).trans_eq ?_
    unfold W
    field_simp
    ring

end Body

end MicromagneticDynamicsLaw.Torque
