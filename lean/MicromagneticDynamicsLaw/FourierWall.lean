-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierPoisson

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

/-! # Theorem 1.2(c)(iv), the two-sheet Fourier field

Write a = h/2 and d = Δ. Planar vectors are encoded by x + i y, with
real inner product the planar dot product. Coordinates are (y,z,x).
The finite measure ν can be length measure on the periodic y circle.

* `sheetField_weak` proves the physical two-sheet equation on product tests.
* `interior_bound` allows an arbitrary L² exterior correction.
* `reference_exterior` treats a smooth reference with opposite end states.
* `twisted_limit` is the iterated configuration limit for the Fourier field.
-/

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

def longitudinal {Z : Type*} (a : ℝ) (f : ℝ → ℝ) (q : Z × ℝ × ℝ) : ℂ :=
  sheetField a f q.2.1 q.2.2

theorem longitudinal_eq (ν : Measure Y) [IsFiniteMeasure ν] (a : ℝ)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    longitudinal a f =ᵐ[slab ν a] reference a (realLine hf) := by
  have hz : ∀ᵐ q ∂slab ν a, q.2.1 ∈ Ioo (-a) a :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))
  filter_upwards [hz] with q hq
  rcases q with ⟨y, z, x⟩
  change sheetField a f z x = ((physical a (realLine hf) (z, x)).re : ℂ)
  rw [← sheetField_interior hi hf (Ioo_subset_Icc_self hq), sheetField_real]

theorem longitudinal_mem (ν : Measure Y) [IsFiniteMeasure ν] (a : ℝ)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    MemLp (longitudinal a f) 2 (slab ν a) :=
  (reference_mem ν _ _).ae_eq (longitudinal_eq ν a hi hf).symm

omit [MeasurableSpace Y] in
theorem longitudinal_odd (a : ℝ) (f : ℝ → ℝ) (y : Y) (z x : ℝ) :
    longitudinal a f (y, -z, x) = -longitudinal a f (y, z, x) :=
  sheetField_odd _ _ _ _

/-- The perturbation e can be the planar part of the L² gradient projection
of the excess perpendicular magnetization. Only its exterior L² property
is needed. C represents μ₀ Mₛ². -/
theorem interior_bound {a C : ℝ} (hC : 0 ≤ C)
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hc : HasCompactSupport (deriv r))
    {e m : Y × ℝ × ℝ → ℂ} {mz : Y × ℝ × ℝ → ℝ}
    (he : MemLp e 2 (ν.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))))
    (hm : AEStronglyMeasurable m (slab ν a))
    (hu : ∀ᵐ q ∂slab ν a, ‖m q‖ ^ 2 = 1 - mz q ^ 2)
    (hw : Integrable (fun q => 1 - mz q ^ 2) (slab ν a)) :
    let v := fun q => longitudinal a (deriv r) q + e q
    MemLp v 2 (slab ν a) ∧
    Integrable (fun q => ⟪Complex.I * m q, v q⟫) (slab ν a) ∧
    |C * (∫ q, ⟪Complex.I * m q, v q⟫ ∂slab ν a)| ≤
      C * √(∫ q, (1 - mz q ^ 2) ∂slab ν a) * √(∫ q, ‖v q‖ ^ 2 ∂slab ν a) := by
  have hd := hr.continuous_deriv le_rfl
  have hl := longitudinal_mem ν a (hd.integrable_of_hasCompactSupport hc)
    (hd.memLp_of_hasCompactSupport hc)
  have he' : MemLp e 2 (slab ν a) :=
    he.mono_measure (Measure.prod_mono le_rfl (Measure.prod_mono Measure.restrict_le_self le_rfl))
  exact ⟨hl.add he', torque_bound hC hm hu hw (hl.add he')⟩

/-- The same reference gives logarithmic energy growth above one face.
The statement also excludes physical L² on that half-space. -/
theorem reference_exterior {a : ℝ} (ha : 0 < a) {r : ℝ → ℝ}
    (hr : ContDiff ℝ 1 r) (hc : HasCompactSupport (deriv r))
    (hl : Tendsto r atBot (𝓝 1)) (ht : Tendsto r atTop (𝓝 (-1))) :
    let E := exteriorEnergy a (angular (deriv r))
    Tendsto (fun k => k * E k) (𝓝[>] 0) (𝓝 (2 * a ^ 2)) ∧
    (∃ b > 0, (∀ ε ∈ Ioc (0 : ℝ) b, a ^ 2 * log (b / ε) ≤ ∫ k in ε..b, E k) ∧
      Tendsto (fun ε => ∫ k in ε..b, E k) (𝓝[>] 0) atTop) ∧
    ¬ MemLp (Function.uncurry (sheetField a (deriv r))) 2
      ((volume.restrict (Ioi a)).prod volume) := by
  have hd := hr.continuous_deriv le_rfl
  have hi : Integrable (deriv r) := hd.integrable_of_hasCompactSupport hc
  have h₁ (x : ℝ) := (hr.differentiable one_ne_zero x).hasDerivAt
  obtain ⟨hae, hn⟩ := wall_exterior ha h₁ hi (hd.memLp_of_hasCompactSupport hc) hl ht
  have hq : ‖angular (deriv r) 0‖ = 2 := by
    rw [angular_zero, integral_of_hasDerivAt_of_tendsto h₁ hi hl ht,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hne : angular (deriv r) 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have hlog := exterior_log ha (angular_cont hi) hne
  rw [hq, show a ^ 2 * 2 ^ 2 / 4 = a ^ 2 by ring] at hlog
  exact ⟨hae, hlog, hn⟩

def normal (d x : ℝ) := -tanh (x / d)

def twist (d δ z x : ℝ) : ℂ :=
  ↑(sech (z / δ) * envelope d x) + ↑(tanh (z / δ) * envelope d x) * Complex.I

theorem wall_unit (d δ z x : ℝ) : ‖twist d δ z x‖ ^ 2 + normal d x ^ 2 = 1 := by
  rw [twist, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  exact twisted_unit _ _

theorem normal_deriv (d : ℝ) : deriv (normal d) = -charge d :=
  funext fun x => (wall_derivative d x).deriv

theorem twist_cont (d δ : ℝ) : Continuous (Function.uncurry (twist d δ)) := by
  have h : Continuous sech := continuous_cosh.inv₀ fun x => (cosh_pos x).ne'
  have ht := continuous_twist δ
  unfold Function.uncurry twist envelope
  exact (Complex.continuous_ofReal.comp
    ((h.comp (continuous_fst.div_const _)).mul (h.comp (continuous_snd.div_const _)))).add
      ((Complex.continuous_ofReal.comp
        ((ht.comp continuous_fst).mul (h.comp (continuous_snd.div_const _)))).mul continuous_const)

theorem wall_mass_integrable (ν : Measure Y) [IsFiniteMeasure ν] (a : ℝ)
    {d : ℝ} (hd : 0 < d) :
    Integrable (fun q => 1 - (normal d q.2.2) ^ 2) (slab ν a) := by
  have h : Integrable (fun x => 1 - (normal d x) ^ 2) := by
    simp only [normal, neg_sq, ← sech_sq]
    exact (envelope_L2 hd).integrable_sq
  exact (h.comp_snd (film a)).comp_snd ν

theorem wall_mass_slab (ν : Measure Y) [IsFiniteMeasure ν] {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) :
    (∫ q, 1 - (normal d q.2.2) ^ 2 ∂slab ν a) = ν.real univ * (2 * a * (2 * d)) := by
  have h : Integrable (fun x => 1 - (normal d x) ^ 2) := by
    simp only [normal, neg_sq, ← sech_sq]
    exact (envelope_L2 hd).integrable_sq
  rw [slab, integral_prod _ ((h.comp_snd (film a)).comp_snd ν)]
  dsimp only
  rw [integral_const, smul_eq_mul,
    integral_prod _ (h.comp_snd (film a)), ← wallMass_eq ha hd]
  rfl

def torqueDensity (a d δ : ℝ) (p : ℝ × ℝ) :=
  ⟪Complex.I * twist d δ p.1 p.2, sheetField a (deriv (normal d)) p.1 p.2⟫

def torqueII (ν : Measure Y) (C a d δ : ℝ) :=
  C * ∫ q, torqueDensity a d δ q.2 ∂slab ν a

theorem torqueDensity_integrable (a δ : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (torqueDensity a d δ) ((film a).prod volume) := by
  have h₁ : Integrable (deriv (normal d)) := by rw [normal_deriv]; exact (charge_L1 hd).neg
  have h₂ : MemLp (deriv (normal d)) 2 := by rw [normal_deriv]; exact (charge_L2 hd).neg
  have hs : MemLp (Function.uncurry (sheetField a (deriv (normal d)))) 2
      ((film a).prod volume) := by
    apply (physical_mem a (realLine h₂)).ae_eq
    have hz : ∀ᵐ q ∂(film a).prod (volume : Measure ℝ), q.1 ∈ Ioo (-a) a :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hz] with q hq
    exact (sheetField_interior h₁ h₂ (Ioo_subset_Icc_self hq) q.2).symm
  have hm : MemLp (Function.uncurry (twist d δ)) 2 ((film a).prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm (twist_cont d δ).aestronglyMeasurable).mpr
    refine ((envelope_L2 hd).integrable_sq.comp_snd (film a)).congr ?_
    filter_upwards with q
    exact (sech_sq (q.2 / d)).trans (by
      have he := wall_unit d δ q.1 q.2
      rw [normal, neg_sq] at he
      exact (eq_sub_of_add_eq he).symm)
  exact (field_pair (hm.const_mul Complex.I) hs).1

theorem torqueDensity_eq (a d δ z x : ℝ) :
    torqueDensity a d δ (z, x) = -(tanh (z / δ) * envelope d x) *
      (sheetField a (deriv (normal d)) z x).re := by
  let v := sheetField a (deriv (normal d)) z x
  change (v * (starRingEnd ℂ) (Complex.I * twist d δ z x)).re = _ * v.re
  have he : (v.re : ℂ) = v := sheetField_real _ _ _ _
  conv_lhs => rw [← he]
  simp [twist, mul_comm, -Complex.ofReal_tanh]

theorem realLine_neg {g : ℝ → ℝ} (hg : MemLp g 2) : realLine hg.neg = -realLine hg := by
  apply Lp.ext
  filter_upwards [(hg.ofReal (K := ℂ)).coeFn_toLp, (hg.neg.ofReal (K := ℂ)).coeFn_toLp,
    Lp.coeFn_neg (realLine hg)] with x hx hx' he
  rw [he, Pi.neg_apply, realLine, realLine, hx, hx']
  simp

theorem torqueII_eq (ν : Measure Y) [IsFiniteMeasure ν] (C a δ : ℝ) {d : ℝ} (hd : 0 < d) :
    torqueII ν C a d δ = wallTorque (C * ν.real univ) a δ hd := by
  have hi := torqueDensity_integrable a δ hd
  rw [torqueII, slab, integral_prod _ (hi.comp_snd ν)]
  dsimp only
  rw [integral_const, smul_eq_mul,
    integral_prod _ hi, wallTorque, mul_assoc]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hz' := Ioo_subset_Icc_self hz
  apply integral_congr_ae
  filter_upwards [physical_slice (-realLine (charge_L2 hd)) hz'] with x hx
  rw [torqueDensity_eq, normal_deriv, sheetField_interior (charge_L1 hd).neg
    (charge_L2 hd).neg hz', realLine_neg, hx]

/-- Torque divided by μ₀ Mₛ² times the transverse mass, at physical
thickness h, wall width d and twist scale δ. -/
def ratio (ν : Measure Y) (C h d δ : ℝ) :=
  torqueII ν C (h / 2) d δ /
    (C * ∫ q, 1 - normal d q.2.2 ^ 2 ∂slab ν (h / 2))

theorem ratio_denominator_pos [NeZero ν] {C h d : ℝ}
    (hC : 0 < C) (hh : 0 < h) (hd : 0 < d) :
    0 < C * ∫ q, 1 - normal d q.2.2 ^ 2 ∂slab ν (h / 2) := by
  rw [wall_mass_slab ν (by positivity) hd]
  exact mul_pos hC (mul_pos measureReal_univ_pos (by positivity))

theorem ratio_twist_limit (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν] {C h d : ℝ}
    (hC : 0 < C) (hh : 0 < h) (hd : 0 < d) :
    Tendsto (ratio ν C h d) (𝓝[>] 0) (𝓝 (scaledRatio (h / d))) := by
  have ha : 0 < h / 2 := by positivity
  have ht := smooth_wall_limit (mul_pos hC (measureReal_univ_pos (μ := ν))) ha hd
  rw [signRatio_eq ha hd, show 2 * (h / 2) = h by ring] at ht
  refine ht.congr' (Eventually.of_forall fun δ => ?_)
  rw [ratio, torqueII_eq ν _ _ _ hd, wall_mass_slab ν ha hd, wallMass_eq ha hd, mul_assoc]

/-- Theorem 1.2(c)(iv) for the explicitly constructed Fourier field.
The inner limit is δ → 0⁺ at fixed positive h and d. The outer limit
allows arbitrary positive h and d with h/d → ∞. -/
theorem twisted_limit (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    {ι : Type*} {l : Filter ι} {C : ℝ} (hC : 0 < C) {h d : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 < d i) (hR : Tendsto (fun i => h i / d i) l atTop) :
    Tendsto (fun i => limUnder (𝓝[>] 0) (ratio ν C (h i) (d i))) l (𝓝 (log 2)) := by
  exact (scaledRatio_limit.comp hR).congr' (Eventually.of_forall fun i =>
    (ratio_twist_limit ν hC (hh i) (hd i)).limUnder_eq.symm)

/-! ## An L¹ excess and the gradient projection

The only property of the gradient subspace used here is the existence
of its orthogonal projection. In particular the argument is independent of
the choice of realization of the periodic gradient subspace. -/

abbrev ambient (ν : Measure Y) := ν.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))

def region (Z : Type*) (a : ℝ) : Set (Z × ℝ × ℝ) := univ ×ˢ (Ioo (-a) a ×ˢ univ)

theorem slab_restrict (ν : Measure Y) [IsFiniteMeasure ν] (a : ℝ) :
    (ambient ν).restrict (region Y a) = slab ν a := by
  unfold ambient region slab film
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_univ]

def excess {Z : Type*} (r : ℝ → ℝ) (mz : Z × ℝ × ℝ → ℝ) (q : Z × ℝ × ℝ) :=
  mz q - r q.2.2

theorem unit_normal_le {v : ℂ} {t : ℝ} (h : ‖v‖ ^ 2 = 1 - t ^ 2) : |t| ≤ 1 := by
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖v‖], by nlinarith [sq_nonneg ‖v‖]⟩

omit [IsFiniteMeasure ν] in
theorem excess_mem {a : ℝ} {r : ℝ → ℝ} {mz : Y × ℝ × ℝ → ℝ} {m : Y × ℝ × ℝ → ℂ}
    (hr : ∀ x, |r x| ≤ 1) (hu : ∀ᵐ q ∂slab ν a, ‖m q‖ ^ 2 = 1 - mz q ^ 2)
    (hL : Integrable (excess r mz) (slab ν a)) :
    MemLp (excess r mz) 2 (slab ν a) := by
  apply (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mpr
  simp only [sq]
  apply hL.bdd_mul (c := 2) hL.aestronglyMeasurable
  filter_upwards [hu] with q hq
  rw [Real.norm_eq_abs, excess]
  exact (abs_sub _ _).trans (by linarith [unit_normal_le hq, hr q.2.2])

theorem transverse_mass {a : ℝ} {r : ℝ → ℝ} {mz : Y × ℝ × ℝ → ℝ} {m : Y × ℝ × ℝ → ℂ}
    (hc : Continuous r) (hr : ∀ x, |r x| ≤ 1)
    (hEnd : HasCompactSupport (fun x => 1 - r x ^ 2))
    (hu : ∀ᵐ q ∂slab ν a, ‖m q‖ ^ 2 = 1 - mz q ^ 2)
    (hL : Integrable (excess r mz) (slab ν a)) :
    Integrable (fun q => 1 - mz q ^ 2) (slab ν a) := by
  have hi : Integrable (fun x => 1 - r x ^ 2) :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport hEnd
  have h₁ := (hi.comp_snd (film a)).comp_snd ν
  have hm : AEStronglyMeasurable (fun q : Y × ℝ × ℝ => r q.2.2) (slab ν a) :=
    (hc.measurable.comp measurable_snd.snd).aestronglyMeasurable
  have hs : AEStronglyMeasurable (fun q => mz q + r q.2.2) (slab ν a) := by
    have he := (hL.aestronglyMeasurable.add hm).add hm
    simpa only [Pi.add_def, excess, sub_add_cancel] using he
  have hb : ∀ᵐ q ∂slab ν a, ‖mz q + r q.2.2‖ ≤ 2 := by
    filter_upwards [hu] with q hq
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [unit_normal_le hq, hr q.2.2])
  apply (h₁.sub (hL.bdd_mul hs hb)).congr
  filter_upwards with q
  simp only [Pi.sub_apply, excess]
  ring

abbrev Vec3 := WithLp 2 (ℂ × ℝ)
abbrev Space (ν : Measure Y) := Lp Vec3 2 (ambient ν)

/-- Zero-extended normal excess vector. -/
def source {Z : Type*} (a : ℝ) (r : ℝ → ℝ) (mz : Z × ℝ × ℝ → ℝ) (q : Z × ℝ × ℝ) :
    Vec3 := WithLp.toLp 2 (0, (region Z a).indicator (excess r mz) q)

theorem source_mem {a : ℝ} {r : ℝ → ℝ} {mz : Y × ℝ × ℝ → ℝ}
    (he : MemLp (excess r mz) 2 (slab ν a)) :
    MemLp (source a r mz) 2 (ambient ν) := by
  apply memLp_prodLp_iff.mpr
  constructor
  · exact MemLp.zero
  · change MemLp ((region Y a).indicator (excess r mz)) 2 (ambient ν)
    have hs : MeasurableSet (region Y a) :=
      MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ)
    rw [memLp_indicator_iff_restrict hs.nullMeasurableSet, slab_restrict]
    exact he

/-- Interior field and torque bound for an arbitrary orthogonally projected
normal excess. The reference is C¹, constant at the ends with values ±1.
Only the longitudinal L¹ excess is needed beyond the unit constraint. -/
theorem projected_bound {a C : ℝ} (hC : 0 ≤ C)
    (G : Submodule ℝ (Space ν)) [G.HasOrthogonalProjection]
    {r : ℝ → ℝ} (hc : ContDiff ℝ 1 r) (hr : ∀ x, |r x| ≤ 1)
    (hd : HasCompactSupport (deriv r)) (hEnd : HasCompactSupport (fun x => 1 - r x ^ 2))
    {m : Y × ℝ × ℝ → ℂ} {mz : Y × ℝ × ℝ → ℝ}
    (hm : AEStronglyMeasurable m (slab ν a))
    (hu : ∀ᵐ q ∂slab ν a, ‖m q‖ ^ 2 = 1 - mz q ^ 2)
    (hL : Integrable (excess r mz) (slab ν a)) :
    let w : Space ν := (source_mem (excess_mem hr hu hL)).toLp _
    let v := fun q => longitudinal a (deriv r) q + (G.starProjection w q).fst
    MemLp v 2 (slab ν a) ∧
    Integrable (fun q => ⟪Complex.I * m q, v q⟫) (slab ν a) ∧
    |C * (∫ q, ⟪Complex.I * m q, v q⟫ ∂slab ν a)| ≤
      C * √(∫ q, (1 - mz q ^ 2) ∂slab ν a) * √(∫ q, ‖v q‖ ^ 2 ∂slab ν a) := by
  intro w
  exact interior_bound hC hc hd (Lp.memLp (G.starProjection w)).prodLp_fst hm hu
    (transverse_mass hc.continuous hr hEnd hu hL)

/-- The contraction with the lateral factor included, in squared-norm form. -/
theorem slab_contraction (ν : Measure Y) [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    (∫ q, ‖longitudinal a f q‖ ^ 2 ∂slab ν a) ≤
      a ^ 2 * (∫ q, ‖f q.2.2‖ ^ 2 ∂slab ν a) := by
  let v := realLine hf
  have he : (∫ q, ‖longitudinal a f q‖ ^ 2 ∂slab ν a) =
      ν.real univ * (∫ q, ‖physical a v q‖ ^ 2 ∂(film a).prod volume) := by
    have hp := (memLp_two_iff_integrable_sq_norm
      (physical_mem a v).aestronglyMeasurable).mp (physical_mem a v)
    have hq : (∫ q, ‖physical a v q.2‖ ^ 2 ∂slab ν a) =
        ν.real univ * (∫ q, ‖physical a v q‖ ^ 2 ∂(film a).prod volume) := by
      rw [slab, integral_prod _ (hp.comp_snd ν)]
      dsimp only
      rw [integral_const, smul_eq_mul]
    rw [← hq]
    apply integral_congr_ae
    have hz : ∀ᵐ q ∂slab ν a, q.2.1 ∈ Ioo (-a) a :=
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))
    filter_upwards [hz] with q hq
    rw [longitudinal, sheetField_interior hi hf (Ioo_subset_Icc_self hq)]
  have h₁ : (∫ x, ‖f x‖ ^ 2) = ‖v‖ ^ 2 := by
    refine Eq.trans ?_ (field_energy (hf.ofReal (K := ℂ)))
    apply integral_congr_ae
    filter_upwards with x
    change ‖f x‖ ^ 2 = ‖(f x : ℂ)‖ ^ 2
    rw [Complex.norm_real]
  have h₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [he, slab, integral_prod _ ((h₂.comp_snd (film a)).comp_snd ν)]
  dsimp only
  rw [integral_const, smul_eq_mul, integral_prod _ (h₂.comp_snd (film a))]
  dsimp only
  rw [h₁, film, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (physical_energy ha v) measureReal_nonneg).trans_eq ?_
  ring

open scoped ContDiff

theorem sech_smooth : ContDiff ℝ ∞ sech :=
  Real.contDiff_cosh.inv (fun x => (cosh_pos x).ne')

theorem tanh_smooth : ContDiff ℝ ∞ tanh := by
  rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (cosh_pos x).ne')

theorem normal_smooth (d : ℝ) : ContDiff ℝ ∞ (normal d) := by
  have ht := tanh_smooth
  unfold normal
  fun_prop

theorem twist_smooth (d δ : ℝ) : ContDiff ℝ ∞ (Function.uncurry (twist d δ)) := by
  have ht := tanh_smooth
  have hs := sech_smooth
  have ho : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  unfold Function.uncurry twist envelope
  fun_prop

/-- For any fixed positive width, all sufficiently thick films have
finite positive twist scales with normalized torque strictly above 1/2. -/
theorem eventually_above_half (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ h in atTop, 0 < h ∧ ∀ᶠ δ in 𝓝[>] 0, 0 < δ ∧ 1 / 2 < ratio ν C h d δ := by
  have ht : Tendsto (fun h => scaledRatio (h / d)) atTop (𝓝 (log 2)) :=
    scaledRatio_limit.comp (tendsto_id.atTop_div_const hd)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (lt_mem_nhds half_lt_log_two)] with h hh he
  refine ⟨hh, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (ratio_twist_limit ν hC hh hd).eventually
    (lt_mem_nhds he)] with δ hδ hq using ⟨hδ, hq⟩

/-- The complex number encoding the rotating transverse unit direction. -/
def direction (z : ℝ) : ℂ := ↑(sech z) + ↑(tanh z) * Complex.I

theorem direction_norm (z : ℝ) : ‖direction z‖ = 1 := by
  rw [direction, Complex.norm_add_mul_I, sech_sq, sub_add_cancel, sqrt_one]

theorem twist_factor (d δ z x : ℝ) :
    twist d δ z x = direction (z / δ) * ↑(envelope d x) := by
  simp only [twist, direction, Complex.ofReal_mul]
  ring

theorem sech_deriv (x : ℝ) : HasDerivAt sech (-tanh x * sech x) x := by
  unfold sech
  convert (hasDerivAt_cosh x).inv (cosh_pos x).ne' using 1
  rw [tanh_eq_sinh_div_cosh]
  ring

theorem direction_deriv (z : ℝ) :
    HasDerivAt direction (Complex.I * ↑(sech z) * direction z) z := by
  have h := (sech_deriv z).ofReal_comp.add ((tanh_deriv z).ofReal_comp.mul_const Complex.I)
  convert! h using 1
  simp only [direction, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  linear_combination (↑(sech z) * ↑(tanh z)) * Complex.I_sq

theorem twist_dx (d δ z x : ℝ) :
    deriv (twist d δ z) x = direction (z / δ) * ↑(-tanh (x / d) * sech (x / d) * (1 / d)) := by
  have h := ((sech_deriv (x / d)).comp x ((hasDerivAt_id' x).div_const d)).ofReal_comp
  have he : twist d δ z = fun y => direction (z / δ) * ↑(envelope d y) :=
    funext (twist_factor _ _ _)
  rw [he]
  exact (h.const_mul _).deriv

theorem twist_dz (d δ z x : ℝ) :
    deriv (fun w => twist d δ w x) z =
      (Complex.I * ↑(sech (z / δ)) * direction (z / δ) * ↑((1 : ℝ) / δ)) * ↑(envelope d x) := by
  have h := ((direction_deriv (z / δ)).scomp z ((hasDerivAt_id' z).div_const δ)).mul_const
    (↑(envelope d x) : ℂ)
  simp_rw [twist_factor]
  refine h.deriv.trans ?_
  rw [Complex.real_smul]
  ring

/-- Simultaneous L¹ and L² control. -/
def finiteNorms {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (v : X → E) := Integrable v μ ∧ MemLp v 2 μ

theorem finite_envelope (ν : Measure Y) [IsFiniteMeasure ν] (a : ℝ)
    {d : ℝ} (hd : 0 < d) : finiteNorms (slab ν a) (fun q => envelope d q.2.2) := by
  have hi := ((envelope_L1 hd).comp_snd (film a)).comp_snd ν
  exact ⟨hi, (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    (((envelope_L2 hd).integrable_sq.comp_snd (film a)).comp_snd ν)⟩

theorem finiteNorms.dominated {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure X} {f : X → E} {g : X → F}
    (hf : finiteNorms μ f) (hm : AEStronglyMeasurable g μ) (C : ℝ)
    (hb : ∀ x, ‖g x‖ ≤ C * ‖f x‖) : finiteNorms μ g :=
  ⟨(hf.1.norm.const_mul C).mono' hm (Eventually.of_forall hb),
    hf.2.of_le_mul hm (Eventually.of_forall hb)⟩

/-- The transverse components and their x and z derivatives, and the
longitudinal derivative of m_z, all have finite L¹ and L² norms. -/
theorem twisted_finite (ν : Measure Y) [IsFiniteMeasure ν] (a d δ : ℝ) (hd : 0 < d) :
    finiteNorms (slab ν a) (fun q => twist d δ q.2.1 q.2.2) ∧
    finiteNorms (slab ν a) (fun q => deriv (twist d δ q.2.1) q.2.2) ∧
    finiteNorms (slab ν a) (fun q => deriv (fun z => twist d δ z q.2.2) q.2.1) ∧
    finiteNorms (slab ν a) (fun q => deriv (normal d) q.2.2) := by
  have he := finite_envelope ν a hd
  have hs := sech_smooth.continuous
  have ht := tanh_smooth.continuous
  have hp : Continuous direction := by unfold direction; fun_prop
  refine ⟨he.dominated ?_ 1 ?_, he.dominated ?_ |1 / d| ?_,
    he.dominated ?_ |1 / δ| ?_, he.dominated ?_ |1 / d| ?_⟩
  · exact ((twist_cont d δ).measurable.comp measurable_snd).aestronglyMeasurable
  · intro q
    rw [twist_factor, norm_mul, direction_norm, Complex.norm_real]
  · simp_rw [twist_dx]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro q
    rw [twist_dx, norm_mul, direction_norm, one_mul, Complex.norm_real, envelope,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, mul_comm _ |1 / d|]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_lt_one _).le) (abs_nonneg _)
  · simp_rw [twist_dz]
    unfold envelope
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro q
    rw [twist_dz]
    simp only [norm_mul, Complex.norm_I, direction_norm, one_mul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sech_pos _)]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (sech_le_one _)
  · simp_rw [normal_deriv]
    unfold charge
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · intro q
    rw [normal_deriv, Pi.neg_apply, norm_neg, charge, envelope, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div, abs_of_pos (sech_pos _), abs_of_nonneg (sq_nonneg _),
      abs_div, abs_one, abs_of_pos hd, div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (sech_pos _).le (sech_le_one _) (by norm_num)) (by positivity)

/-- The remaining longitudinal excess is integrable since the wall and
reference have the same two ends. -/
theorem normal_excess_L1 {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    {r : ℝ → ℝ} (hc : Continuous r) (hr : ∀ x, |r x| ≤ 1)
    (hl : ∀ x < -R, r x = 1) (ht : ∀ x > R, r x = -1) :
    Integrable (fun x => normal d x - r x) := by
  have hb : Integrable ((Icc (-R) R).indicator fun _ : ℝ => (2 : ℝ)) :=
    (integrableOn_const (measure_Icc_lt_top (a := -R) (b := R)).ne).integrable_indicator
      measurableSet_Icc
  refine ((envelope_L2 hd).integrable_sq.add hb).mono'
    (((normal_smooth d).continuous.sub hc).aestronglyMeasurable) ?_
  have hv (t : ℝ) (ht : 0 ≤ t) : 0 ≤ tanh t := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr ht) (cosh_pos _).le
  filter_upwards with x
  rw [Real.norm_eq_abs, Pi.add_apply, normal, envelope, sech_sq]
  have h := abs_lt.mp (abs_tanh_lt_one (x / d))
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx]
    exact (abs_sub _ _).trans (by
      rw [abs_neg]
      nlinarith [(abs_tanh_lt_one (x / d)).le, hr x, Real.tanh_sq_lt_one (x / d)])
  rw [indicator_of_notMem hx, add_zero]
  rcases (not_and_or.mp (mt mem_Icc.mpr hx)) with h₁ | h₂
  · have hn : tanh (x / d) ≤ 0 := by
      have hh := hv (-(x / d)) (neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
      rwa [tanh_neg, neg_nonneg] at hh
    rw [hl x (by linarith), abs_of_nonpos (by linarith)]
    nlinarith [h.1]
  · have hp := hv (x / d) (div_nonneg (by linarith) hd.le)
    rw [ht x (by linarith), abs_of_nonneg (by linarith)]
    nlinarith [h.2]

theorem finiteNorms.sub {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f g : X → E} (hf : finiteNorms μ f) (hg : finiteNorms μ g) :
    finiteNorms μ (fun q => f q - g q) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem finiteNorms.lift {E : Type*} [NormedAddCommGroup E] (ν : Measure Y)
    [IsFiniteMeasure ν] (a : ℝ) {f : ℝ → E} (hf : finiteNorms volume f) :
    finiteNorms (slab ν a) (fun q => f q.2.2) := by
  have hi := (hf.1.comp_snd (film a)).comp_snd ν
  have h₂ := (memLp_two_iff_integrable_sq_norm hf.2.aestronglyMeasurable).mp hf.2
  exact ⟨hi, (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
    ((h₂.comp_snd (film a)).comp_snd ν)⟩

/-- Componentwise L¹ and L² excess, relative to a compactly supported
transverse reference and an eventually constant perpendicular reference.
Together with `twisted_finite` this deals with the tails of the smooth family. -/
theorem twisted_excess (ν : Measure Y) [IsFiniteMeasure ν] (a δ : ℝ)
    {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    {p : ℝ → ℂ} (hp : Continuous p) (hp' : HasCompactSupport p)
    {r : ℝ → ℝ} (hc : Continuous r) (hr : ∀ x, |r x| ≤ 1)
    (hl : ∀ x < -R, r x = 1) (ht : ∀ x > R, r x = -1) :
    finiteNorms (slab ν a) (fun q => twist d δ q.2.1 q.2.2 - p q.2.2) ∧
    finiteNorms (slab ν a) (fun q => normal d q.2.2 - r q.2.2) := by
  have h₁ : finiteNorms volume p :=
    ⟨hp.integrable_of_hasCompactSupport hp', hp.memLp_of_hasCompactSupport hp'⟩
  have h₂ : Integrable (excess r (fun q => normal d q.2.2)) (slab ν a) :=
    ((normal_excess_L1 hd hR hc hr hl ht).comp_snd (film a)).comp_snd ν
  have hu : ∀ᵐ q ∂slab ν a, ‖twist d δ q.2.1 q.2.2‖ ^ 2 = 1 - normal d q.2.2 ^ 2 :=
    Eventually.of_forall fun _ => eq_sub_of_add_eq (wall_unit _ _ _ _)
  exact ⟨(twisted_finite ν a d δ hd).1.sub (h₁.lift ν a), h₂, excess_mem hr hu h₂⟩

/-- The y component has nonvanishing normal derivative at both faces
for positive twist scale. Thus the finite-scale test family does not
satisfy homogeneous Neumann conditions there. -/
theorem twist_y_deriv_pos (d z x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < deriv (fun w => (twist d δ w x).im) z := by
  have he : (fun w => (twist d δ w x).im) =
      fun w => tanh (w / δ) * envelope d x := by
    ext w
    simp [twist, -Complex.ofReal_tanh]
  have ht := ((tanh_deriv (z / δ)).comp z ((hasDerivAt_id' z).div_const δ)).mul_const
    (envelope d x)
  rw [he]
  exact ht.deriv.symm ▸ mul_pos (mul_pos (pow_pos (sech_pos _) _) (one_div_pos.mpr hδ))
    (sech_pos _)

/-- A unit lateral cell and unit wall width already give finite parameters
with cross-term ratio greater than 1/2. -/
example : ∃ h δ : ℝ, 0 < h ∧ 0 < δ ∧
    1 / 2 < ratio (volume.restrict (Ioo (0 : ℝ) 1)) 1 h 1 δ := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  have : NeZero ν := by
    constructor
    intro he
    have hp : ν.real univ = 1 := by
      simp [ν, Measure.real, Real.volume_Ioo]
    simp [he] at hp
  obtain ⟨h, hh, he⟩ := (eventually_above_half ν zero_lt_one zero_lt_one).exists
  obtain ⟨δ, hδ, hq⟩ := he.exists
  exact ⟨h, δ, hh, hδ, hq⟩

end MicromagneticDynamicsLaw.Fourier
