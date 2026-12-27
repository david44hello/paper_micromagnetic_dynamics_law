-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ZeemanLocalTime

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ZeemanLocal
open MeasureTheory Filter Topology Set MicromagneticDynamicsLaw.Dynamics
open scoped RealInnerProductSpace

variable {m : Event → Spin} {h R : ℝ} {B ref : Spin}

/-! ## The two time hypotheses on the infinite slab -/

/-- At each time, boundedness of a unit spin upgrades L¹ excess to L² excess. -/
theorem excess_square (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    (hi : IntegrableOn (fun p => m (t,p) - ref) (slab h)) :
    MemLp (fun p => m (t,p) - ref) 2 (volume.restrict (slab h)) := by
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (1+‖ref‖)).mono' (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards [ae_restrict_mem (slab_measurable h)] with p hp
  have le := norm_sub_le (m (t,p)) ref
  rw [H.unit (t,p) ⟨ht,hp⟩] at le
  change ‖‖m (t,p) - ref‖ ^ 2‖ ≤ (1+‖ref‖) * ‖m (t,p) - ref‖
  rw [norm_pow,norm_norm,sq]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

/-- One integrable spatial function bounds the squared excess simultaneously
at every time. Only the initial excess and the time action enter this estimate. -/
theorem excess_majorant (H : SmoothSlab m h 0 R)
    (h0 : MemLp (fun p => m (0,p) - ref) 2 (volume.restrict (slab h)))
    (hv : MemLp (D T m) 2 (window h 0 R)) :
    ∃ g : Space → ℝ, IntegrableOn g (slab h) ∧
      ∀ t ∈ Icc 0 R, ∀ p ∈ slab h, ‖m (t,p) - ref‖ ^ 2 ≤ g p := by
  have hi := ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).integral_prod_right
  have hj := (memLp_two_iff_integrable_sq_norm h0.aestronglyMeasurable).mp h0
  refine ⟨_, (hi.const_mul (2*R)).add (hj.const_mul 2), ?_⟩
  intro t ht p hp
  change ‖m (t,p) - ref‖ ^ 2 ≤
    2*R * (∫ s in Icc 0 R, ‖D T m (s,p)‖ ^ 2) + 2 * ‖m (0,p) - ref‖ ^ 2
  have hd : ‖m (t,p) - ref‖ ≤ ‖m (t,p) - m (0,p)‖ + ‖m (0,p) - ref‖ :=
    by simpa only [dist_eq_norm] using dist_triangle (m (t,p)) (m (0,p)) ref
  nlinarith [trace_bound H ht hp, sq_nonneg (‖m (t,p) - m (0,p)‖ - ‖m (0,p) - ref‖),
    pow_le_pow_left₀ (norm_nonneg _) hd 2]

/-- An L² scalar amplitude may weight the excess without losing space-time L². -/
theorem weighted_excess (H : SmoothSlab m h 0 R)
    (h0 : MemLp (fun p => m (0,p) - ref) 2 (volume.restrict (slab h)))
    (hv : MemLp (D T m) 2 (window h 0 R)) {c : ℝ → ℝ}
    (hc : MemLp c 2 (volume.restrict (Icc 0 R))) :
    MemLp (fun q : Event => c q.1 • (m q - ref)) 2 (window h 0 R) := by
  obtain ⟨g,hg,hbound⟩ := excess_majorant H h0 hv
  have hm : AEStronglyMeasurable (fun q => m q - ref) (window h 0 R) := by
    rw [window,Measure.prod_restrict]
    have hcont : ContinuousOn (fun q => m q - ref) (cylinder h 0 R) :=
      fun q hq => ((H.smooth q hq).continuousAt.sub continuousAt_const).continuousWithinAt
    exact hcont.aestronglyMeasurable (cylinder_closed h 0 R).measurableSet
  have hw : AEStronglyMeasurable (fun q : Event => c q.1 • (m q - ref)) (window h 0 R) :=
    hc.aestronglyMeasurable.comp_fst.smul hm
  have hi := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc
  rw [memLp_two_iff_integrable_sq_norm hw]
  apply (hi.mul_prod hg).mono' (hw.norm.pow 2)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (cylinder_closed h 0 R).measurableSet] with q hq
  change ‖‖c q.1 • (m q - ref)‖ ^ 2‖ ≤ ‖c q.1‖ ^ 2 * g q.2
  rw [norm_pow,norm_norm,norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_left (hbound q.1 hq.1 q.2 hq.2) (sq_nonneg _)

/-- Orthogonality removes the nondecaying part of the aligned field. -/
theorem aligned_bound (H : SmoothSlab m h 0 R) {q : Event} (hq : q ∈ cylinder h 0 R)
    (ref : Spin) (a : ℝ) :
    ‖⟪a • ref, D T m q⟫‖ ≤ ‖a • (m q - ref)‖ * ‖D T m q‖ := by
  have e : ⟪a • (m q - ref), D T m q⟫ = -⟪a • ref, D T m q⟫ := by
    rw [real_inner_smul_left,inner_sub_left,tangent H hq T,zero_sub,real_inner_smul_left,mul_neg]
  have hb := abs_real_inner_le_norm (a • (m q - ref)) (D T m q)
  rwa [e,abs_neg,← Real.norm_eq_abs] at hb

def applied (m : Event → Spin) (A : ℝ → Spin) (q : Event) := ⟪A q.1,D T m q⟫

/-- Joint L¹ work for a time-varying aligned field with L² amplitude. -/
theorem aligned_integrable (H : SmoothSlab m h 0 R)
    (h0 : IntegrableOn (fun p => m (0,p) - ref) (slab h))
    (hv : MemLp (D T m) 2 (window h 0 R)) {c : ℝ → ℝ}
    (hc : MemLp c 2 (volume.restrict (Icc 0 R))) :
    Integrable (applied m (fun t => c t • ref)) (window h 0 R) := by
  have h2 := excess_square H (left_mem_Icc.mpr H.times.le) h0
  have hi := (weighted_excess H h2 hv hc).norm.integrable_mul hv.norm
  have ha : AEStronglyMeasurable (fun t => c t • ref) (volume.restrict (Icc 0 R)) :=
    hc.aestronglyMeasurable.smul aestronglyMeasurable_const
  apply hi.mono' (ha.comp_fst.inner hv.aestronglyMeasurable)
  rw [window,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (cylinder_closed h 0 R).measurableSet] with q hq
  exact aligned_bound H hq ref (c q.1)

/-- Pointwise-in-time version of the aligned work test. -/
theorem aligned_work (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    (he : IntegrableOn (fun p => m (t,p) - ref) (slab h))
    (hv : MemLp (fun p => D T m (t,p)) 2 (volume.restrict (slab h)))
    (hb : ∃ c : ℝ, B = c • ref) :
    IntegrableOn (work m B T t) (slab h) := by
  obtain ⟨c,rfl⟩ := hb
  have hi := ((excess_square H ht he).const_smul c).norm.integrable_mul hv.norm
  apply hi.mono' (aestronglyMeasurable_const.inner hv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (slab_measurable h)] with p hp
  exact aligned_bound H (q := (t,p)) ⟨ht,hp⟩ ref c

/-- Alignment or space-time L¹ velocity on this interval suffices for the
static work density to belong to L¹ on the whole product. -/
theorem static_rate (H : SmoothSlab m h 0 R)
    (h0 : IntegrableOn (fun p => m (0,p) - ref) (slab h))
    (hv : MemLp (D T m) 2 (window h 0 R))
    (ha : (∃ c : ℝ, B = c • ref) ∨ Integrable (D T m) (window h 0 R)) :
    Integrable (rate m B) (window h 0 R) := by
  rcases ha with ⟨c,rfl⟩ | hi
  · exact aligned_integrable H h0 hv (memLp_const c)
  · exact hi.const_inner B

/-- The two alternatives for a spatially uniform applied field. -/
def Alternative (m : Event → Spin) (h R : ℝ) (A : ℝ → Spin) (ref : Spin) : Prop :=
  (∀ t ∈ Icc 0 R, ∃ c : ℝ, A t = c • ref) ∨ Integrable (D T m) (window h 0 R)

/-- The spatial work term in the power balance exists for almost every time.
The exceptional set can be chosen independently of the amplitude of the field.
No temporal measurability of the field is needed for this slice statement. -/
theorem work_ae (H : SmoothSlab m h 0 R)
    (h0 : IntegrableOn (fun p => m (0,p) - ref) (slab h))
    (hv : MemLp (D T m) 2 (window h 0 R)) {A : ℝ → Spin}
    (ha : Alternative m h R A ref) :
    ∀ᵐ t ∂volume.restrict (Icc 0 R), IntegrableOn (work m (A t) T t) (slab h) := by
  rcases ha with hal | hi
  · have hr := static_rate (B := ref) H h0 hv (.inl ⟨1, (one_smul ℝ ref).symm⟩)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hr.prod_right_ae] with t ht hj
    obtain ⟨c,hc⟩ := hal t ht
    rw [hc]
    unfold work
    simpa only [rate,real_inner_smul_left,IntegrableOn] using hj.const_mul c
  · filter_upwards [hi.prod_right_ae] with t ht using ht.const_inner (A t)

/-- Under the L¹ velocity alternative a measurable, bounded field gives
joint integrability as well as spatial integrability for almost every time. -/
theorem bounded_integrable {A : ℝ → Spin} {S : Set Space} {C : ℝ}
    (hv : Integrable (D T m) (measure S R))
    (hm : AEStronglyMeasurable A (volume.restrict (Icc 0 R)))
    (hb : ∀ t ∈ Icc 0 R, ‖A t‖ ≤ C) :
    Integrable (applied m A) (measure S R) := by
  apply (hv.norm.const_mul C).mono' (hm.comp_fst.inner hv.aestronglyMeasurable)
  have ht : ∀ᵐ q ∂measure S R, q.1 ∈ Icc 0 R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with q hq
  exact (norm_inner_le_norm (𝕜 := ℝ) (A q.1) (D T m q)).trans
    (mul_le_mul_of_nonneg_right (hb q.1 hq) (norm_nonneg _))

/-- On the aligned branch, bounded measurable amplitudes give joint L¹ work
even when the velocity is only square-integrable. -/
theorem bounded_aligned {A : ℝ → Spin} (H : SmoothSlab m h 0 R)
    (h0 : IntegrableOn (fun p => m (0,p) - ref) (slab h))
    (hv : MemLp (D T m) 2 (window h 0 R))
    (ha : ∀ t ∈ Icc 0 R, ∃ c : ℝ, A t = c • ref)
    (hm : AEStronglyMeasurable A (volume.restrict (Icc 0 R)))
    {C : ℝ} (hb : ∀ t ∈ Icc 0 R, ‖A t‖ ≤ C) :
    Integrable (applied m A) (window h 0 R) := by
  have hr := static_rate (B := ref) H h0 hv (.inl ⟨1, (one_smul ℝ ref).symm⟩)
  apply (hr.norm.const_mul (C / ‖ref‖)).mono' (hm.comp_fst.inner hv.aestronglyMeasurable)
  rw [window,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (cylinder_closed h 0 R).measurableSet] with q hq
  obtain ⟨c,he⟩ := ha q.1 hq.1
  have hle := hb q.1 hq.1
  rw [he,norm_smul] at hle
  change ‖⟪A q.1,D T m q⟫‖ ≤ C / ‖ref‖ * ‖⟪ref,D T m q⟫‖
  rw [he,real_inner_smul_left,norm_mul]
  by_cases hz : ref = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (norm_pos_iff.mpr hz)).mpr hle) (norm_nonneg _)

end MicromagneticDynamicsLaw.ZeemanLocal
