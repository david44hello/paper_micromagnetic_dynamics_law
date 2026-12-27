-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsWave
public import MicromagneticDynamicsLaw.ZeemanLocal

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ZeemanLocal
open MeasureTheory Filter Topology Set MicromagneticDynamicsLaw.Dynamics
open scoped RealInnerProductSpace

/-! ## A smooth localized rotation followed by loss of decay

On the unit window a disk rotates through a half turn, with the spin fixed at
the north pole outside a larger disk. At time three the whole slab faces south.
The example tests the hypotheses for the field identities alone.
-/

namespace Example
open Real Wave

def north : Spin := polar 0 0
def transition (t : ℝ) := smoothTransition (t - 2)
def phase (q : Event) := π * (q.1 * cut 0 q.2.2 * (1 - transition q.1) + transition q.1)
def path (q : Event) : Spin := polar (phase q) 0

theorem smooth : ContDiff ℝ 2 path := by
  have hc : ContDiff ℝ 2 (cut 0) :=
    bump.contDiff.comp (f := fun x : Plane => (radius 0)⁻¹ • x) (by fun_prop)
  have ht : ContDiff ℝ 2 transition :=
    (smoothTransition.contDiff (n := 2)).comp (f := fun t : ℝ => t - 2) (by fun_prop)
  have ha : ContDiff ℝ 2 phase := by unfold phase; fun_prop
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> simp [path,polar,vec] <;> fun_prop

theorem regular : SmoothSlab path 1 0 1 :=
  ⟨one_pos,one_pos,fun _ _ => smooth.contDiffAt,fun _ _ => polar_unit _ _⟩

theorem early {t : ℝ} (ht : t < 2) : transition t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.le)

theorem outside {q : Event} (ht : q.1 < 2) (hp : 2 * radius 0 < ‖q.2.2‖) : path q = north := by
  simp [path,phase,cut_zero 0 hp.le,early ht,north]

theorem outside_derivative (v : Event) {q : Event} (ht : q.1 ≤ 1)
    (hp : 2 * radius 0 < ‖q.2.2‖) : D v path q = 0 := by
  have h : path =ᶠ[𝓝 q] fun _ => north := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show q.1 < 2 by linarith),
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd).norm).mem_nhds hp]
      with p hs hq using outside hs hq
  rw [D,h.fderiv_eq]
  simp

theorem spatial_L1 {f : Space → Spin} (hc : Continuous f)
    (hz : ∀ p, 2 * radius 0 < ‖p.2‖ → f p = 0) : IntegrableOn f (slab 1) := by
  apply (hc.continuousOn.integrableOn_compact ((square 0).compact 1)).of_forall_sdiff_eq_zero
    (slab_measurable _)
  intro p hp
  exact hz p (outside_square (fun h' => hp.2 ⟨hp.1.1,h'⟩))

theorem decay : Decay path 1 1 north := by
  have hd (v : Event) (t : ℝ) (ht : t ∈ Icc 0 1) :
      IntegrableOn (fun p => D v path (t,p)) (slab 1) :=
    spatial_L1 ((smooth_D smooth v).continuous.comp (by fun_prop))
      (fun p hp => outside_derivative v (q := (t,p)) ht.2 hp)
  refine ⟨?_,hd X,hd Y,?_⟩
  · intro t ht
    apply spatial_L1 ((smooth.continuous.comp (by fun_prop)).sub continuous_const)
    intro p hp
    change path (t,p) - north = 0
    rw [outside (q := (t,p)) (ht.2.trans_lt (by norm_num)) hp,sub_self]
  · have hc := (smooth_D smooth T).continuous
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable,window,Measure.prod_restrict]
    have hi := (hc.norm.pow 2).continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod ((square 0).compact 1)) (μ := volume)
    apply hi.of_forall_sdiff_eq_zero (measurableSet_Icc.prod (slab_measurable _))
    intro q hq
    have hz := outside_square (n := 0) (p := q.2.2) (fun h' => hq.2 ⟨hq.1.1,hq.1.2.1,h'⟩)
    simp [outside_derivative T (q := q) hq.1.1.2 hz]

theorem local_data : Localized path (slab 1) 1 1 (fun _ => north) north :=
  .inl ⟨rfl,decay,.inl (fun _ _ => ⟨1,(one_smul ℝ north).symm⟩)⟩

/-- The same smooth map fails the excess condition at time three. -/
theorem excess_later : ¬ IntegrableOn (fun p => path (3,p) - north) (slab 1) := by
  have h3 : transition 3 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have he (p : Space) : path (3,p) = polar π 0 := by simp [path,phase,h3]
  have hn : polar π 0 - north ≠ 0 := by
    intro e
    have hh := congrArg (fun v : Spin => v 2) e
    norm_num [north,polar,vec] at hh
  have hp : volume (univ : Set Plane) = ⊤ := by
    rw [Measure.volume_eq_prod,← univ_prod_univ,Measure.prod_prod,Real.volume_univ]
    simp
  have hvol : volume (slab 1) = ⊤ := by
    rw [slab,Measure.volume_eq_prod,Measure.prod_prod,hp,layer,Real.volume_Icc]
    norm_num
  simp_rw [he]
  simp [integrableOn_const_iff,hn,hvol]

theorem energy_zero : energy path (slab 1) north north 0 = 0 := by
  have h0 (p : Space) : path (0,p) = north := by
    simp [path,phase,early (show (0:ℝ) < 2 by norm_num),north]
  simp [energy,projection,h0]

theorem energy_pos : 0 < energy path (slab 1) north north 1 := by
  let f := fun p => -projection path north north 1 p
  have ef (p : Space) : f p = 1 - cos (phase (1,p)) := by
    change -⟪north,path (1,p) - north⟫ = _
    rw [inner_sub_right,spin_dot,spin_dot,neg_sub]
    simp [north,path,polar,vec]
  have hfi : IntegrableOn f (slab 1) :=
    (spatial regular local_data (right_mem_Icc.mpr zero_le_one) north).projection.neg
  have hf : 0 ≤ᵐ[volume.restrict (slab 1)] f := by
    filter_upwards with p
    change 0 ≤ f p
    rw [ef]
    exact sub_nonneg.mpr (cos_le_one _)
  rw [energy,← integral_neg]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hf hfi).mpr
  apply Measure.measure_pos_of_mem_nhds (volume : Measure Space) (x := (0 : Space))
  have hz : ∀ᶠ p : Space in 𝓝 0, p.1 ∈ layer 1 :=
    continuousAt_fst.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  have hy : ∀ᶠ p : Space in 𝓝 0, ‖p.2‖ < radius 0 :=
    continuousAt_snd.norm.eventually (gt_mem_nhds (by simpa using radius_pos 0))
  filter_upwards [hz,hy] with p hp hq
  refine ⟨?_,hp,mem_univ _⟩
  change f p ≠ 0
  rw [ef]
  norm_num [phase,cut_one 0 hq.le,early (show (1:ℝ) < 2 by norm_num)]

/-- Positive integrated energy change despite loss of localization at time three. -/
theorem finite_window :
    (¬ IntegrableOn (fun p => path (3,p) - north) (slab 1)) ∧
    AbsolutelyContinuousOnInterval (energy path (slab 1) north north) 0 1 ∧
    0 < ∫ t in (0:ℝ)..1, -power path (slab 1) north t := by
  obtain ⟨_,_,_,_,inc,hac,_⟩ := static_field regular local_data
  refine ⟨excess_later,hac,?_⟩
  rw [← inc 0 1 le_rfl zero_le_one le_rfl,energy_zero,sub_zero]
  exact energy_pos

end Example

end MicromagneticDynamicsLaw.ZeemanLocal
