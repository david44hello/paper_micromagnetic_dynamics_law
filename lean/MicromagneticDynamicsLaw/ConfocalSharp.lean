-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ConfocalIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

theorem Ω_meas : MeasurableSet A.Ω := (body_open _ _ _).measurableSet

theorem Ω_compact : IsCompact (closure A.Ω) :=
  (body_bounded A.ha A.hb A.hc).isCompact_closure

theorem cut_limit (g : Scalar) :
    Tendsto (fun n => ∫ x, (cut n).χ (A.q 0 x) * g x) atTop (𝓝 (∫ x in A.Ω, g x)) := by
  have hi : IntegrableOn (⇑g) A.Ω :=
    ((Lp.memLp g).locallyIntegrable (by norm_num)).integrableOn_isCompact A.Ω_compact |>.mono_set
      subset_closure
  have e (n : ℕ) : (∫ x, (cut n).χ (A.q 0 x) * g x) =
      ∫ x in A.Ω, (cut n).χ (A.q 0 x) * g x := by
    rw [← integral_indicator A.Ω_meas]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases h : x ∈ A.Ω
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    rw [A.body_eq] at h
    simp only [(cut n).outside (le_of_not_gt h),zero_mul]
  simp_rw [e]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) _ hi.norm
  · intro n
    exact .of_forall fun x => by
      obtain ⟨h0,h1⟩ := (cut n).range (A.q 0 x)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
  · filter_upwards [ae_restrict_mem A.Ω_meas] with x hx
    rw [A.body_eq] at hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_r.eventually (lt_mem_nhds (show A.q 0 x < 1 from hx))] with n hn
    rw [(cut n).inside hn, one_mul]
  · intro n
    exact (((cut n).smooth.continuous.comp (A.q_smooth 0).continuous).aestronglyMeasurable.mul
      hi.aestronglyMeasurable)

theorem sharp_pair (hp : A.Transport) (u : Fields) (j : Fin 3)
    {S : Set Vec} (hc : IsCompact S) (h : S ⊆ A.Ω) (hu : ∀ᵐ x, u x ≠ 0 → x ∈ S) :
    (∫ x in A.Ω, axis j (gradients.starProjection u) x) = A.coeff j * ∫ x, u x j := by
  refine tendsto_nhds_unique (A.cut_limit _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [A.sublevel hc h] with n hn
  exact (A.smooth_pair (cut n) hp u j
    (hu.mono fun x hx ht => hn x (hx ht))).symm

def source (m : Vec) : Fields :=
  indicatorConstLp 2 A.Ω_meas (body_bounded A.ha A.hb A.hc).measure_lt_top.ne m

theorem source_inner (u : Fields) (m : Vec) :
    ⟪A.source m, u⟫ = ∑ i, m i * ∫ x in A.Ω, axis i u x := by
  have hi (i : Fin 3) : IntegrableOn (fun x => m i * axis i u x) A.Ω :=
    ((((Lp.memLp (axis i u)).locallyIntegrable (by norm_num)).integrableOn_isCompact
       A.Ω_compact).mono_set subset_closure).const_mul _
  rw [L2.inner_def]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_indicator A.Ω_meas]
  apply integral_congr_ae
  have he : ⇑(A.source m) =ᵐ[volume] A.Ω.indicator (fun _ => m) :=
    indicatorConstLp_coeFn
  filter_upwards [he,ae_all_iff.mpr (fun i => axis_ae i u)]
    with x hx ha
  rw [hx]
  by_cases hh : x ∈ A.Ω
  · simp only [indicator_of_mem hh,dot_eq,dotProduct,ha]
  · simp [hh]

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
