-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsSlab

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Degree
open MicromagneticDynamicsLaw.Dynamics

/-! ## Euclidean radial cutoffs for topological flux -/

namespace Radial

/-- The argument of this bump is squared Euclidean distance. -/
def bumpSq : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩

def disk (p : Plane) : ℝ := bumpSq (p.1 ^ 2 + p.2 ^ 2)

def χ (n : ℕ) (p : Plane) : ℝ := disk ((radius n)⁻¹ • p)

theorem disk_smooth : ContDiff ℝ 1 disk :=
  bumpSq.contDiff.comp (f := fun p : Plane => p.1 ^ 2 + p.2 ^ 2) (by fun_prop)

theorem smooth (n : ℕ) : ContDiff ℝ 1 (χ n) :=
  disk_smooth.comp (f := fun p : Plane => (radius n)⁻¹ • p) (by fun_prop)

theorem radial_eq (n : ℕ) (p : Plane) : χ n p = bumpSq ((radial p / radius n)^2) := by
  unfold χ disk radial
  rw [div_pow, Real.sq_sqrt (by positivity)]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem one (n : ℕ) {p : Plane} (hp : radial p ≤ radius n) : χ n p = 1 := by
  rw [radial_eq]
  apply bumpSq.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hl : 0 ≤ radial p := Real.sqrt_nonneg _
  have h := (div_le_one (radius_pos n)).mpr hp
  exact pow_le_one₀ (div_nonneg hl (radius_pos n).le) h

theorem zero (n : ℕ) {p : Plane} (hp : 2 * radius n ≤ radial p) : χ n p = 0 := by
  rw [radial_eq]
  apply bumpSq.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := (le_div_iff₀ (radius_pos n)).mpr hp
  change (4 : ℝ) ≤ _
  nlinarith

theorem bound (n : ℕ) (p : Plane) : |χ n p| ≤ 1 := by
  rw [radial_eq, abs_of_nonneg bumpSq.nonneg]
  exact bumpSq.le_one

theorem inside (p : Plane) : ∀ᶠ n in atTop, radial p < radius n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (radial p)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans ((Nat.cast_le.mpr hn).trans_lt (lt_add_one _))

theorem tendsto_one (p : Plane) : Tendsto (fun n => χ n p) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((inside p).mono fun n h => (one n h.le).symm)

/-- The square used to prove the integrated identity is larger than the disk. -/
theorem cut_mul (n : ℕ) : cut (2*n+1) * χ n = χ n := by
  funext p
  simp only [Pi.mul_apply]
  by_cases h : 2 * radius n ≤ radial p
  · rw [zero n h, mul_zero]
  · have hr : radius (2*n+1) = 2 * radius n := by unfold radius; push_cast; ring
    rw [cut_one _ ((max_norm_le_radial p).trans ((not_le.mp h).le.trans hr.ge)), one_mul]

theorem compact : HasCompactSupport disk := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 2)
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! he
  have h : 2 * radius 0 ≤ radial p := by
    simpa [radius] using he.le.trans (max_norm_le_radial p)
  exact hp (by simpa [χ, radius] using zero 0 h)

theorem derivative (n : ℕ) (v p : Plane) :
    D v (χ n) p = (radius n)⁻¹ * D v disk ((radius n)⁻¹ • p) := by
  let L := (radius n)⁻¹ • (ContinuousLinearMap.id ℝ Plane)
  change fderiv ℝ (disk ∘ L) p v = _
  rw [fderiv_comp p (disk_smooth.differentiable (by simp) _) L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ disk _ ((radius n)⁻¹ • v) = _
  rw [map_smul, smul_eq_mul]
  rfl

theorem derivative_bound (v : Plane) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n p, |D v (χ n) p| ≤ C / radius n := by
  have hc := (disk_smooth.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))
  obtain ⟨M,hM⟩ := (compact.fderiv_apply (𝕜 := ℝ) v :
    IsCompact (tsupport (D v disk))).exists_bound_of_continuousOn hc.continuousOn
  have h (p : Plane) : |D v disk p| ≤ max M 0 := by
    by_cases hp : p ∈ tsupport (D v disk)
    · rw [← Real.norm_eq_abs]
      exact (hM _ hp).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]
      exact le_max_right _ _
  refine ⟨max M 0, le_max_right _ _, fun n p => ?_⟩
  rw [derivative, abs_mul, abs_inv, abs_of_pos (radius_pos n), ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (h _) (radius_pos n).le

theorem derivative_inside (n : ℕ) (v : Plane) {p : Plane} (hp : radial p < radius n) :
    D v (χ n) p = 0 := by
  have hc : Continuous radial := by unfold radial; fun_prop
  have he : χ n =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
    eventually_of_mem ((isOpen_lt hc continuous_const).mem_nhds hp) fun _ h => one n h.le
  rw [D, he.fderiv_eq]
  simp

/-- Testing the local law by a smooth function of Euclidean radius gives the
integrated flux identity on any closed depth interval. -/
theorem difference (J : Current) (n : ℕ) (h a b : ℝ) :
    J.moment (volume.restrict (slab h)) (χ n) b -
    J.moment (volume.restrict (slab h)) (χ n) a =
      ∫ t in a..b, ∫ p in slab h, J.source (χ n) (t,p) := by
  simpa only [cut_mul] using J.cut_difference (smooth n) (2*n+1) h a b

/-- The absolute contribution of the radial boundary flux tends to zero.
Only the two current components need to be integrable. -/
theorem vanishing (J : Current) {ν : Measure Event}
    (hx : Integrable J.jx ν) (hy : Integrable J.jy ν) :
    (∀ n, Integrable (J.source (χ n)) ν) ∧
    Tendsto (fun n => ∫ p, |J.source (χ n) p| ∂ν) atTop (𝓝 0) := by
  obtain ⟨A,hA,hx'⟩ := derivative_bound ex
  obtain ⟨B,hB,hy'⟩ := derivative_bound ey
  let g := fun p => A * ‖J.jx p‖ + B * ‖J.jy p‖
  have hg : Integrable g ν := (hx.norm.const_mul A).add (hy.norm.const_mul B)
  have hb (n : ℕ) (p : Event) : ‖J.source (χ n) p‖ ≤ g p := by
    unfold Current.source g
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (D _ _ _), Real.norm_eq_abs (D _ _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((hx' n _).trans (div_le_self hA (radius_ge n))) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right
      ((hy' n _).trans (div_le_self hB (radius_ge n))) (norm_nonneg _))
  have ht (p : Event) : Tendsto (fun n => |J.source (χ n) p|) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inside p.2.2] with n hn
    simp [Current.source, derivative_inside n ex hn, derivative_inside n ey hn]
  refine ⟨fun n => hg.mono' (J.source_cont (smooth n)).aestronglyMeasurable
    (Eventually.of_forall (hb n)), ?_⟩
  have hl := tendsto_integral_of_dominated_convergence (F := fun n p => |J.source (χ n) p|)
    (f := fun _ => (0 : ℝ)) g (fun n => (J.source_cont (smooth n)).abs.aestronglyMeasurable)
    hg (fun n => Eventually.of_forall fun p => by simpa using hb n p) (Eventually.of_forall ht)
  simpa only [integral_zero] using hl

/-- Conservation between any two depths admitting integrable endpoint densities. -/
theorem charge (J : Current) {h a b : ℝ} (hab : a ≤ b)
    (ha : IntegrableOn (fun p => J.q (a,p)) (slab h))
    (hb : IntegrableOn (fun p => J.q (b,p)) (slab h))
    (hx : Integrable J.jx (window h a b)) (hy : Integrable J.jy (window h a b)) :
    J.charge (volume.restrict (slab h)) h b = J.charge (volume.restrict (slab h)) h a := by
  obtain ⟨hi,ht⟩ := vanishing J hx hy
  unfold Current.charge
  apply congrArg (· / h)
  apply sub_eq_zero.mp
  refine Cutoff.moment_limit _ _ ha hb (fun n p => χ n p.2)
    (fun n => (smooth n).continuous.measurable.comp measurable_snd)
    (fun n p => bound n p.2) (fun p => tendsto_one p.2) (fun _ => 0)
    (fun n => ∫ p, J.source (χ n) p ∂window h a b) _ _ tendsto_const_nhds
    (fun _ => abs_integral_le_integral_abs) ht ?_
  intro n
  rw [zero_add, window_integral hab (hi n)]
  exact difference J n h a b

end Radial

end MicromagneticDynamicsLaw.Degree
