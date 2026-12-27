-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DegreePath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Degree
open MicromagneticDynamicsLaw.Dynamics Complex

namespace Hopf

/-! ## Large squares with small boundary length -/

/-- An integrable function cannot dominate a positive multiple of 1/r on a tail.
The radius can also be chosen in any prescribed full measure set. -/
theorem small_radius {G : ℝ → ℝ} (hg : Integrable G) {P : ℝ → Prop}
    (hp : ∀ᵐ r, P r) (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ P r ∧ r * G r < δ := by
  by_contra! h
  apply not_integrableOn_Ioi_inv (a := max R 0)
  apply ((hg.div_const δ).integrableOn (s := Ioi (max R 0))).mono'
    measurable_inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hp] with r hr hpr
  obtain ⟨hrR,hr0⟩ := max_lt_iff.mp (show max R 0 < r from hr)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_le_iff_one_le_mul₀ hr0,
    mul_comm (G r / δ), ← mul_div_assoc, one_le_div hd]
  exact h r hrR hr0 hpr

/-- A line of small squared speed has small length on a segment of length 2r. -/
theorem line_bound {d : ℝ → V} (hc : Continuous d)
    (hi : Integrable (fun x => ‖d x‖^2)) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hs : r * (∫ x, ‖d x‖^2) ≤ ε^2/4) :
    (∫ x in Icc (-r) r, ‖d x‖ / 2) ≤ ε/2 := by
  have ht := hi.integrableOn (s := Icc (-r) r)
  have hb (x : ℝ) : ‖d x‖ / 2 ≤ r / ε * ‖d x‖^2 + ε / (8*r) := by
    field_simp
    nlinarith [sq_nonneg (4 * r * ‖d x‖ - ε), sq_nonneg ε]
  have hq : IntegrableOn (fun x => ‖d x‖ / 2) (Icc (-r) r) :=
    (hc.norm.div_const _).continuousOn.integrableOn_compact isCompact_Icc
  refine (integral_mono hq ((ht.const_mul (r / ε)).add (integrable_const (ε / (8*r))))
    (fun x => hb x)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ht.const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  have hm := setIntegral_le_integral (s := Icc (-r) r) hi
    (Eventually.of_forall fun x => sq_nonneg ‖d x‖)
  have hw := (mul_le_mul_of_nonneg_left hm hr.le).trans hs
  field_simp
  linarith

variable {f : Plane → V}

def Xenergy (f : Plane → V) (r : ℝ) := ∫ x : ℝ, ‖D ex f (x,r)‖ ^ 2
def Yenergy (f : Plane → V) (r : ℝ) := ∫ y : ℝ, ‖D ey f (r,y)‖ ^ 2

def goodLine (f : Plane → V) (r : ℝ) :=
  Integrable (fun x : ℝ => ‖D ex f (x,r)‖ ^ 2) ∧
  Integrable (fun y : ℝ => ‖D ey f (r,y)‖ ^ 2)

/-- Fubini and the divergence of the logarithm select all four sides at once. -/
theorem good_radius (hf : ContDiff ℝ 2 f)
    (hx : MemLp (D ex f) 2 volume) (hy : MemLp (D ey f) 2 volume)
    (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ goodLine f r ∧ goodLine f (-r) ∧
      r * Xenergy f r ≤ δ ∧ r * Xenergy f (-r) ≤ δ ∧
      r * Yenergy f r ≤ δ ∧ r * Yenergy f (-r) ≤ δ := by
  rw [memLp_two_iff_integrable_sq_norm (smooth_D hf ex).continuous.aestronglyMeasurable,
    Measure.volume_eq_prod] at hx
  rw [memLp_two_iff_integrable_sq_norm (smooth_D hf ey).continuous.aestronglyMeasurable,
    Measure.volume_eq_prod] at hy
  have hp : ∀ᵐ r, goodLine f r := hx.prod_left_ae.and hy.prod_right_ae
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hp' : ∀ᵐ r, goodLine f r ∧ goodLine f (-r) :=
    hp.and (hn.quasiMeasurePreserving.ae hp)
  let G := fun r => Xenergy f r + Yenergy f r
  have hg : Integrable G := hx.integral_prod_right.add hy.integral_prod_left
  have hg' : Integrable (fun r => G r + G (-r)) := hg.add (hn.integrable_comp_of_integrable hg)
  obtain ⟨r,hR,hr,⟨h₁,h₂⟩,h⟩ := small_radius hg' hp' R hd
  have hX (x : ℝ) : 0 ≤ Xenergy f x := integral_nonneg fun _ => sq_nonneg _
  have hY (x : ℝ) : 0 ≤ Yenergy f x := integral_nonneg fun _ => sq_nonneg _
  refine ⟨r,hR,hr,h₁,h₂,?_⟩
  dsimp [G] at h
  have a := hX r
  have b := hY r
  have c := hX (-r)
  have d := hY (-r)
  repeat' constructor
  all_goals exact (mul_le_mul_of_nonneg_left (by linarith) hr.le).trans h.le

/-! ## Removing the frame from the estimate -/

def region (r : ℝ) := Icc (-r) r ×ˢ Icc (-r) r

theorem estimate_local (hf : ContDiff ℝ 2 f) (hu : ∀ p, ‖f p‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    ‖phase (2 * Real.pi * (∫ p in region r, area f ex ey p)) - 1‖ ≤
      ((∫ x in Icc (-r) r, ‖D ex f (x,-r)‖ / 2) + ∫ y in Icc (-r) r, ‖D ey f (r,y)‖ / 2) +
      ((∫ y in Icc (-r) r, ‖D ey f (-r,y)‖ / 2) + ∫ x in Icc (-r) r, ‖D ex f (x,r)‖ / 2) := by
  obtain ⟨g,hg,⟨E⟩,he⟩ := on_ball hf hu hr
  have ha : -r ≤ r := by linarith
  have hb (p : Plane) (hp : p ∈ region r) : g =ᶠ[𝓝 p] f := by
    apply he
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
    exact hp
  have hq : (∫ p in region r, area f ex ey p) = ∫ p in region r, area g ex ey p := by
    apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    intro p hp
    simp only [area, D, (hb p hp).eq_of_nhds, (hb p hp).fderiv_eq]
  have ex' (y : ℝ) (hy : y ∈ Icc (-r) r) :
      (∫ x in Icc (-r) r, ‖D ex f (x,y)‖ / 2) =
      ∫ x in Icc (-r) r, ‖D ex g (x,y)‖ / 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [D, (hb (x,y) ⟨hx,hy⟩).fderiv_eq]
  have ey' (x : ℝ) (hx : x ∈ Icc (-r) r) :
      (∫ y in Icc (-r) r, ‖D ey f (x,y)‖ / 2) =
      ∫ y in Icc (-r) r, ‖D ey g (x,y)‖ / 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    simp only [D, (hb (x,y) ⟨hx,hy⟩).fderiv_eq]
  rw [hq, ex' _ (left_mem_Icc.mpr ha), ex' _ (right_mem_Icc.mpr ha),
    ey' _ (left_mem_Icc.mpr ha), ey' _ (right_mem_Icc.mpr ha)]
  exact estimate E hg ⟨-r,r,-r,r,ha,ha⟩

theorem small_phase (hf : ContDiff ℝ 2 f) (hu : ∀ p, ‖f p‖ = 1)
    (hx : MemLp (D ex f) 2 volume) (hy : MemLp (D ey f) 2 volume)
    (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r > R, ‖phase (2 * Real.pi * (∫ p in region r, area f ex ey p)) - 1‖ ≤ 2*ε := by
  obtain ⟨r,hR,hr,h₁,h₂,hx₁,hx₂,hy₁,hy₂⟩ :=
    good_radius hf hx hy R (δ := ε^2/4) (by positivity)
  have hc (y : ℝ) : Continuous (fun x : ℝ => D ex f (x,y)) :=
    (smooth_D hf ex).continuous.comp (by fun_prop)
  have hd (x : ℝ) : Continuous (fun y : ℝ => D ey f (x,y)) :=
    (smooth_D hf ey).continuous.comp (by fun_prop)
  refine ⟨r,hR,(estimate_local hf hu hr).trans ?_⟩
  have a := line_bound (hc r) h₁.1 hr he hx₁
  have b := line_bound (hc (-r)) h₂.1 hr he hx₂
  have c := line_bound (hd r) h₁.2 hr he hy₁
  have d := line_bound (hd (-r)) h₂.2 hr he hy₂
  linarith

/-! ## Passage to the full plane -/

theorem integrable_area (hf : ContDiff ℝ 2 f) (hu : ∀ p, ‖f p‖ = 1)
    (hx : MemLp (D ex f) 2 volume) (hy : MemLp (D ey f) 2 volume) :
    Integrable (area f ex ey) := by
  have hi := hx.norm.integrable_mul hy.norm
  apply (hi.const_mul ‖(4 * Real.pi)⁻¹‖).mono'
    (smooth_area hf ex ey).continuous.aestronglyMeasurable
  filter_upwards with p
  simp only [area, Pi.mul_apply]
  rw [norm_mul, Real.norm_eq_abs (triple _ _ _)]
  exact mul_le_mul_of_nonneg_left (triple_bound (hu p) _ _) (norm_nonneg _)

theorem exhaust {q : Plane → ℝ} (hi : Integrable q) :
    Tendsto (fun r => ∫ p in region r, q p) atTop (𝓝 (∫ p, q p)) := by
  have hm : Monotone region := by
    intro a b h
    exact Set.prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h)
  have he : (⋃ r, region r) = univ := by
    apply eq_univ_of_forall
    intro p
    apply mem_iUnion.mpr
    refine ⟨‖p‖,?_⟩
    have h := le_refl ‖p‖
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at h
    exact h
  have ht := tendsto_setIntegral_of_monotone
    (fun r => show MeasurableSet (region r) from measurableSet_Icc.prod measurableSet_Icc)
    hm hi.integrableOn
  rwa [he, setIntegral_univ] at ht

/-- Classical degree formula on the plane, derived from finite Dirichlet energy.
No continuous extension at infinity is assumed. -/
theorem integer (hf : ContDiff ℝ 2 f) (hu : ∀ p, ‖f p‖ = 1)
    (hx : MemLp (D ex f) 2 volume) (hy : MemLp (D ey f) 2 volume) :
    ∃ k : ℤ, (∫ p, area f ex ey p) = (k : ℝ) := by
  let q := area f ex ey
  let error := fun z : ℝ => ‖phase (2 * Real.pi * z) - 1‖
  have hc : Continuous error := by unfold error phase; fun_prop
  have ht : Tendsto (fun r => error (∫ x in region r, q x)) atTop
      (𝓝 (error (∫ x, q x))) :=
    (hc.tendsto _).comp (exhaust (integrable_area hf hu hx hy))
  have h : phase (2 * Real.pi * (∫ x, q x)) = 1 := by
    by_contra hn
    have he : 0 < error (∫ x, q x) := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have hp := ht.eventually (Ioi_mem_nhds (show error (∫ x, q x) / 2 < error (∫ x, q x)
      by linarith))
    obtain ⟨R,hR⟩ := eventually_atTop.1 hp
    obtain ⟨r,hr,hs⟩ := small_phase hf hu hx hy R (ε := error (∫ x, q x) / 4) (by linarith)
    have hg : error (∫ x, q x) / 2 < error (∫ x in region r, q x) := hR r hr.le
    exact (not_lt_of_ge (hs.trans (by linarith : 2 * (error (∫ x, q x) / 4) ≤
      error (∫ x, q x) / 2))) hg
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k,?_⟩
  have he := congrArg Complex.im hk
  simp at he
  change (∫ x, q x) = (k : ℝ)
  apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  linarith

end Hopf

end MicromagneticDynamicsLaw.Degree
