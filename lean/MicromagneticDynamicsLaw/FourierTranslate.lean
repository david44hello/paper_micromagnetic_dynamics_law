-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierReference

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

open FourierTransform

theorem transform_sub {f g : ℝ → ℝ} (hi : Integrable f) (hj : Integrable g) (ξ : ℝ) :
    transform (fun x => f x - g x) ξ = transform f ξ - transform g ξ := by
  unfold transform
  simp only [Real.fourier_eq, Complex.ofReal_sub, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hi.ofReal)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hj.ofReal)

theorem sheet_sub {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hi : Integrable f) (hf : MemLp f 2) (hj : Integrable g) (hg : MemLp g 2)
    (z x : ℝ) : sheetField a (fun t => f t - g t) z x =
      sheetField a f z x - sheetField a g z x := by
  have hm : sheetSpectrum a (fun t => f t - g t) z =
      fun ξ => sheetSpectrum a f z ξ - sheetSpectrum a g z ξ := by
    ext1 ξ
    rw [sheetSpectrum, transform_sub hi hj, smul_sub]
    rfl
  simp only [sheetField, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, hm, smul_sub]
  exact integral_sub
    ((Real.fourierIntegral_convergent_iff (-x)).mpr (sheetSpectrum_mem ha z hi hf).1)
    ((Real.fourierIntegral_convergent_iff (-x)).mpr (sheetSpectrum_mem ha z hj hg).1)

theorem sheet_shift (a : ℝ) (f : ℝ → ℝ) (t z x : ℝ) :
    sheetField a (fun y => f (y+t)) z x = sheetField a f z (x+t) := by
  have ht (ξ : ℝ) : transform (fun y => f (y+t)) ξ =
      Real.fourierChar ⟪t,ξ⟫ • transform f ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℝ) (fun y => (f y : ℂ)) t) ξ
  rw [sheetField, sheetField, Real.fourierInv_eq, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [sheetSpectrum, sheetSpectrum, ht, inner_add_right, real_inner_comm ξ t,
    AddChar.map_add_eq_mul, mul_smul]
  congr 1
  exact smul_comm _ _ _

theorem invariant_L2_zero {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {u : ℝ × S → ℝ} (hu : MemLp u 2 (cyl ν))
    (hi : ∀ t : ℝ, ∀ᵐ p ∂cyl ν, u (shift t p) = u p) :
    ∀ᵐ p ∂cyl ν, u p = 0 := by
  let v := hu.toLp _
  have hv : Measurable v := (Lp.stronglyMeasurable v).measurable
  have hm : MeasurableSet {r : ℝ × ℝ × S | v (shift r.1 r.2) = v r.2} :=
    measurableSet_eq_fun (hv.comp (show Measurable (fun r : ℝ × ℝ × S =>
      (r.2.1 + r.1, r.2.2)) by fun_prop)) (hv.comp measurable_snd)
  have he : ∀ᵐ p ∂cyl ν, ∀ᵐ t : ℝ, v (shift t p) = v p := by
    apply (Measure.ae_ae_comm (p := fun t p => v (shift t p) = v p) hm).mp
    filter_upwards with t
    filter_upwards [hu.coeFn_toLp, (shift_mp ν t).quasiMeasurePreserving.ae hu.coeFn_toLp,
      hi t] with p hp hq ht using hq.trans (ht.trans hp.symm)
  have h₂ := (Lp.memLp v).integrable_sq.prod_left_ae
  filter_upwards [he, Measure.quasiMeasurePreserving_snd.ae h₂, hu.coeFn_toLp] with p hp hq hu'
  have hm₁ : MemLp (fun t : ℝ => v (t, p.2)) 2 volume :=
    (memLp_two_iff_integrable_sq
      (hv.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hq
  have hm₂ : MemLp (fun _ : ℝ => v p) 2 volume :=
    (hm₁.comp_measurePreserving (measurePreserving_add_left volume p.1)).ae_eq hp
  have hz := (memLp_const_iff (by simp : (2 : ENNReal) ≠ ⊤)).mp hm₂
  change v p = u p at hu'
  rw [← hu']
  exact hz.resolve_right (by simp)

theorem film_field_mem (L : ℝ) [Fact (0 < L)] (h : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f) (hf : MemLp f 2) :
    MemLp (fun p => (sheetField (h/2) f p.2.2 p.1).re) 2 (cyl (sectionMeasure L h)) := by
  have ht : MeasurePreserving (cycle L) (cyl (sectionMeasure L h))
      (Fourier.slab volume (h/2)) := by
    rw [Cylinder.inside_eq, neg_div]
    exact (measurePreserving_prodAssoc _ _ _).comp Measure.measurePreserving_swap
  have hv := (longitudinal_mem (volume : Measure (AddCircle L)) (h/2) hi hf).comp_measurePreserving ht
  exact hv.re

theorem normal_mem (L : ℝ) [Fact (0 < L)] (h : ℝ) {q : ℝ → ℝ} (hq : MemLp q 2) :
    MemLp (fun p => (!₂[0,0, q p.1] : Spin)) 2 (cyl (sectionMeasure L h)) := by
  apply memLp_piLp_iff.mpr
  intro i
  have hm : MemLp (fun p => q p.1) 2 (cyl (sectionMeasure L h)) :=
    (memLp_two_iff_integrable_sq hq.aestronglyMeasurable.comp_fst).mpr
      (hq.integrable_sq.comp_fst _)
  fin_cases i <;> simp [hm]

def vertical (L : ℝ) [Fact (0 < L)] (h : ℝ) {q : ℝ → ℝ} (hq : MemLp q 2) :
    Field (sectionMeasure L h) := (normal_mem L h hq).toLp _

theorem vertical_ae (L : ℝ) [Fact (0 < L)] (h : ℝ) {q : ℝ → ℝ} (hq : MemLp q 2) :
    ⇑((Cylinder.slab L h).Z (vertical L h hq)) =ᵐ[μ L] normalSource (h/2) q := by
  let B := Cylinder.slab L h
  filter_upwards [B.extend_ae (vertical L h hq), B.on_film (normal_mem L h hq).coeFn_toLp]
    with p hp hu
  change B.extend _ p = _
  rw [hp]
  by_cases hz : p ∈ B.film
  · have h' : p.2.2 ∈ Ioo (-(h/2)) (h/2) := by rw [← neg_div]; exact hz.2.2
    rw [indicator_of_mem hz]
    exact (hu hz).trans (by simp [normalSource, h'])
  · have h' : p.2.2 ∉ Ioo (-(h/2)) (h/2) := by
      rw [← neg_div]; exact fun h => hz ⟨trivial, trivial, h⟩
    rw [indicator_of_notMem hz]
    ext i; fin_cases i <;> simp [normalSource, h']

theorem vertical_interior (hl : Liouville L) {h : ℝ} (hh : 0 < h)
    {q : ℝ → ℝ} (hq : Contrast q) :
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      (cylinder L h).interior (vertical L h hq.l2) p 0 = (sheetField (h/2) (deriv q) p.2.2 p.1).re ∧
      (cylinder L h).interior (vertical L h hq.l2) p 1 = 0 := by
  let B := Cylinder.slab L h
  let v := vertical L h hq.l2
  let w := (cylinder L h).P v
  have hm : w ∈ gradients L := ((gradients L).orthogonalProjectionOnto (B.Z v)).property
  have h₁ := identify_x hl (half_pos hh) hq (vertical_ae L h hq.l2)
  have h₂ := uniform_grad_y_zero hm (normal_moveY (vertical_ae L h hq.l2))
  have he : ⇑((cylinder L h).interior v) =ᵐ[cyl B.inside] w := B.adjoint_restrict _
  filter_upwards [B.restrict_ae h₁, B.restrict_ae h₂, he] with p hp hy hw
  change (cylinder L h).interior v p 0 = _ ∧ (cylinder L h).interior v p 1 = _
  rw [hw]
  exact ⟨hp,hy⟩

def profileZ {h : ℝ} (P : Profile (sectionMeasure L h)) (x : ℝ) := P.r x 2

theorem inc_contrast {h : ℝ} (P : Profile (sectionMeasure L h))
    (hc : ContDiff ℝ 1 (profileZ P)) (t : ℝ) :
    Contrast (fun x => profileZ P (x+t) - profileZ P x) := by
  let g := fun x => profileZ P (x+t) - profileZ P x
  have h₁ : ContDiff ℝ 1 g := (hc.comp (contDiff_id.add contDiff_const)).sub hc
  have h₂ : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(P.L + |t|)) (b := P.L + |t|))
    intro x hx
    have hn := Function.mem_support.mp hx
    by_contra he
    rcases not_and_or.mp (mt mem_Icc.mpr he) with h | h
    · apply hn
      simp [g, profileZ, P.left (x+t) (by linarith [le_abs_self t]),
        P.left x (by linarith [abs_nonneg t])]
    · apply hn
      simp [g, profileZ, P.right (x+t) (by linarith [neg_le_abs t]),
        P.right x (by linarith [abs_nonneg t])]
  have hc' := h₁.continuous_deriv le_rfl
  exact ⟨h₁, h₁.continuous.integrable_of_hasCompactSupport h₂,
    h₁.continuous.memLp_of_hasCompactSupport h₂, hc'.integrable_of_hasCompactSupport h₂.deriv,
    hc'.memLp_of_hasCompactSupport h₂.deriv⟩

theorem step_vertical {h : ℝ} (P : Profile (sectionMeasure L h))
    (hc : ContDiff ℝ 1 (profileZ P)) (t : ℝ) :
    (cylinder L h).P (P.reference.step t) =
      (cylinder L h).P (vertical L h (inc_contrast P hc t).l2) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  let v := vertical L h (inc_contrast P hc t).l2
  apply easy_axis_P _ (fun x _ => P.r (x+t) 1 - P.r x 1)
  filter_upwards [P.reference.step_eq t, (normal_mem L h (inc_contrast P hc t).l2).coeFn_toLp,
    Lp.coeFn_sub (P.reference.step t) v] with p hp hq hs
  change v p = _ at hq
  change (P.reference.step t - v) p = _
  rw [hs, Pi.sub_apply, hp, hq]
  change P.r (p.1+t) - P.r p.1 - !₂[0,0, profileZ P (p.1+t) - profileZ P p.1] = _
  ext i
  fin_cases i <;> simp [profileZ, P.r_x]

/-- Exterior increment identity for the x component. All field information
comes from the explicitly identified steps. No bound on the stored
profile field enters the argument. -/
theorem x_discrepancy (hl : Liouville L) {h M : ℝ} (hh : 0 < h)
    (P : Profile (sectionMeasure L h)) (hc : ContDiff ℝ 1 (profileZ P))
    (hs : HasCompactSupport (deriv (profileZ P))) {H : Point L → Spin}
    (he : ∀ t, ∀ᵐ p ∂μ L, H (shift t p) - H p = responseStep P M t p) (t : ℝ) :
    let F (p : Point L) :=
      H p 0 - -M * (sheetField (h/2) (deriv (profileZ P)) p.2.2 p.1).re
    ∀ᵐ p ∂μ L, F (shift t p) = F p := by
  intro F
  let f := deriv (profileZ P)
  have hi : Integrable f := (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs
  have hf : MemLp f 2 := (hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport hs
  let u := (cylinder L h).P (P.reference.step t)
  let q := fun x => profileZ P (x+t) - profileZ P x
  have hq : Contrast q := inc_contrast P hc t
  have hv := identify_x hl (half_pos hh) hq (vertical_ae L h hq.l2)
  change ∀ᵐ p ∂μ L, (cylinder L h).P (vertical L h hq.l2) p 0 = _ at hv
  rw [← step_vertical P hc t] at hv
  have hg : deriv q = fun x => f (x+t) - f x := by
    ext x
    have h₁ := ((hc.differentiable one_ne_zero (x+t)).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const t))
    simpa only [Function.comp_def, mul_one, q, f] using!
      (h₁.sub (hc.differentiable one_ne_zero x).hasDerivAt).deriv
  have mt := measurePreserving_add_right (volume : Measure ℝ) t
  have ht : Integrable (fun x => f (x+t)) :=
    (mt.integrable_comp hi.aestronglyMeasurable).mpr hi
  have h₂ : MemLp (fun x => f (x+t)) 2 := hf.comp_measurePreserving mt
  filter_upwards [he t, hv, Lp.coeFn_smul (-M) u] with p hp hp' hu
  change H (shift t p) - H p = (-M • u) p at hp
  rw [hu, Pi.smul_apply] at hp
  have hcoord := congrArg (fun s : Spin => s 0) hp
  change u p 0 = _ at hp'
  rw [hg, sheet_sub (half_pos hh) ht h₂ hi hf, sheet_shift, Complex.sub_re] at hp'
  change H (shift t p) 0 - H p 0 = -M * u p 0 at hcoord
  rw [hp'] at hcoord
  change H (shift t p) 0 - -M * (sheetField (h/2) f p.2.2 (p.1+t)).re =
    H p 0 - -M * (sheetField (h/2) f p.2.2 p.1).re
  linarith

/-- A separate identification for pre-existing profiles specified by an
interior estimate instead of physical limits. Maxwell.exterior_x proves
the stronger normalized statement independently of this theorem. -/
theorem reference_x (hl : Liouville L) {h M : ℝ} (hh : 0 < h)
    {P : Profile (sectionMeasure L h)} (hc : ContDiff ℝ 1 (profileZ P))
    (hs : HasCompactSupport (deriv (profileZ P)))
    {X : TestSpace (transverse L)} (hx : ContainsProducts X)
    {H : Point L → Spin} (hH : ReferenceField H)
    (hr : ∀ᵐ p ∂cyl (sectionMeasure L h), H p = P.H p)
    (hd : X.Solenoidal ((Cylinder.slab L h).induction P.reference.r H M)) :
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      P.H p 0 = -M * (sheetField (h/2) (deriv (profileZ P)) p.2.2 p.1).re := by
  let B := Cylinder.slab L h
  let f := deriv (profileZ P)
  have hi : Integrable f := (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs
  have hf : MemLp f 2 := (hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport hs
  have hv := film_field_mem L h hi hf
  have hinv : ∀ t : ℝ, ∀ᵐ p ∂cyl B.inside,
      P.H (shift t p) 0 - (-M) * (sheetField (h/2) f p.2.2 (p.1+t)).re =
      P.H p 0 - (-M) * (sheetField (h/2) f p.2.2 p.1).re := by
    intro t
    have hi' := x_discrepancy hl hh P hc hs (step_identification hl hx hH hd) t
    filter_upwards [B.restrict_ae hi', hr, (shift_mp B.inside t).quasiMeasurePreserving.ae hr]
      with p hp h₀ h₁
    change H (shift t p) 0 - -M * (sheetField (h/2) f p.2.2 (p.1+t)).re =
      H p 0 - -M * (sheetField (h/2) f p.2.2 p.1).re at hp
    rw [h₀, h₁] at hp
    exact hp
  have hz := invariant_L2_zero (P.H_x.sub (hv.const_mul (-M))) hinv
  exact hz.mono fun _ h => sub_eq_zero.mp h

end Periodic

end MicromagneticDynamicsLaw.Fourier
