-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsTorus
public import MicromagneticDynamicsLaw.DegreeRadial

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Degree
open MicromagneticDynamicsLaw.Dynamics

/-! ## Turning a doubly periodic sphere map into a finite-energy plane map

In a central square we traverse one period in each coordinate, flattening the
parametrizations near the ends. Outside the square only the seam curves remain.
A point away from both cones over the seams allows a smooth interpolation to a
constant. Opposite parts of this interpolation have opposite signed areas.
-/

namespace Cell
open Real

abbrev V := MicromagneticDynamicsLaw.Dynamics.Spin

/-- A doubly periodic map, with the given cell used to integrate it. -/
structure Lift (B : Box) (f : Plane → V) : Prop where
  smooth : ContDiff ℝ 2 f
  unit : ∀ x, ‖f x‖ = 1
  px : Function.Periodic f (B.b-B.a,0)
  py : Function.Periodic f (0,B.d-B.c)

variable {f : Plane → V} {B : Box}

def Avoids (B : Box) (f : Plane → V) (v : V) : Prop :=
  (∀ r y : ℝ, r • f (B.a,y) ≠ v) ∧ (∀ r x : ℝ, r • f (x,B.c) ≠ v)

/-- Each seam cone is an image of the plane under a differentiable map, so their
union cannot fill the three-dimensional space. -/
theorem pole (H : Lift B f) : ∃ v, Avoids B f v := by
  let P := fun p : Plane => p.1 • f (B.a,p.2)
  let Q := fun p : Plane => p.1 • f (p.2,B.c)
  have hf := H.smooth.differentiable (by norm_num)
  have hp : Differentiable ℝ P := by unfold P; fun_prop
  have hq : Differentiable ℝ Q := by unfold Q; fun_prop
  have he : ¬ (univ : Set V) ⊆ range P ∪ range Q := by
    intro h
    have hd := dimH_mono h
    rw [Real.dimH_univ_eq_finrank, dimH_union] at hd
    have hd' := hd.trans (max_le hp.dimH_range_le hq.dimH_range_le)
    norm_num [V, Plane, Module.finrank_prod] at hd'
  obtain ⟨v,_,hv⟩ := not_subset.mp he
  exact ⟨v,fun r y e => hv (.inl ⟨(r,y),e⟩), fun r x e => hv (.inr ⟨(r,x),e⟩)⟩

/-- A smooth change of parameter that is flat on both tails. -/
def step (a b x : ℝ) := a + (b-a) * smoothTransition (x+1/2)

theorem step_smooth (a b : ℝ) : ContDiff ℝ 2 (step a b) := by
  unfold step
  exact contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp (f := fun x : ℝ => x+1/2) (by fun_prop)))

theorem left (a b : ℝ) {x : ℝ} (hx : x ≤ -(1/2)) : step a b x = a := by
  rw [step, smoothTransition.zero_of_nonpos (show x+1/2 ≤ 0 by linarith)]
  ring

theorem right (a b : ℝ) {x : ℝ} (hx : 1/2 ≤ x) : step a b x = b := by
  rw [step, smoothTransition.one_of_one_le (show 1 ≤ x+1/2 by linarith)]
  ring

def core (B : Box) (f : Plane → V) (p : Plane) :=
  f (step B.a B.b p.1, step B.c B.d p.2)

theorem core_smooth (H : Lift B f) : ContDiff ℝ 2 (core B f) :=
  H.smooth.comp (((step_smooth B.a B.b).comp contDiff_fst).prodMk
    ((step_smooth B.c B.d).comp contDiff_snd))

theorem edgeX (H : Lift B f) {x : ℝ} (hx : 1/2 ≤ |x|) (y : ℝ) :
    core B f (x,y) = f (B.a, step B.c B.d y) := by
  unfold core
  rcases le_abs.mp hx with hr | hl
  · rw [right _ _ hr]
    simpa [Prod.mk_add_mk] using H.px (B.a, step B.c B.d y)
  · rw [left _ _ (by linarith : x ≤ -(1/2))]

theorem edgeY (H : Lift B f) {y : ℝ} (hy : 1/2 ≤ |y|) (x : ℝ) :
    core B f (x,y) = f (step B.a B.b x, B.c) := by
  unfold core
  rcases le_abs.mp hy with hr | hl
  · rw [right _ _ hr]
    simpa [Prod.mk_add_mk] using H.py (step B.a B.b x, B.c)
  · rw [left _ _ (by linarith : y ≤ -(1/2))]

/-- Interpolate in the ambient space and normalize back onto the sphere. -/
def blend (B : Box) (f : Plane → V) (v : V) (p : Plane) :=
  Radial.χ 1 p • core B f p + (1 - Radial.χ 1 p) • v

def capped (B : Box) (f : Plane → V) (v : V) (p : Plane) :=
  normalizeSpin (blend B f v p)

theorem central {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Radial.χ 1 (x,y) = 1 := by
  apply Radial.one
  simp only [radial, radius, Nat.cast_one]
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · nlinarith [sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y]

variable {v : V}

theorem blend_ne (H : Lift B f) (hv : Avoids B f v) (p : Plane) : blend B f v p ≠ 0 := by
  by_cases he : Radial.χ 1 p = 1
  · have hu : ‖core B f p‖ = 1 := H.unit _
    simpa [blend,he] using (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  intro hz
  have hr : 1 - Radial.χ 1 p ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have hmem : (-(Radial.χ 1 p) / (1 - Radial.χ 1 p)) • core B f p = v := by
    apply smul_right_injective V hr
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hr, neg_smul]
    unfold blend at hz
    exact (eq_neg_of_add_eq_zero_right hz).symm
  by_cases hx : |p.1| ≤ 1
  · have hy : 1 < |p.2| := lt_of_not_ge fun h => he (central hx h)
    rw [edgeY H (by linarith : 1/2 ≤ |p.2|)] at hmem
    exact hv.2 _ _ hmem
  · rw [edgeX H (by linarith : 1/2 ≤ |p.1|)] at hmem
    exact hv.1 _ _ hmem

theorem capped_smooth (H : Lift B f) (hv : Avoids B f v) : ContDiff ℝ 2 (capped B f v) := by
  have hχ : ContDiff ℝ 2 (Radial.χ 1) := by
    unfold Radial.χ Radial.disk
    exact Radial.bumpSq.contDiff.comp
      (f := fun p : Plane => ((radius 1)⁻¹ • p).1 ^ 2 + ((radius 1)⁻¹ • p).2 ^ 2) (by fun_prop)
  have hm : ContDiff ℝ 2 (blend B f v) :=
    (hχ.smul (core_smooth H)).add ((contDiff_const.sub hχ).smul contDiff_const)
  exact ((hm.norm ℝ (blend_ne H hv)).inv
    (fun p => norm_ne_zero_iff.mpr (blend_ne H hv p))).smul hm

theorem capped_unit (H : Lift B f) (hv : Avoids B f v) (p : Plane) :
    ‖capped B f v p‖ = 1 := by
  simp only [capped, normalizeSpin, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (blend_ne H hv p))

/-! ### Signed Jacobian for separated coordinates -/

theorem area_congr {g : Plane → V} {p : Plane} (he : f =ᶠ[𝓝 p] g) :
    area f ex ey p = area g ex ey p := by
  simp only [area, D, he.eq_of_nhds, he.fderiv_eq]

theorem area_comp (hf : ContDiff ℝ 2 f) {φ ψ : ℝ → ℝ} {x y r s : ℝ}
    (hx : HasDerivAt φ r x) (hy : HasDerivAt ψ s y) :
    area (fun p : Plane => f (φ p.1, ψ p.2)) ex ey (x,y) =
      area f ex ey (φ x, ψ y) * r * s := by
  let g := fun p : Plane => f (φ p.1, ψ p.2)
  have hm := (hf.differentiable (by norm_num) (φ x,ψ y)).hasFDerivAt
  have hg : DifferentiableAt ℝ g (x,y) := by
    exact hm.differentiableAt.comp (x,y)
      ((hx.differentiableAt.comp _ differentiableAt_fst).prodMk
        (hy.differentiableAt.comp _ differentiableAt_snd))
  have hu := hg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hv := hg.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  change HasDerivAt (fun z => f (φ z, ψ y)) (D ex g (x,y)) x at hu
  change HasDerivAt (fun z => f (φ x, ψ z)) (D ey g (x,y)) y at hv
  have h1 : D ex g (x,y) = r • D ex f (φ x,ψ y) := by
    rw [hu.unique (hm.comp_hasDerivAt x (hx.prodMk (hasDerivAt_const x (ψ y))))]
    rw [D, ← map_smul]
    simp [ex]
  have h2 : D ey g (x,y) = s • D ey f (φ x,ψ y) := by
    rw [hv.unique (hm.comp_hasDerivAt y ((hasDerivAt_const y (φ x)).prodMk hy))]
    rw [D, ← map_smul]
    simp [ey]
  change area g ex ey (x,y) = _
  have hcross (a b : V) : spinCross (r • a) (s • b) = s • r • spinCross a b := by
    rw [map_smul, map_smul]
    rfl
  rw [area, h1, h2, area, triple, triple, hcross,
    real_inner_smul_right, real_inner_smul_right]
  dsimp [g]
  ring

theorem area_oddX (hf : ContDiff ℝ 2 f)
    (he : ∀ x y : ℝ, 1/2 < |x| → f (-x,y) = f (x,y))
    {x : ℝ} (hx : 1/2 < |x|) (y : ℝ) :
    area f ex ey (-x,y) = -area f ex ey (x,y) := by
  have hl : (fun p : Plane => f (-p.1,p.2)) =ᶠ[𝓝 (x,y)] f :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_fst.abs).mem_nhds hx)
      fun p hp => he _ _ hp
  have h := area_congr hl
  rw [area_comp hf (φ := fun z => -z) (hasDerivAt_id' x).neg (hasDerivAt_id' y)] at h
  linarith

theorem area_oddY (hf : ContDiff ℝ 2 f)
    (he : ∀ x y : ℝ, 1/2 < |y| → f (x,-y) = f (x,y))
    {y : ℝ} (hy : 1/2 < |y|) (x : ℝ) :
    area f ex ey (x,-y) = -area f ex ey (x,y) := by
  have hl : (fun p : Plane => f (p.1,-p.2)) =ᶠ[𝓝 (x,y)] f :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_snd.abs).mem_nhds hy)
      fun p hp => he _ _ hp
  have h := area_congr hl
  rw [area_comp hf (ψ := fun z => -z) (hasDerivAt_id' x) (hasDerivAt_id' y).neg] at h
  linarith

def four (q : Plane → ℝ) (p : Plane) :=
  q (p.1,p.2) + q (-p.1,p.2) + q (p.1,-p.2) + q (-p.1,-p.2)

theorem four_zeroX (hf : ContDiff ℝ 2 f)
    (he : ∀ x y : ℝ, 1/2 < |x| → f (-x,y) = f (x,y))
    {x : ℝ} (hx : 1/2 < |x|) (y : ℝ) : four (area f ex ey) (x,y) = 0 := by
  simp only [four, area_oddX hf he hx]
  ring

theorem four_zeroY (hf : ContDiff ℝ 2 f)
    (he : ∀ x y : ℝ, 1/2 < |y| → f (x,-y) = f (x,y))
    {y : ℝ} (hy : 1/2 < |y|) (x : ℝ) : four (area f ex ey) (x,y) = 0 := by
  simp only [four, area_oddY hf he hy]
  ring

theorem area_eq_core (H : Lift B f) {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    area (capped B f v) ex ey (x,y) = area (core B f) ex ey (x,y) := by
  apply area_congr
  have hx' : ∀ᶠ p : Plane in 𝓝 (x,y), |p.1| < 1 :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds (by dsimp; linarith)
  have hy' : ∀ᶠ p : Plane in 𝓝 (x,y), |p.2| < 1 :=
    (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by dsimp; linarith)
  filter_upwards [hx',hy'] with p hp hq
  have hχ : Radial.χ 1 p = 1 := central hp.le hq.le
  have hu : ‖core B f p‖ = 1 := H.unit _
  simp [capped, blend, hχ, normalizeSpin, hu]

theorem four_eq (H : Lift B f) (hv : Avoids B f v) :
    four (area (capped B f v) ex ey) = four (area (core B f) ex ey) := by
  funext ⟨x,y⟩
  by_cases hx : 1/2 < |x|
  · have he : ∀ r s : ℝ, 1/2 < |r| → core B f (-r,s) = core B f (r,s) := by
      intro r s hr
      rw [edgeX H hr.le, edgeX H (by simpa using hr.le : 1/2 ≤ |-r|)]
    have he' : ∀ r s : ℝ, 1/2 < |r| → capped B f v (-r,s) = capped B f v (r,s) := by
      intro r s hr
      simp only [capped, blend, he r s hr, Radial.radial_eq, radial, neg_sq]
    exact (four_zeroX (capped_smooth H hv) he' hx y).trans
      (four_zeroX (core_smooth H) he hx y).symm
  by_cases hy : 1/2 < |y|
  · have he : ∀ r s : ℝ, 1/2 < |s| → core B f (r,-s) = core B f (r,s) := by
      intro r s hs
      rw [edgeY H hs.le, edgeY H (by simpa using hs.le : 1/2 ≤ |-s|)]
    have he' : ∀ r s : ℝ, 1/2 < |s| → capped B f v (r,-s) = capped B f v (r,s) := by
      intro r s hs
      simp only [capped, blend, he r s hs, Radial.radial_eq, radial, neg_sq]
    exact (four_zeroY (capped_smooth H hv) he' hy x).trans
      (four_zeroY (core_smooth H) he hy x).symm
  have hx' := not_lt.mp hx
  have hy' := not_lt.mp hy
  simp only [four, area_eq_core H hx' hy',
    area_eq_core H (by simpa using hx' : |-x| ≤ 1/2) hy',
    area_eq_core H hx' (by simpa using hy' : |-y| ≤ 1/2),
    area_eq_core H (by simpa using hx' : |-x| ≤ 1/2) (by simpa using hy' : |-y| ≤ 1/2)]

/-! ### Integrals on a square containing the entire transition region -/

def region : Box := ⟨-4,4,-4,4,by norm_num,by norm_num⟩

theorem region_compact : IsCompact region.base := isCompact_Icc.prod isCompact_Icc

theorem refl_integral (q : ℝ → ℝ) :
    (∫ x in Icc (-4 : ℝ) 4, q (-x)) = ∫ x in Icc (-4 : ℝ) 4, q x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_neg, neg_neg, intervalIntegral.integral_of_le (by norm_num),
      integral_Icc_eq_integral_Ioc]

theorem four_integral {q : Plane → ℝ} (hq : Continuous q) :
    (∫ p in region.base, four q p) = 4 * ∫ p in region.base, q p := by
  let X' := fun p : Plane => q (-p.1,p.2)
  let Y' := fun p : Plane => q (p.1,-p.2)
  let W := fun p : Plane => q (-p.1,-p.2)
  have hx : Continuous X' := by unfold X'; fun_prop
  have hy : Continuous Y' := by unfold Y'; fun_prop
  have hw : Continuous W := by unfold W; fun_prop
  have hi {g : Plane → ℝ} (hc : Continuous g) : Integrable g (volume.restrict region.base) :=
    hc.continuousOn.integrableOn_compact region_compact
  have ex' : (∫ p in region.base, X' p) = ∫ p in region.base, q p := by
    rw [region.planar_slice hx, region.planar_slice hq]
    exact refl_integral (fun x => ∫ y in Icc (-4 : ℝ) 4, q (x,y))
  have ey' : (∫ p in region.base, Y' p) = ∫ p in region.base, q p := by
    rw [region.planar_slice hy, region.planar_slice hq]
    exact integral_congr_ae (Eventually.of_forall fun x => refl_integral (fun y => q (x,y)))
  have ew : (∫ p in region.base, W p) = ∫ p in region.base, X' p := by
    rw [region.planar_slice hw, region.planar_slice hx]
    exact integral_congr_ae (Eventually.of_forall fun x => refl_integral (fun y => q (-x,y)))
  change (∫ p in region.base, q p + X' p + Y' p + W p) = _
  have h₁ := integral_add (((hi hq).add (hi hx)).add (hi hy)) (hi hw)
  have h₂ := integral_add ((hi hq).add (hi hx)) (hi hy)
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁, h₂, integral_add (hi hq) (hi hx), ew, ex', ey']
  ring

theorem area_capped (H : Lift B f) (hv : Avoids B f v) :
    (∫ p in region.base, area (capped B f v) ex ey p) =
      ∫ p in region.base, area (core B f) ex ey p := by
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  rw [← four_integral (smooth_area (capped_smooth H hv) ex ey).continuous,
    ← four_integral (smooth_area (core_smooth H) ex ey).continuous, four_eq H hv]

/-- The change of parameter is valid without a strictly positive derivative at the ends. -/
theorem step_integral {q : ℝ → ℝ} (hq : Continuous q) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc (-4 : ℝ) 4, q (step a b x) * deriv (step a b) x) =
      ∫ x in Icc a b, q x := by
  have hc := step_smooth a b
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h := intervalIntegral.integral_comp_mul_deriv (a := -4) (b := 4)
    (fun x _ => (hc.differentiable (by norm_num) x).hasDerivAt)
    (hc.continuous_deriv (by norm_num)).continuousOn hq
  rw [left a b (by norm_num : (-4 : ℝ) ≤ -(1/2)),
      right a b (by norm_num : 1/2 ≤ (4 : ℝ)), intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc] at h
  exact h

theorem area_core (H : Lift B f) :
    (∫ p in region.base, area (core B f) ex ey p) = ∫ p in B.base, area f ex ey p := by
  let q := area f ex ey
  have hc : Continuous q := (smooth_area H.smooth _ _).continuous
  have hs (x : ℝ) :
      (∫ y in Icc (-4 : ℝ) 4, area (core B f) ex ey (x,y)) =
        (∫ y in Icc B.c B.d, q (step B.a B.b x,y)) * deriv (step B.a B.b) x := by
    rw [← step_integral (q := fun y => q (step B.a B.b x,y)) (by fun_prop) B.hy,
      ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h := area_comp H.smooth
      ((step_smooth B.a B.b).differentiable (by norm_num) x).hasDerivAt
      ((step_smooth B.c B.d).differentiable (by norm_num) y).hasDerivAt
    exact h.trans (mul_right_comm _ _ _)
  have hq : Continuous (fun x => ∫ y in Icc B.c B.d, q (x,y)) :=
    continuous_parametric_integral_of_continuous (f := fun x y => q (x,y))
      (by fun_prop) isCompact_Icc
  rw [region.planar_slice (smooth_area (core_smooth H) _ _).continuous, B.planar_slice hc]
  change (∫ x in Icc (-4 : ℝ) 4, ∫ y in Icc (-4 : ℝ) 4, area (core B f) ex ey (x,y)) = _
  simp_rw [hs]
  exact step_integral hq B.hx

/-! ### Finite energy and the equality of signed integrals -/

theorem outside {p : Plane} (hp : p ∉ region.base) : 4 < ‖p‖ := by
  contrapose! hp
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hp
  exact hp

theorem D_zero (w : Plane) {p : Plane} (hp : p ∉ region.base) :
    D w (capped B f v) p = 0 := by
  have he : capped B f v =ᶠ[𝓝 p] fun _ => normalizeSpin v := by
    filter_upwards [region_compact.isClosed.isOpen_compl.mem_nhds hp] with z hz
    have hχ : Radial.χ 1 z = 0 := by
      apply Radial.zero
      exact (by norm_num [radius] : 2 * radius 1 ≤ 4).trans
        ((outside hz).le.trans (max_norm_le_radial z))
    simp [capped,blend,hχ]
  rw [D, he.fderiv_eq]
  simp

theorem finite (H : Lift B f) (hv : Avoids B f v) (w : Plane) :
    MemLp (D w (capped B f v)) 2 volume := by
  have hc := (smooth_D (capped_smooth H hv) w).continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine (hc.norm.pow 2).integrable_of_hasCompactSupport ?_
  apply HasCompactSupport.of_support_subset_isCompact region_compact
  intro p hp
  by_contra h
  exact hp (by simp [D_zero w h])

/-- The planar integral of the capped map is exactly the integral over one cell.
All operations preserve the normalization by 4π and its sign. -/
theorem integral_eq (H : Lift B f) (hv : Avoids B f v) :
    (∫ p, area (capped B f v) ex ey p) = ∫ p in B.base, area f ex ey p := by
  rw [← area_core H, ← area_capped H hv]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  simp [area, D_zero ex hp, triple]

end Cell

end MicromagneticDynamicsLaw.Degree
