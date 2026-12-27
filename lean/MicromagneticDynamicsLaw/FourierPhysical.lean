-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierTranslate

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-- Physical periodic reference data. The solenoidal equation is the
Noether weak induction equation. No identification of projected and
Fourier fields or translation law is included. -/
structure Model (L h : ℝ) [Fact (0 < L)] where
  P : Profile (sectionMeasure L h)
  X : TestSpace (transverse L)
  realizes : Realizes X
  products : ContainsProducts X
  M : ℝ
  positive : 0 < M
  H : Point L → Spin
  field : ReferenceField H
  inside : ∀ᵐ p ∂cyl (sectionMeasure L h), H p = P.H p
  sol : X.Solenoidal ((Cylinder.slab L h).induction P.reference.r H M)
  reg : ContDiff ℝ 1 (profileZ P)
  compact : HasCompactSupport (deriv (profileZ P))

variable {h : ℝ}

def twistContrast (P : Profile (sectionMeasure L h)) (d : ℝ) (x : ℝ) :=
  normal d x - profileZ P x

theorem Model.contrast (D : Model L h) {d : ℝ} (hd : 0 < d) :
    Contrast (twistContrast D.P d) := by
  have hr (x : ℝ) : |profileZ D.P x| ≤ 1 :=
    (PiLp.norm_apply_le (D.P.r x) 2).trans_eq (D.P.unit x)
  have hi : Integrable (twistContrast D.P d) := by
    apply normal_excess_L1 hd D.P.positive.le D.reg.continuous hr
    · intro x hx
      simp [profileZ, D.P.left x hx.le, ez]
    · intro x hx
      simp [profileZ, D.P.right x hx.le, ez]
  have h₂ : MemLp (twistContrast D.P d) 2 := by
    apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    simp only [sq]
    apply hi.bdd_mul (c := 2) hi.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, twistContrast]
    refine (abs_sub _ _).trans ?_
    rw [normal, abs_neg]
    linarith [hr x, abs_tanh_lt_one (x / d)]
  have hc : ContDiff ℝ 1 (normal d) := (normal_smooth d).of_le (by simp)
  have he : deriv (twistContrast D.P d) = deriv (normal d) - deriv (profileZ D.P) := by
    ext x
    exact (((hc.differentiable one_ne_zero x).hasDerivAt).sub
      (D.reg.differentiable one_ne_zero x).hasDerivAt).deriv
  refine ⟨hc.sub D.reg, hi, h₂, ?_, ?_⟩
  · rw [he, normal_deriv]
    exact (charge_L1 hd).neg.sub
      ((D.reg.continuous_deriv le_rfl).integrable_of_hasCompactSupport D.compact)
  · rw [he, normal_deriv]
    exact (charge_L2 hd).neg.sub
      ((D.reg.continuous_deriv le_rfl).memLp_of_hasCompactSupport D.compact)

def Model.correction (D : Model L h) {d : ℝ} (hd : 0 < d) : Field (sectionMeasure L h) :=
  (D.X.exterior (Cylinder.slab L h)).interior (vertical L h (D.contrast hd).l2)

/-- The planar part of −H/M including the Helmholtz projection of the
normal excess. Complex coordinates stand for the ordered pair (x,y). -/
def Model.planar (D : Model L h) {d : ℝ} (hd : 0 < d) (p : Point L) : ℂ :=
  ⟨-(D.P.H p 0) / D.M + D.correction hd p 0,
   -(D.P.H p 1) / D.M + D.correction hd p 1⟩

theorem Model.planar_eq (D : Model L h) (hl : Liouville L) (hh : 0 < h)
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      D.planar hd p = sheetField (h/2) (deriv (normal d)) p.2.2 p.1 := by
  have hr := reference_x hl hh D.reg D.compact D.products D.field D.inside D.sol
  have hc := vertical_interior hl hh (D.contrast hd)
  have he : D.correction hd = (cylinder L h).interior (vertical L h (D.contrast hd).l2) := by
    let u := vertical L h (D.contrast hd).l2
    let B := Cylinder.slab L h
    change B.Z.toContinuousLinearMap.adjoint ((D.X.exterior B).P u) = _
    rw [realizes_P D.realizes]
    rfl
  have hn : ContDiff ℝ 1 (normal d) := (normal_smooth d).of_le (by simp)
  have hdiff : deriv (twistContrast D.P d) =
      fun x => deriv (normal d) x - deriv (profileZ D.P) x :=
    funext fun x => ((hn.differentiable one_ne_zero x).hasDerivAt.sub
      (D.reg.differentiable one_ne_zero x).hasDerivAt).deriv
  have hi : Integrable (deriv (normal d)) := by rw [normal_deriv]; exact (charge_L1 hd).neg
  have h₂ : MemLp (deriv (normal d)) 2 := by rw [normal_deriv]; exact (charge_L2 hd).neg
  have hi' : Integrable (deriv (profileZ D.P)) :=
    (D.reg.continuous_deriv le_rfl).integrable_of_hasCompactSupport D.compact
  have h₂' : MemLp (deriv (profileZ D.P)) 2 :=
    (D.reg.continuous_deriv le_rfl).memLp_of_hasCompactSupport D.compact
  filter_upwards [hr, hc, D.P.H_y] with p hx hp hy
  rw [hdiff, sheet_sub (half_pos hh) hi h₂ hi' h₂', Complex.sub_re] at hp
  rw [planar, he, hx, hp.1, hy, hp.2]
  have := D.positive
  conv_rhs => rw [← sheetField_real]
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    field_simp
    ring
  · simp

theorem cycle_inside (L : ℝ) [Fact (0 < L)] (h : ℝ) :
    MeasurePreserving (cycle L) (cyl (sectionMeasure L h)) (Fourier.slab volume (h/2)) := by
  rw [Cylinder.inside_eq, neg_div]
  exact (measurePreserving_prodAssoc _ _ _).comp Measure.measurePreserving_swap

/-- The ratio uses the physical zero extension, projection, restriction and
reference field in Noether coordinates. C is the common material factor. -/
def Model.ratio (D : Model L h) (C : ℝ) {d : ℝ} (hd : 0 < d) (δ : ℝ) :=
  (C * ∫ p, ⟪Complex.I * twist d δ p.2.2 p.1, D.planar hd p⟫ ∂cyl (sectionMeasure L h)) /
  (C * ∫ p, 1 - normal d p.1 ^ 2 ∂cyl (sectionMeasure L h))

theorem Model.ratio_eq (D : Model L h) (hl : Liouville L) (hh : 0 < h)
    (C : ℝ) {d : ℝ} (hd : 0 < d) (δ : ℝ) :
    D.ratio C hd δ = Fourier.ratio (volume : Measure (AddCircle L)) C h d δ := by
  have he := cycle_inside L h
  unfold ratio Fourier.ratio torqueII
  rw [← he.integral_comp' (fun q => torqueDensity (h/2) d δ q.2),
    ← he.integral_comp' (fun q => 1 - normal d q.2.2 ^ 2)]
  congr 2
  apply integral_congr_ae
  filter_upwards [D.planar_eq hl hh hd] with p hp
  rw [hp]
  rfl

/-- Identification and the logarithmic limit with the actual periodic
Helmholtz projection, allowing the reference data to vary with thickness. -/
theorem projected_limit (hl : Liouville L)
    {ι : Type*} {l : Filter ι} {C : ℝ} (hC : 0 < C) {h d : ι → ℝ}
    (D : ∀ i, Model L (h i)) (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 < d i)
    (hR : Tendsto (fun i => h i / d i) l atTop) :
    Tendsto (fun i => limUnder (𝓝[>] 0) ((D i).ratio C (hd i))) l (𝓝 (log 2)) := by
  refine (twisted_limit (volume : Measure (AddCircle L)) hC hh hd hR).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [show (D i).ratio C (hd i) = _ from funext ((D i).ratio_eq hl (hh i) C (hd i))]

end Periodic

end MicromagneticDynamicsLaw.Fourier
