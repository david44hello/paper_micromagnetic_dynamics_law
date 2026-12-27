-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueField

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether Noether.Cylinder Fourier.Periodic

variable {L h : ℝ} [Fact (0 < L)] (D : Model L h)

/-- Smooth exterior test gradients are integrable as well as square integrable. -/
theorem test_integrable (w : Ext L) (hw : w ∈ generators L) : Integrable w (μ L) := by
  obtain ⟨g,rfl⟩ := (gen_iff w).mp hw
  exact (g.vector_cont.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset g.compact (isClosed_tsupport _) g.vector_support)).congr
      g.gradient_ae.symm

theorem field_pair (w : Ext L) (hw : w ∈ generators L) :
    Integrable (fun p => ⟪D.H p,w p⟫) (μ L) := by
  obtain ⟨C,hC⟩ := D.field.bounded
  apply ((test_integrable w hw).norm.const_mul C).mono'
    (D.field.measurable.inner (Lp.aestronglyMeasurable w))
  filter_upwards [hC] with p hp
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

def refGradient (p : Point L) : Vec := (-D.M⁻¹) • D.H p

theorem reference_poisson (hX : D.X = TestFamily.exterior L) :
    DMI.Poisson D.X (refGradient D) ((slab L h).film.indicator D.P.reference.r) := by
  intro w hw
  have h₁ := field_pair D w (hX ▸ hw : w ∈ (TestFamily.exterior L).gradients)
  obtain ⟨h₂,h₃⟩ := D.sol w hw
  let f := (slab L h).film.indicator D.P.reference.r
  have he : (fun p => ⟪(slab L h).induction D.P.reference.r D.H D.M p,w p⟫) =
      fun p => ⟪D.H p,w p⟫ + D.M * ⟪f p,w p⟫ := by
    funext p
    rw [Slab.induction, inner_add_left, real_inner_smul_left]
  rw [he] at h₂ h₃
  have hM := D.positive
  have h₄ : Integrable (fun p => ⟪f p,w p⟫) (μ L) := by
    apply ((h₂.sub h₁).const_mul D.M⁻¹).congr
    filter_upwards with p
    simp only [Pi.sub_apply, add_sub_cancel_left, inv_mul_cancel_left₀ hM.ne']
  rw [integral_add h₁ (h₄.const_mul _), integral_const_mul] at h₃
  simp only [refGradient,real_inner_smul_left]
  refine ⟨h₁.const_mul _,h₄,?_⟩
  rw [integral_const_mul]
  change -D.M⁻¹ * (∫ p, ⟪D.H p,w p⟫ ∂μ L) = ∫ p, ⟪f p,w p⟫ ∂μ L
  rw [eq_neg_of_add_eq_zero_left h₃, neg_mul_neg, inv_mul_cancel_left₀ hM.ne']

variable (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
  (Di Db μ₀ : ℝ) {u : Noether.Field (sectionMeasure L h)}

/-- The same interior gradient as in the torque is the horizontal part
of the unique axial Poisson solution in the affine gradient class. -/
theorem axial_solution (hX : D.X = TestFamily.exterior L)
    (hs : OnSphere D.P.reference u) :
    let B := slab L h
    let F := medium D A Φ Di Db μ₀
    ∃! d : Ext L, d ∈ D.X.gradientSpace ∧
      DMI.Poisson D.X (fun p => refGradient D p + d p)
        (B.film.indicator (fun p => D.P.reference.wall u p 2 • DMI.z)) ∧
      (∀ᵐ p ∂cyl (sectionMeasure L h), axialField F u p =
        tangent DMI.z (refGradient D p + d p)) := by
  intro B F
  rw [axialField_eq F hs]
  have hr : ∀ᵐ p ∂cyl (sectionMeasure L h), D.P.reference.H p = (-D.M) • refGradient D p := by
    filter_upwards [D.inside] with p hp
    change D.P.H p = _
    rw [refGradient, hp, smul_smul, neg_mul_neg, mul_inv_cancel₀ D.positive.ne', one_smul]
  exact DMI.axial_solution B D.X D.P.tails hs D.positive.ne' (reference_poisson D hX) hr

/-- A supplied solution of the weak axial problem gives precisely the
pairing in Term II. No L² condition is imposed on the background. -/
theorem termII_poisson (hX : D.X = TestFamily.exterior L)
    (hs : OnSphere D.P.reference u)
    (d : Ext L) (hd : d ∈ D.X.gradientSpace)
    (hp : DMI.Poisson D.X (fun p => refGradient D p + d p)
      ((slab L h).film.indicator (fun p => D.P.reference.wall u p 2 • DMI.z))) :
    let f := fun p => ⟪rot D.P.tails u p, tangent DMI.z (refGradient D p + d p)⟫
    Integrable f (cyl (sectionMeasure L h)) ∧
      termII (medium D A Φ Di Db μ₀) u =
        μ₀ * D.M^2 * ∫ p, f p ∂cyl (sectionMeasure L h) := by
  intro f
  obtain ⟨w,⟨hw,hq,he⟩,_⟩ := axial_solution D A Φ Di Db μ₀ hX hs
  have hiff := DMI.axial_poisson_iff (slab L h) D.X D.P.tails hs (reference_poisson D hX)
  have hdw := ((hiff d hd).mp hp).trans ((hiff w hw).mp hq).symm
  let F := medium D A Φ Di Db μ₀
  have hpair : (fun p => ⟪rot D.P.tails u p, axialField F u p⟫) =ᵐ[cyl (sectionMeasure L h)] f := by
    filter_upwards [he] with p hv
    unfold f
    rw [hdw]
    exact congrArg (fun v : Vec => ⟪rot D.P.tails u p,v⟫) hv
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr hpair,?_⟩
  rw [termII, L2.inner_def, ← integral_congr_ae hpair]
  rfl

end MicromagneticDynamicsLaw.Torque
