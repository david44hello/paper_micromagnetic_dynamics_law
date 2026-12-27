-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.WallProfile

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace


open Sharp Real MicromagneticDynamicsLaw.Fourier
open scoped Filter

variable {Δ b x c : ℝ} {e : Vec}

theorem canonical_axial (he : e 2 = 0) (Δ b x : ℝ) :
    canonical Δ b e x 2 = -tanh ((x-b)/Δ) := by
  simp [canonical, he, Walker.ez, EuclideanSpace.single]

theorem canonical_unit (he : e 2 = 0) (hu : ‖e‖ = 1) (Δ b x : ℝ) :
    ‖canonical Δ b e x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [canonical, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, axial_dot,
    he, norm_smul, norm_smul, ez_unit, hu, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  change sech ((x-b)/Δ) ^ 2 - _ + _ = _
  rw [sech_sq]
  ring

/-- The scalar components of a moving canonical profile are differentiable
for any differentiable longitudinal argument. -/
theorem canonical_component {u : ℝ → ℝ} {a r : ℝ} (hd : HasDerivAt u a r)
    (he : e 2 = 0) (Δ b : ℝ) (j : Fin 3) :
    HasDerivAt (fun z => canonical Δ b e (u z) j)
      (((-(a/Δ)) • tangent (canonical Δ b e (u r)) Walker.ez : Vec) j) r := by
  have hy := (hd.sub_const b).div_const Δ
  have hh := (((sech_deriv _).comp r hy).mul_const (e j)).sub
    (((tanh_deriv _).comp r hy).mul_const (Walker.ez j))
  rw [tangent, axial_dot, canonical_axial he]
  apply hh.congr_deriv
  rw [sech_sq]
  simp only [canonical, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sech]
  ring

theorem canonical_dx (he : e 2 = 0) (Δ b x : ℝ) (j : Fin 3) :
    HasDerivAt (fun z => canonical Δ b e z j)
      (((-(1/Δ)) • tangent (canonical Δ b e x) Walker.ez : Vec) j) x :=
  canonical_component (hasDerivAt_id' x) he Δ b j

theorem canonical_dt (he : e 2 = 0) (Δ b x c t : ℝ) (j : Fin 3) :
    HasDerivAt (fun r => canonical Δ b e (x-c*r) j)
      (((c/Δ) • tangent (canonical Δ b e (x-c*t)) Walker.ez : Vec) j) t := by
  simpa only [neg_div, neg_neg, mul_one] using
    canonical_component (((hasDerivAt_id' t).const_mul c).const_sub x) he Δ b j

/-- Equality on a full-measure set determines the derivative wherever
both representatives agree and have an ordinary derivative. -/
lemma deriv_ae_unique {f g : ℝ → ℝ} {a d : ℝ} (h : f =ᵐ[volume] g)
    (hx : f x = g x) (hf : HasDerivAt f a x) (hg : HasDerivAt g d x) : a = d := by
  let D := {z | f z = g z}
  have hh : Dense D := Measure.dense_of_ae h
  have hacc : AccPt x (𝓟 D) := by
    rw [accPt_principal_iff_nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot]
    exact hh.sdiff_singleton x x
  exact hacc.uniqueDiffWithinAt.eq_deriv _ hf.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr (fun _ hz => hz) hx)

/-- An a.e. canonical wall on a line satisfies the first-order profile
equation for any representative having the prescribed a.e. derivatives. -/
theorem canonical_converse {m dx : ℝ → Vec} (he : e 2 = 0)
    (hp : ∀ᵐ z, m z = canonical Δ b e z)
    (hd : ∀ᵐ z, ∀ j, HasDerivAt (fun r => m r j) (dx z j) z) :
    ∀ᵐ z, dx z = (-(1/Δ)) • tangent (m z) Walker.ez := by
  filter_upwards [hp,hd] with z hz hd'
  rw [hz]
  ext j
  exact deriv_ae_unique (hp.mono fun _ hr => congrArg (fun v : Vec => v j) hr)
    (congrArg (fun v : Vec => v j) hz) (hd' j) (canonical_dx he Δ b z j)

theorem line_iff {m dx : ℝ → Vec} (L : Line m dx) (hΔ : 0 < Δ) :
    (∀ᵐ z, dx z = (-(1/Δ)) • tangent (m z) Walker.ez) ↔
    ∃ b : ℝ, ∃ e : Vec, ‖e‖ = 1 ∧ e 2 = 0 ∧ ∀ᵐ z, m z = canonical Δ b e z := by
  refine ⟨L.shape hΔ, ?_⟩
  rintro ⟨b,e,_,he,hp⟩
  have hf : ∀ᵐ z, L.f z = canonical Δ b e z := by
    filter_upwards [L.agrees,hp] with z h1 h2
    exact h1.symm.trans h2
  filter_upwards [canonical_converse he hf L.derivative, L.agrees] with z hd hz
  rwa [hz]


theorem tangent_sq (he : e 2 = 0) (hu : ‖e‖ = 1) (Δ b x : ℝ) :
    ‖tangent (canonical Δ b e x) Walker.ez‖ ^ 2 = sech ((x-b)/Δ) ^ 2 := by
  rw [tangent, axial_dot, canonical_axial he, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm, axial_dot, canonical_axial he, norm_smul, Real.norm_eq_abs,
    canonical_unit he hu, ez_unit, mul_one, sq_abs, sech_sq]
  ring

/-- Exact integrals on a longitudinal line for arbitrary transverse
orientation, center and speed. The derivatives are the ordinary
derivatives computed in canonical_dx and canonical_dt. -/
theorem canonical_integrals (he : e 2 = 0) (hu : ‖e‖ = 1) (hΔ : 0 < Δ) (b c : ℝ) :
    let u := canonical Δ b e
    let dx := fun x => (-(1/Δ)) • tangent (u x) Walker.ez
    let dt := fun x => (c/Δ) • tangent (u x) Walker.ez
    (∫ x, 1 - (u x 2)^2) = 2*Δ ∧
    (∫ x, ‖dx x‖^2) = 2/Δ ∧ (∫ x, ‖dt x‖^2) = 2*c^2/Δ ∧
    (∫ x, ⟪Walker.ez, dt x⟫) = 2*c ∧
    (∫ x, ⟪J (u x) (dx x), dt x⟫) = 0 := by
  have hm : (∫ x, sech ((x-b)/Δ)^2) = 2*Δ := by
    simpa only [Fourier.envelope] using
      (integral_sub_right_eq_self (fun x => Fourier.envelope Δ x ^ 2) b).trans
        (envelope_sq_mass hΔ)
  have hn (k : ℝ) : (∫ x, ‖k • tangent (canonical Δ b e x) Walker.ez‖^2) = k^2 * (2*Δ) := by
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tangent_sq he hu]
    rw [integral_const_mul, hm]
  have hz (x : ℝ) : ⟪Walker.ez, tangent (canonical Δ b e x) Walker.ez⟫ =
      sech ((x-b)/Δ)^2 := by
    rw [tangent, axial_dot, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ez_unit, real_inner_comm, axial_dot, canonical_axial he, sech_sq]
    ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [canonical_axial he, neg_sq, ← sech_sq]
    exact hm
  · rw [hn]
    field_simp
  · rw [hn]
    field_simp
  · simp_rw [real_inner_smul_right, hz]
    rw [integral_const_mul, hm]
    field_simp
  · simp only [map_smul, real_inner_smul_left, real_inner_smul_right, J_orth,
      mul_zero, integral_zero]

/-- A translating unit-width meridian has nonzero dissipation, zero
phase slip and equal width and stiffness per unit area. -/
theorem unit_line :
    let u := canonical 1 0 Walker.ex
    let dx := fun x => (-1 : ℝ) • tangent (u x) Walker.ez
    let dt := fun x => tangent (u x) Walker.ez
    (∫ x, 1 - (u x 2)^2) = 2 ∧ (∫ x, ‖dx x‖^2) = 2 ∧
    (∫ x, ‖dt x‖^2) = 2 ∧ (∫ x, ⟪Walker.ez, dt x⟫) = 2 ∧
    (∫ x, ⟪J (u x) (dx x), dt x⟫) = 0 := by
  simpa using canonical_integrals (e := Walker.ex) (by simp [Walker.ex, EuclideanSpace.single])
    (by simp [Walker.ex, EuclideanSpace.single]) (show (0:ℝ) < 1 by norm_num) 0 1

end MicromagneticDynamicsLaw.Limits
