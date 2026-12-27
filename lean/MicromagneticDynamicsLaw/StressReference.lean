-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressDemag

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

open scoped Matrix ContDiff

namespace Demag

/-! ## The constant reference on a planar slab -/

/-- The normal component of the constant spin. -/
def background (ref : Vec) : Vec := WithLp.toLp 2 ![0,0,ref 2]

/-- A potential for the unit normal field inside the film and zero outside. -/
def height (h : ℝ) (p : Space) := min (max p.1 (-(h/2))) (h/2)

theorem height_lipschitz (h : ℝ) : LipschitzWith 1 (height h) :=
  (LipschitzWith.prod_fst.max_const (-(h/2))).min_const (h/2)

theorem height_gradient {h : ℝ} (hh : 0 < h) (ref : Vec) :
    ∀ᵐ p ∂volume, ref 2 • grad (height h) p =
      (slab h).indicator (fun _ => background ref) p := by
  have ha (a : ℝ) : ∀ᵐ p : Space ∂volume, p.1 ≠ a := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ z : ℝ, z ≠ a by simp [ae_iff])
  filter_upwards [ha (-(h/2)),ha (h/2)] with p hl hr
  by_cases hp : p ∈ slab h
  · have h1 := lt_of_le_of_ne hp.1.1 (Ne.symm hl)
    have h2 := lt_of_le_of_ne hp.1.2 hr
    have he : height h =ᶠ[𝓝 p] Prod.fst := by
      filter_upwards [((isOpen_lt continuous_const continuous_fst).mem_nhds h1),
        ((isOpen_lt continuous_fst continuous_const).mem_nhds h2)] with q hq1 hq2
      exact (min_eq_left (show max q.1 (-(h/2)) ≤ h/2 from
        max_le hq2.le (by linarith))).trans (max_eq_left hq1.le)
    rw [indicator_of_mem hp]
    ext i
    fin_cases i <;> simp [grad,D,he.fderiv_eq,fderiv_fst,planeDir,normal,background]
  have ho : p.1 < -(h/2) ∨ h/2 < p.1 := by
    by_contra! he
    exact hp ⟨he,mem_univ _⟩
  have he : ∃ a : ℝ, height h =ᶠ[𝓝 p] fun _ => a := by
    rcases ho with ho|ho
    · refine ⟨-(h/2),?_⟩
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds ho] with q hq
      rw [height,max_eq_right hq.le,min_eq_left (by linarith)]
    · refine ⟨h/2,?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ho] with q hq
      exact min_eq_right (hq.le.trans (le_max_left _ _))
  obtain ⟨a,he⟩ := he
  rw [indicator_of_notMem hp]
  ext i
  fin_cases i <;> simp [grad,D,he.fderiv_eq]

variable {F : Film} {φ : Space → ℝ}

theorem tangential (ref : Vec) (p : Space) :
    ⟪ref - background ref,grad φ p⟫ = D (planeDir (ref 0,ref 1)) φ p := by
  have he : planeDir (ref 0,ref 1) = ref 0 • planeDir ex + ref 1 • planeDir ey := by
    simp [planeDir,ex,ey,Prod.smul_mk,Prod.mk_add_mk]
  rw [he,spin_dot]
  simp [D,grad,background,map_add,map_smul]
  rw [show Matrix.vecHead (Matrix.vecTail (Matrix.vecTail ref.ofLp)) = ref 2 from rfl,
    sub_self,zero_mul,add_zero]
  rfl

/-- The planar part of the constant spin pairs to zero against all compact
potential gradients. This is the reference weak Poisson equation. -/
theorem background_pair (hS : F.S = slab F.h) (ref : Vec)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (fun p => ⟪ref - background ref,grad φ p⟫) F.μ ∧
    (∫ p, ⟪ref - background ref,grad φ p⟫ ∂F.μ) = 0 := by
  simp_rw [tangential]
  let v : Dynamics.Plane := (ref 0,ref 1)
  have hD : Continuous (D (planeDir v) φ) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (D (planeDir v) φ) F.μ :=
    hD.integrable_of_hasCompactSupport (hk.fderiv_apply (𝕜 := ℝ) _)
  refine ⟨hi,integral_planar hS (hc.continuous.integrable_of_hasCompactSupport hk) hi v ?_⟩
  intro z _ x
  have hd := ((hc.differentiable (by simp)) (z,x)).hasFDerivAt.hasLineDerivAt (planeDir v)
  simpa [HasLineDerivAt,planeDir,D,Prod.smul_mk,Prod.mk_add_mk] using hd

/-- With the normal constant added on the slab, the projected L² deviation
solves the weak Poisson equation for the full spin. The constant contribution
is moved to the right before integration. -/
theorem poisson (hS : F.S = slab F.h) {ref : Vec} {f : Space → Vec}
    (hm : MemLp (fun p => f p - ref) 2 F.μ)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ p, ⟪P (extend F (excess F ref f)) p,grad φ p⟫) =
      ∫ p, ⟪f p - background ref,grad φ p⟫ ∂F.μ := by
  let u := hm.toLp _
  let w := (grad_square hc hk).toLp _
  have he : w =ᵐ[volume] grad φ := (grad_square hc hk).coeFn_toLp
  have hw : w ∈ potentialSpace :=
    (Submodule.span ℝ gradients).le_topologicalClosure (Submodule.subset_span ⟨φ,hc,hk,he⟩)
  have ho := Submodule.starProjection_inner_eq_zero (extend F u) w hw
  rw [inner_sub_left,sub_eq_zero] at ho
  have hi : Integrable (fun p => ⟪f p - ref,grad φ p⟫) F.μ :=
    inner_integrable hm ((grad_square hc hk).mono_measure Measure.restrict_le_self)
  obtain ⟨hb,zero⟩ := background_pair hS ref hc hk
  rw [excess_eq hm]
  calc
    _ = ⟪P (extend F u),w⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he] with p hp
      exact congrArg (fun x => ⟪P (extend F u) p,x⟫) hp.symm
    _ = ⟪u,restrict F w⟫ := by
      rw [P,← ho,extend,ContinuousLinearMap.adjoint_inner_left]
    _ = ∫ p, ⟪f p - ref,grad φ p⟫ ∂F.μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp,restrict_ae F w,ae_restrict_of_ae he] with p hp hq hr
      rw [hq,hr,show u p = _ from hp]
    _ = _ := by
      rw [← add_zero (∫ p, ⟪f p - ref,grad φ p⟫ ∂F.μ),← zero,← integral_add hi hb]
      apply integral_congr_ae
      filter_upwards with p
      rw [← inner_add_left,sub_add_sub_cancel]

end Demag

end MicromagneticDynamicsLaw.Stress
