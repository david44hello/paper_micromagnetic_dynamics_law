-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DegreeSpin

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Degree
open MicromagneticDynamicsLaw.Dynamics Complex

namespace Hopf

/-! ## A smooth positive eigenvector on a prescribed bounded set -/

structure Frame (f : Plane → V) where
  s : Plane → S
  smooth : ContDiff ℝ 2 s
  unit : ∀ p, ‖s p‖ = 1
  eigen : ∀ p, σ (f p) (s p) = s p

variable {f g : Plane → V}

theorem move (E : Frame f) (hg : ContDiff ℝ 2 g) (hu : ∀ p, ‖g p‖ = 1)
    (h : ∀ p, ‖f p - g p‖ < 2) : Nonempty (Frame g) := by
  let t := fun p => E.s p + σ (g p) (E.s p)
  have ht : ContDiff ℝ 2 t := E.smooth.add ((σ.contDiff.comp hg).clm_apply E.smooth)
  have hn (p : Plane) : t p ≠ 0 := step_ne (E.unit p) (E.eigen p) (h p)
  refine ⟨fun p => ‖t p‖⁻¹ • t p,
    ((ht.norm ℝ hn).inv (fun p => norm_ne_zero_iff.mpr (hn p))).smul ht, ?_, ?_⟩
  · intro p
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn p))
  · intro p
    rw [map_smul]
    exact congrArg (‖t p‖⁻¹ • ·) (fixed (hu p) _)

/-- Lift a contraction by finitely many short steps. Uniform continuity on a compact
set supplies the step size, with no regularity theorem for bundles needed. -/
theorem along (hf : ContDiff ℝ 2 f) (hu : ∀ p, ‖f p‖ = 1)
    {φ : Plane → Plane} (hφ : ContDiff ℝ 2 φ) {K : Set Plane}
    (hK : IsCompact K) (hφK : ∀ x, φ x ∈ K) : Nonempty (Frame (f ∘ φ)) := by
  let g := fun p : ℝ × Plane => f (p.1 • p.2)
  have hc : Continuous g := hf.continuous.comp (by fun_prop)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ) 1 ×ˢ K) hc.continuousOn) 2 (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let r := fun k : ℕ => (k:ℝ) / (n+1)
  have hr (k : ℕ) (hk : k ≤ n+1) : r k ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold r; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  let F := fun k : ℕ => fun x => f (r k • φ x)
  have hF (k : ℕ) (hk : k ≤ n+1) : Nonempty (Frame (F k)) := by
    induction k with
    | zero =>
      obtain ⟨s,hs,he⟩ := initial (hu 0)
      exact ⟨fun _ => s,contDiff_const,fun _ => hs,fun p => by simpa [F,r] using he⟩
    | succ k ih =>
      have hk' : k ≤ n+1 := le_trans (Nat.le_succ _) hk
      obtain ⟨E⟩ := ih hk'
      refine move E (hf.comp (f := fun x => r (k+1) • φ x) (by fun_prop)) (fun _ => hu _) ?_
      intro p
      have hh : dist (r k,φ p) (r (k+1),φ p) < δ := by
        rw [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq,
          show r k - r (k+1) = -(1 / ((n:ℝ)+1)) by unfold r; push_cast; ring,
          abs_neg, abs_of_pos (by positivity)]
        exact ⟨hn,hδ⟩
      rw [← dist_eq_norm]
      exact hd (r k,φ p) ⟨hr k hk',hφK p⟩ (r (k+1),φ p) ⟨hr _ hk,hφK p⟩ hh
  have he : F (n+1) = f ∘ φ := by
    funext p
    simp [F,r,div_self (by positivity : (n:ℝ)+1 ≠ 0)]
  rw [← he]
  exact hF _ le_rfl

/-- A global framed map agreeing locally with the given map on the whole closed ball. -/
theorem on_ball (hf : ContDiff ℝ 2 f) (hu : ∀ p, ‖f p‖ = 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ g : Plane → V, ContDiff ℝ 2 g ∧ Nonempty (Frame g) ∧
      ∀ p, ‖p‖ ≤ R → g =ᶠ[𝓝 p] f := by
  let b : ContDiffBump (0 : Plane) := ⟨R+1,R+2,by linarith,by linarith⟩
  let φ := fun p : Plane => b p • p
  have hc : ContDiff ℝ 2 φ := b.contDiff.smul contDiff_id
  have hb (p : Plane) : φ p ∈ Metric.closedBall 0 (R+2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hp : R+2 ≤ ‖p‖
    · have he : b p = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hp)
      simp [φ, he, show 0 ≤ R+2 by linarith]
    · rw [show φ p = b p • p from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (not_le.mp hp).le
  refine ⟨_,hf.comp hc,along hf hu hc (isCompact_closedBall _ _) hb,?_⟩
  intro p hp
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖p‖ < R+1 by linarith)] with q hq
  have he : b q = 1 := b.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hq.le)
  simp [φ,he]

/-! ## The connection and its curvature -/

namespace Frame

variable (E : Frame f)

/-- Real connection component, with positive sign for the phase of the eigenvector. -/
def A (v p : Plane) := (⟪E.s p,D v E.s p⟫_ℂ).im

theorem smooth_A (v : Plane) : ContDiff ℝ 1 (E.A v) :=
  imCLM.contDiff.comp ((E.smooth.of_le (by norm_num)).inner ℂ (smooth_D E.smooth v))

theorem phase (v p : Plane) : ⟪E.s p,D v E.s p⟫_ℂ = E.A v p * I := by
  have hh : (fun q => ⟪E.s q,E.s q⟫_ℂ) = fun _ => (1:ℂ) := by
    funext q
    rw [inner_self_eq_norm_sq_to_K, E.unit]
    simp
  have hd := E.smooth.differentiable (by norm_num) p
  have h := fderiv_inner_apply ℂ hd hd v
  rw [hh, fderiv_const_apply, ← inner_conj_symm (E.s p)] at h
  have hr := congrArg Complex.re h
  simp at hr
  rw [← inner_conj_symm (fderiv ℝ E.s p v) (E.s p), conj_re] at hr
  apply Complex.ext
  · simp only [D, mul_re, ofReal_re, I_re, ofReal_im, I_im]
    linarith
  · simp [A]

theorem direction (hf : ContDiff ℝ 2 f) (v p : Plane) :
    σ (D v f p) (E.s p) = (2:ℂ) • (D v E.s p - (E.A v p * I) • E.s p) := by
  have h := (σ.hasFDerivAt.comp p (hf.differentiable (by norm_num) p).hasFDerivAt).clm_apply
    (E.smooth.differentiable (by norm_num) p).hasFDerivAt
  simp only [Function.comp_def, E.eigen] at h
  have hd : D v E.s p = σ (f p) (D v E.s p) + σ (D v f p) (E.s p) :=
    congrArg (fun L : Plane →L[ℝ] S => L v) h.fderiv
  have hp := projection (E.unit p) (E.eigen p) (D v E.s p)
  rw [E.phase, mul_smul] at hp
  rw [smul_sub, ← hp, two_smul]
  rw [← sub_eq_iff_eq_add'.mpr hd]
  abel

theorem horizontal (hf : ContDiff ℝ 2 f) (v p : Plane) :
    ‖D v E.s p - (E.A v p * I) • E.s p‖ = ‖D v f p‖ / 2 := by
  have h := norm_act (D v f p) (E.s p)
  rw [E.direction hf, norm_smul, E.unit] at h
  norm_num at h
  linarith

theorem phase_area (hf : ContDiff ℝ 2 f) (v w p : Plane) :
    triple (f p) (D v f p) (D w f p) = 4 * (⟪D v E.s p,D w E.s p⟫_ℂ).im := by
  rw [← curvature (E.unit p) (E.eigen p), E.direction hf v, E.direction hf w,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_sub_right, inner_smul_right, inner_smul_right, ← inner_conj_symm (D v E.s p) (E.s p),
    E.phase, E.phase, inner_self_eq_norm_sq_to_K, E.unit]
  simp
  ring

theorem D_A (v w p : Plane) :
    D v (E.A w) p = (⟪E.s p,D v (D w E.s) p⟫_ℂ + ⟪D v E.s p,D w E.s p⟫_ℂ).im := by
  have hd := E.smooth.differentiable (by norm_num) p
  have hw := (smooth_D E.smooth w).differentiable (by simp) p
  have h := imCLM.hasFDerivAt.comp p (hd.inner ℂ hw).hasFDerivAt
  change fderiv ℝ (imCLM ∘ (fun q => ⟪E.s q,D w E.s q⟫_ℂ)) p v = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, fderiv_inner_apply ℂ hd hw]
  rfl

/-- The curl of the connection equals 2π times the normalized signed area density. -/
theorem curl (hf : ContDiff ℝ 2 f) (p : Plane) :
    D ex (E.A ey) p - D ey (E.A ex) p = 2 * Real.pi * area f ex ey p := by
  rw [E.D_A, E.D_A, mixed E.smooth p ex ey, ← inner_conj_symm (D ey E.s p) (D ex E.s p),
    add_im, add_im, conj_im, area, E.phase_area hf]
  field_simp
  ring

end Frame
end Hopf

end MicromagneticDynamicsLaw.Degree
