-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FilmSharpWeak

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

open SchwartzMap

/-! One periodic cell, with the seam imposed on the potential tests.
The resulting closed gradient space includes all y frequencies. -/

abbrev cell (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)
abbrev exterior (L : ℝ) : Measure (ℝ × ℂ) := (cell L).prod volume
abbrev Cylinder (L : ℝ) := Lp Vec 2 (exterior L)

theorem cell_length {L : ℝ} (hL : 0 < L) : (cell L).real univ = L := by
  simp [cell, Measure.real, Real.volume_Icc, hL.le]

def constantY (L : ℝ) (u : Fields) : Cylinder L :=
  ((Lp.memLp u).comp_snd (cell L)).toLp _

theorem constantY_ae (L : ℝ) (u : Fields) :
    ⇑(constantY L u) =ᵐ[exterior L] fun p => u p.2 :=
  ((Lp.memLp u).comp_snd (cell L)).coeFn_toLp

theorem constantY_inner {L : ℝ} (hL : 0 < L) (u v : Fields) :
    inner ℝ (constantY L u) (constantY L v) = L * inner ℝ u v := by
  rw [L2.inner_def, L2.inner_def]
  conv_rhs => rw [← cell_length hL, ← smul_eq_mul, ← integral_fun_snd]
  apply integral_congr_ae
  filter_upwards [constantY_ae L u, constantY_ae L v] with p hu hv
  rw [hu, hv]

def liftLinear (L : ℝ) : Fields →ₗ[ℂ] Cylinder L where
  toFun := constantY L
  map_add' u v := by
    apply Lp.ext
    filter_upwards [constantY_ae L (u+v), constantY_ae L u, constantY_ae L v,
      Lp.coeFn_add (constantY L u) (constantY L v),
      (Measure.quasiMeasurePreserving_snd (μ := cell L) (ν := volume)).ae (Lp.coeFn_add u v)]
      with p he hu hv hs hp
    rw [he, hs, Pi.add_apply, hu, hv, hp]
    rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [constantY_ae L (c • u), constantY_ae L u, Lp.coeFn_smul c (constantY L u),
      (Measure.quasiMeasurePreserving_snd (μ := cell L) (ν := volume)).ae (Lp.coeFn_smul c u)]
      with p he hu hs hp
    rw [he, RingHom.id_apply, hs, Pi.smul_apply, hu, hp]
    rfl

def liftField {L : ℝ} (hL : 0 < L) : Fields →L[ℂ] Cylinder L :=
  (liftLinear L).mkContinuous (Real.sqrt L) (by
    intro u
    change ‖constantY L u‖ ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hL.le,
      ← real_inner_self_eq_norm_sq, constantY_inner hL, real_inner_self_eq_norm_sq])

theorem tensor_mem {L : ℝ} {b : ℝ → ℂ} (hb : Continuous b) (v : Fields) :
    MemLp (fun p : ℝ × ℂ => b p.1 • v p.2) 2 (exterior L) := by
  have hm : MemLp b 2 (cell L) := by
    rw [memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable]
    exact (hb.norm.pow 2).integrableOn_Icc
  rw [memLp_two_iff_integrable_sq_norm (f := fun p : ℝ × ℂ => b p.1 • v p.2)
    (hm.aestronglyMeasurable.comp_fst.smul (Lp.aestronglyMeasurable v).comp_snd)]
  simp only [norm_smul, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))

def tensor (L : ℝ) {b : ℝ → ℂ} (hb : Continuous b) (v : Fields) : Cylinder L :=
  (tensor_mem hb v).toLp _

theorem lift_tensor {L : ℝ} (hL : 0 < L) (u : Fields) {b : ℝ → ℂ} (hb : Continuous b)
    (v : Fields) :
    inner ℂ (liftField hL u) (tensor L hb v) =
      (∫ y, b y ∂cell L) * inner ℂ u v := by
  rw [L2.inner_def, L2.inner_def, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [constantY_ae L u, (tensor_mem (L := L) hb v).coeFn_toLp] with p hu hv
  change inner ℂ (constantY L u p) _ = _
  rw [hu, tensor, hv, inner_smul_right]


def grad2 (g : Test) : Fields := (dxz ex ez g).toLp 2

/-- The Fourier solution belongs to the closure of genuine gradients. -/
theorem maxwell_mem_span (u : Fields) :
    maxwell u ∈ (Submodule.span ℂ (range grad2)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  have hh : vanishes (dxz ex ez) w := fun g =>
    (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span ⟨g, rfl⟩)
  rw [dxz_iff] at hh
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hh, maxwell_fourier u] with p hp he
  rw [he]
  rw [linearWave_gradient] at hp
  have ho : 𝓕 w p ∈ (longitudinal p)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hp
  exact (Submodule.mem_orthogonal' _ _).mp ho _ ((longitudinal p).starProjection_apply_mem _)

/-- Gradient of a product potential b(y)g(x,z). -/
def grad3 (L : ℝ) (g : Test) {b : ℝ → ℂ} (hb : ContDiff ℝ 1 b) : Cylinder L :=
  tensor L hb.continuous (grad2 g) +
    tensor L (hb.continuous_deriv le_rfl) ((along ey g).toLp 2)

def periodicTests (L : ℝ) : Set (Cylinder L) :=
  {w | ∃ (g : Test) (b : ℝ → ℂ) (hb : ContDiff ℝ 1 b), b L = b 0 ∧ w = grad3 L g hb}

abbrev periodicGradients (L : ℝ) :=
  (Submodule.span ℂ (periodicTests L)).topologicalClosure

theorem grad3_const {L : ℝ} (hL : 0 < L) (g : Test) :
    liftField hL (grad2 g) = grad3 L g (b := fun _ => 1) contDiff_const := by
  let b : ℝ → ℂ := fun _ => 1
  have hb : ContDiff ℝ 1 b := contDiff_const
  change constantY L (grad2 g) = grad3 L g hb
  apply Lp.ext
  unfold grad3
  filter_upwards [constantY_ae L (grad2 g),
    Lp.coeFn_add (tensor L hb.continuous (grad2 g))
      (tensor L (hb.continuous_deriv le_rfl) ((along ey g).toLp 2)),
    (tensor_mem (L := L) hb.continuous (grad2 g)).coeFn_toLp,
    (tensor_mem (L := L) (hb.continuous_deriv le_rfl) ((along ey g).toLp 2)).coeFn_toLp]
    with p hp ha h₁ h₂
  rw [hp, ha, Pi.add_apply, tensor, tensor, h₁, h₂]
  simp [b]

theorem lift_maxwell_mem {L : ℝ} (hL : 0 < L) (u : Fields) :
    liftField hL (maxwell u) ∈ periodicGradients L := by
  let S := (periodicGradients L).comap (liftField hL).toLinearMap
  have hS : IsClosed (S : Set Fields) :=
    (Submodule.isClosed_topologicalClosure _).preimage (liftField hL).continuous
  refine Submodule.topologicalClosure_minimal _ (t := S) ?_ hS (maxwell_mem_span u)
  rw [Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  change liftField hL (grad2 g) ∈ periodicGradients L
  rw [grad3_const]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨g, fun _ => 1, contDiff_const, rfl, rfl⟩)


theorem periodic_orthogonal {L : ℝ} (hL : 0 < L) (u : Fields) :
    liftField hL (u - maxwell u) ∈ (periodicGradients L)ᗮ := by
  have hd := ((weakMaxwell_iff u _).mpr rfl).1
  rw [periodicGradients, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g, b, hb, he, rfl⟩ := hw
    have hzero : (∫ y, deriv b y ∂cell L) = 0 := by
      rw [cell, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (hb.differentiable one_ne_zero y).hasDerivAt)
        ((hb.continuous_deriv le_rfl).intervalIntegrable _ _), he, sub_self]
    rw [grad3, inner_add_right, lift_tensor, lift_tensor, hzero, grad2, hd g]
    ring
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- The periodic gradient projection on y-independent input coincides
with the two-dimensional weak Maxwell solution throughout the exterior. -/
theorem periodic_projection {L : ℝ} (hL : 0 < L) (u : Fields) :
    (periodicGradients L).starProjection (constantY L u) = constantY L (maxwell u) := by
  have ho := periodic_orthogonal hL u
  rw [map_sub] at ho
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (lift_maxwell_mem hL u)
    ((Submodule.mem_orthogonal' _ _).mp ho)

theorem periodic_pair {L : ℝ} (hL : 0 < L) (u v : Fields) :
    inner ℝ (constantY L u) ((periodicGradients L).starProjection (constantY L v)) =
      L * inner ℝ u (maxwell v) := by
  rw [periodic_projection hL, constantY_inner hL]

end MicromagneticDynamicsLaw.FilmSharp
