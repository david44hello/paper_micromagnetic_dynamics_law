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
open scoped ComplexConjugate LineDeriv

/-! Reality of the complexified weak solution. -/

def conjugate (v : Vec) : Vec := !₂[conj (v 0), conj (v 1), conj (v 2)]

theorem conjugate_component (v : Vec) (i : Fin 3) : conjugate v i = conj (v i) := by
  fin_cases i <;> rfl

theorem conjugate_norm (v : Vec) : ‖conjugate v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  simp [conjugate_component]

theorem conjugate_pair (v w : Vec) :
    inner ℂ (conjugate v) w = conj (inner ℂ v (conjugate w)) := by
  simp [PiLp.inner_apply, conjugate_component, RCLike.inner_apply]

theorem conjugate_mem (u : Fields) : MemLp (fun p => conjugate (u p)) 2 := by
  have hc : Continuous conjugate := by unfold conjugate; fun_prop
  exact (Lp.memLp u).of_le (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun p => (conjugate_norm _).le)

def reflect (u : Fields) : Fields := (conjugate_mem u).toLp _

theorem reflect_ae (u : Fields) : ⇑(reflect u) =ᵐ[volume] fun p => conjugate (u p) :=
  (conjugate_mem u).coeFn_toLp

theorem reflect_sub (u v : Fields) : reflect (u - v) = reflect u - reflect v := by
  apply Lp.ext
  filter_upwards [reflect_ae (u-v), reflect_ae u, reflect_ae v, Lp.coeFn_sub u v,
    Lp.coeFn_sub (reflect u) (reflect v)] with p hs hu hv hp hq
  rw [hs, hq, Pi.sub_apply, hp, Pi.sub_apply, hu, hv]
  ext i
  simp [conjugate_component]

def barTest (g : Test) : Test := g.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem barTest_apply (g : Test) (p : ℂ) : barTest g p = conj (g p) := rfl

theorem barTest_deriv (g : Test) (z p : ℂ) :
    ∂_{z} (barTest g) p = conj (∂_{z} g p) := by
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.conjCLE ∘ g) p z = _
  rw [fderiv_comp _ (Complex.conjCLE.differentiable _) (g.differentiable _),
    Complex.conjCLE.fderiv]
  rfl

theorem vanishes_reflect {u : Fields} {op : Test → VectorTest} (hu : vanishes op u)
    (hop : ∀ g p, op (barTest g) p = conjugate (op g p)) : vanishes op (reflect u) := by
  intro g
  have h := hu (barTest g)
  rw [L2.inner_def] at h
  rw [L2.inner_def, ← map_zero (conj : ℂ →+* ℂ), ← h, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [reflect_ae u, (op g).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0),
    (op (barTest g)).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0)] with p hp h₁ h₂
  rw [hp, h₁, h₂, hop, conjugate_pair]

theorem barTest_dxz {v w : Vec} (hv : conjugate v = v) (hw : conjugate w = w)
    (g : Test) (p : ℂ) : dxz v w (barTest g) p = conjugate (dxz v w g p) := by
  have hv' (i : Fin 3) : conj (v i) = v i := by rw [← conjugate_component, hv]
  have hw' (i : Fin 3) : conj (w i) = w i := by rw [← conjugate_component, hw]
  ext i
  simp [dxz, along_apply, barTest_deriv, conjugate_component, hv', hw']

theorem conjugate_direction (a b c : ℝ) :
    conjugate (direction a b c) = direction a b c := by simp [conjugate, direction]

theorem reflect_maxwell (u : Fields) : reflect (maxwell u) = maxwell (reflect u) := by
  obtain ⟨hd, hc, hy⟩ := (weakMaxwell_iff u _).mpr rfl
  apply (weakMaxwell_iff _ _).mp
  refine ⟨?_, vanishes_reflect hc (barTest_dxz (conjugate_direction _ _ _) ?_),
    vanishes_reflect hy ?_⟩
  · rw [← reflect_sub]
    exact vanishes_reflect hd (barTest_dxz (conjugate_direction _ _ _) (conjugate_direction _ _ _))
  · ext i
    fin_cases i <;> simp [ex, direction, conjugate]
  · intro g p
    ext i
    fin_cases i <;> simp [along_apply, barTest_apply, ey, direction, conjugate]

theorem field_real (h : ℝ) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (a b c : ℝ) :
    reflect (field h hi hf (direction a b c)) = field h hi hf (direction a b c) := by
  apply Lp.ext
  filter_upwards [reflect_ae (field h hi hf (direction a b c)),
    (layer_L2 h (direction a b c) hi hf).coeFn_toLp] with p hr hp
  rw [hr]
  unfold field
  rw [hp]
  ext i
  fin_cases i <;> simp [layer, conjugate, direction]

/-- The projected field of a real uniform layer is real almost everywhere. -/
theorem maxwell_real (h : ℝ) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (a b c : ℝ) :
    ∀ᵐ p, ∀ i : Fin 3, (maxwell (field h hi hf (direction a b c)) p i).im = 0 := by
  have he := reflect_ae (maxwell (field h hi hf (direction a b c)))
  rw [reflect_maxwell, field_real] at he
  filter_upwards [he] with p hp
  intro i
  have h' := congrArg (fun v : Vec => (v i).im) hp
  simp only [conjugate_component, Complex.conj_im] at h'
  linarith

end MicromagneticDynamicsLaw.FilmSharp
