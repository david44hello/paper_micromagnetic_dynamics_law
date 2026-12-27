-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ConfocalGradient

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

theorem variation (u : Fields) (j : Fin 3)
    (hc : ∀ i, HasCompactSupport (A.V C s i)) :
    (∫ x, A.rate C s x * axis j (gradients.starProjection u) x) =
      -(∑ i, ∫ x, D i (A.V C s j) x * axis i u x) := by
  have hv := A.V_smooth C s
  have hi (i : Fin 3) :
      Integrable (fun x => D i (A.V C s i) x * axis j (gradients.starProjection u) x) :=
    ((reg i (hv i)).continuous.memLp_of_hasCompactSupport (p := 2) (supp i (hc i))).integrable_mul
      (Lp.memLp _)
  simp only [rate, neg_mul, Finset.sum_mul, integral_neg]
  rw [integral_finsetSum _ (fun i _ => hi i), ← sum_project u (hv j) (hc j)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [swap (gradients.starProjection_apply_mem u) i j (hv i) (hc i)]
  simp_rw [symmetry A C s _ i j]

theorem V_local (x : Vec) (h : A.q s x < C.r) (i j : Fin 3) :
    D i (A.V C s j) x = (if i = j then A.K j s else 0) := by
  have he : A.V C s j =ᶠ[𝓝 x] fun y => A.K j s * y j := by
    filter_upwards [(A.q_smooth s).continuous.continuousAt.eventually (gt_mem_nhds h)]
      with y hy
    simp [V, C.inside (show A.q s y < C.r from hy)]
  have hz := ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (A.K j s)
  unfold D
  rw [he.fderiv_eq]
  change fderiv ℝ (fun y => A.K j s * (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) y) x (e i) = _
  rw [hz.fderiv]
  simp [e, eq_comm]

/-- A test in the constant core sees precisely one of the three factor kernels. -/
theorem test_rate (hs : 0 ≤ s) (u : Fields) (j : Fin 3)
    (hc : ∀ i, HasCompactSupport (A.V C s i))
    (hu : ∀ᵐ x, u x ≠ 0 → A.q 0 x < C.r) :
    (∫ x, A.rate C s x * axis j (gradients.starProjection u) x) =
      -A.K j s * ∫ x, u x j := by
  rw [variation A C u j hc, neg_mul, ← integral_const_mul]
  have he (i : Fin 3) : (∫ x, D i (A.V C s j) x * axis i u x) =
      (if i = j then ∫ x, A.K j s * u x j else 0) := by
    rw [← integral_zero (α := Vec) (G := ℝ) (μ := volume)]
    split <;> apply integral_congr_ae <;>
      filter_upwards [hu,axis_ae i u] with x hx hi
    · subst i
      by_cases hw : u x = 0
      · simp [hi,hw]
      rw [V_local A C x ((A.q_anti x le_rfl hs).trans_lt (hx hw)),hi,ite_eq_left rfl]
    · next h =>
      by_cases hw : u x = 0
      · simp [hi,hw]
      rw [V_local A C x ((A.q_anti x le_rfl hs).trans_lt (hx hw)),ite_eq_right h,zero_mul]
  simp [he]

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
