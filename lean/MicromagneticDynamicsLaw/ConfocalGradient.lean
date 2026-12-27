-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ConfocalRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

theorem swap {u : Fields} (hu : u ∈ gradients) (i j : Fin 3)
    {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, D i g x * axis j u x) = ∫ x, D j g x * axis i u x := by
  have hm (l : Fin 3) : MemLp (D l g) 2 :=
    (reg l hg).continuous.memLp_of_hasCompactSupport (supp l hc)
  let B (l k : Fin 3) : Fields →L[ℝ] ℝ := (innerSL ℝ ((hm l).toLp _)).comp (axis k)
  have he (l k : Fin 3) (v : Fields) : B l k v = ∫ x, D l g x * axis k v x := by
    change ⟪(hm l).toLp _, axis k v⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hm l).coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  have hle : gradients ≤ (B i j - B j i).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (B i j - B j i).isClosed_ker
    apply Submodule.span_le.mpr
    rintro v ⟨f,hf,_,h⟩
    have hval (l k : Fin 3) : B l k v = -(∫ x, D k (D l g) x * f x) := by
      rw [he, ← by_parts (reg l hg) hf (supp l hc) k]
      apply integral_congr_ae
      filter_upwards [axis_ae k v,h k] with x ha hb
      rw [ha,hb]
    change B i j v - B j i v = (0:ℝ)
    rw [hval,hval,commute i j hg,sub_self]
  rw [← he, ← he]
  exact sub_eq_zero.mp (show B i j u - B j i u = (0:ℝ) from hle hu)

def grad (g : Vec → ℝ) (x : Vec) : Vec := WithLp.toLp 2 (fun i => D i g x)

theorem grad_coords (g : Vec → ℝ) (x : Vec) (i : Fin 3) : grad g x i = D i g x := rfl

theorem grad_mem {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    MemLp (grad g) 2 := by
  have h : Continuous (grad g) := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => (reg i hg).continuous)
  apply h.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hn
  exact hx (by ext i; simp [grad,D,fderiv_of_notMem_tsupport ℝ hn])

theorem value (u : Fields) {g : Vec → ℝ} (h : MemLp (grad g) 2)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ⟪h.toLp _, u⟫ = ∑ i, ∫ x, D i g x * axis i u x := by
  have hi (i : Fin 3) : Integrable (fun x => D i g x * axis i u x) :=
    ((reg i hg).continuous.memLp_of_hasCompactSupport (p := 2) (supp i hc)).integrable_mul
      (Lp.memLp _)
  rw [L2.inner_def, ← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,ae_all_iff.mpr (fun i => axis_ae i u)] with x hx ha
  rw [hx,dot_eq]
  simp only [ha,grad,D,dotProduct,WithLp.ofLp_toLp]

theorem sum_project (u : Fields) {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    (∑ i, ∫ x, D i g x * axis i (gradients.starProjection u) x) =
      ∑ i, ∫ x, D i g x * axis i u x := by
  have h := grad_mem hg hc
  have hm : h.toLp _ ∈ gradients :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨g,hg,hc,fun i => h.coeFn_toLp.mono fun x hx => by rw [hx,grad_coords]⟩)
  rw [← value _ h hg hc, ← value _ h hg hc, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hm]

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
