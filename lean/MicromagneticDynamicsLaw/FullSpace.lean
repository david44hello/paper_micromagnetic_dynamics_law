-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FullWeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.FullSpace

open Set
open scoped ContDiff

/-- Helmholtz gradient space in R³, defined using compactly supported smooth potentials. -/
def gradients : Submodule ℝ Fields :=
  (Submodule.span ℝ {u : Fields | ∃ g : Vec → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ i, ∀ᵐ x, u x i = D i g x}).topologicalClosure

instance : gradients.HasOrthogonalProjection := by unfold gradients; infer_instance

def axis (i : Fin 3) : Fields →L[ℝ] Scalar :=
  (EuclideanSpace.proj i).compLpL 2 volume

theorem lift_ae (A : Vec →L[ℝ] ℝ) (u : Fields) :
    ∀ᵐ x ∂(volume : Measure Vec), A.compLpL 2 volume u x = A (u x) :=
  A.coeFn_compLp u

theorem axis_ae (i : Fin 3) (u : Fields) : ∀ᵐ x, axis i u x = u x i :=
  lift_ae (EuclideanSpace.proj i) u

theorem commute (i j : Fin 3) {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) :
    D i (D j g) = D j (D i g) := by
  funext x
  have hd := (contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) x
  unfold D
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) x)).fderiv,
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x)).fderiv]
  simpa using (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq (e i) (e j)

theorem by_parts {f g : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (i : Fin 3) :
    (∫ x, f x * D i g x) = -(∫ x, D i f x * g x) := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  · exact ((reg i hf).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      ((supp i hc).mul_right)
  · exact (hf.continuous.mul (reg i hg).continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right

theorem normal_test {u : Fields} (hu : u ∈ gradients) (hz : axis 2 u = 0)
    (i : Fin 3) (g : Vec → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, D 2 g x * axis i u x) = 0 := by
  have hm (j : Fin 3) : MemLp (D j g) 2 :=
    (reg j hg).continuous.memLp_of_hasCompactSupport (supp j hc)
  let A (j k : Fin 3) : Fields →L[ℝ] ℝ := (innerSL ℝ ((hm k).toLp _)).comp (axis j)
  have he (j k : Fin 3) (v : Fields) : A j k v = ∫ x, D k g x * axis j v x := by
    change ⟪(hm k).toLp _, axis j v⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hm k).coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  let B := A i 2 - A 2 i
  have hle : gradients ≤ B.ker := by
    apply Submodule.topologicalClosure_minimal _ _ B.isClosed_ker
    apply Submodule.span_le.mpr
    rintro v ⟨f,hf,_,h⟩
    have hval (j k : Fin 3) : A j k v = -(∫ x, D j (D k g) x * f x) := by
      rw [he, ← by_parts (reg k hg) hf (supp k hc) j]
      apply integral_congr_ae
      filter_upwards [axis_ae j v,h j] with x ha hb
      rw [ha,hb]
    change A i 2 v - A 2 i v = (0:ℝ)
    rw [hval,hval,commute i 2 hg,sub_self]
  have hzero : A i 2 u - A 2 i u = 0 := hle hu
  have hx : A 2 i u = 0 := by
    change ⟪_, axis 2 u⟫ = (0:ℝ)
    rw [hz,inner_zero_right]
  rwa [hx,sub_zero,he] at hzero

theorem no_horizontal : Disjoint gradients (axis 2).ker := by
  rw [Submodule.disjoint_def]
  intro u hu hz
  have h (i : Fin 3) : axis i u = 0 := test_zero _ (normal_test hu hz i)
  have he (i : Fin 3) : ∀ᵐ x, u x i = 0 := by
    have ha := axis_ae i u
    rw [h] at ha
    filter_upwards [ha,Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure Vec))] with x hx hy
    exact hx.symm.trans hy
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr he,Lp.coeFn_zero (E := Vec) (p := 2) (μ := (volume : Measure Vec))]
    with x hx hy
  rw [hy]
  ext i
  exact hx i

def normal : Spin (volume : Measure Vec) :=
  ⟨fun _ => e 2,aestronglyMeasurable_const,.of_forall fun _ => by simp [e,EuclideanSpace.single]⟩

theorem horizontal_iff (u : Fields) : u ∈ (axis 2).ker ↔ normal.Tangent u := by
  change axis 2 u = 0 ↔ ∀ᵐ x, ⟪e 2, u x⟫ = 0
  constructor
  · intro h
    have h0 := axis_ae 2 u
    rw [h] at h0
    filter_upwards [h0,Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure Vec))] with x hx hy
    simpa [e,EuclideanSpace.inner_single_left] using hx.symm.trans hy
  · intro h
    apply Lp.ext
    filter_upwards [h,axis_ae 2 u,Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure Vec))]
      with x hx hy hz
    rw [hy,hz]
    simpa [e,EuclideanSpace.inner_single_left] using hx

/-- The strict full-space part of Theorem 1.2(b). The field f may be the
zero extension of any square-integrable transverse magnetization. -/
theorem strict_torque (f : Fields) (hf : normal.Tangent f) (hn : f ≠ 0) :
    |⟪normal.turn f, gradients.starProjection f⟫| < ‖f‖ ^ 2 / 2 := by
  have hrot : normal.turn f ∈ (axis 2).ker := by
    apply (horizontal_iff _).mpr
    filter_upwards [normal.turn_ae f] with x hx
    rw [hx,real_inner_comm,J_orth_left]
  have hor := (horizontal_iff f).mpr hf
  have hi := normal.isometry f hf
  obtain ⟨hle,heq⟩ := Projection.projection_torque gradients f (normal.turn f)
    (by rw [real_inner_comm, normal.orth]) (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hi)
  refine lt_of_le_of_ne hle fun h => ?_
  have hz := Submodule.disjoint_def.mp no_horizontal _
    (gradients.starProjection_apply_mem f) (by
      rcases heq.mp h with he | he
      · rw [he]; exact (axis 2).ker.smul_mem _ ((axis 2).ker.add_mem hor hrot)
      · rw [he]; exact (axis 2).ker.smul_mem _ ((axis 2).ker.sub_mem hor hrot))
  rw [hz, inner_zero_right, abs_zero] at h
  exact (ne_of_lt (by positivity : (0 : ℝ) < ‖f‖ ^ 2 / 2)) h

end MicromagneticDynamicsLaw.FullSpace
