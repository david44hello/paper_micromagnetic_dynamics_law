-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierPeriodic

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

abbrev Probe := AxisTest

def Probe.axis (φ : Probe) : AxisTest :=
  φ

def Probe.first (φ : Probe) : AxisTest :=
  ⟨deriv φ.val, (contDiff_infty_iff_deriv.mp φ.reg).2, φ.supp.deriv⟩

theorem AxisTest.mem (φ : AxisTest) : MemLp φ.val 2 :=
  φ.reg.continuous.memLp_of_hasCompactSupport φ.supp

theorem AxisTest.dmem (φ : AxisTest) : MemLp (deriv φ.val) 2 :=
  (φ.reg.continuous_deriv (by simp)).memLp_of_hasCompactSupport φ.supp.deriv

theorem AxisTest.ibp (φ ψ : AxisTest) :
    (∫ x, φ.val x * deriv ψ.val x) = -∫ x, deriv φ.val x * ψ.val x :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (φ.reg.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (ψ.reg.differentiable (by simp) x).hasDerivAt)
    (φ.mem.integrable_mul ψ.dmem) (φ.dmem.integrable_mul ψ.mem) (φ.mem.integrable_mul ψ.mem)

def tensor (f g : ℝ → ℝ) (p : Point L) := f p.1 * g p.2.2

theorem tensor_mem (L : ℝ) [Fact (0 < L)] {f g : ℝ → ℝ}
    (hf : MemLp f 2) (hg : MemLp g 2) : MemLp (tensor f g) 2 (μ L) := by
  have hs : AEStronglyMeasurable (tensor f g) (μ L) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd.comp_snd
  apply (memLp_two_iff_integrable_sq hs).mpr
  simp only [tensor, mul_pow]
  exact hf.integrable_sq.mul_prod (hg.integrable_sq.comp_snd _)

theorem cut_pair {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2)
    (w : Ext L) (i : Fin 3) :
    Integrable (fun p => tensor f g p * w p i) (μ L) :=
  (tensor_mem L hf hg).integrable_mul ((Lp.memLp w).eval_piLp i)

theorem tensor_pair {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2)
    (w : Ext L) (i : Fin 3) :
    ⟪(tensor_mem L hf hg).toLp _, component i w⟫ =
      ∫ p, tensor f g p * w p i ∂μ L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(tensor_mem L hf hg).coeFn_toLp, component_ae i w] with p hp hq
  rw [hp, hq, Real.inner_apply, mul_comm]

theorem factor_pair (f g : ℝ → ℝ) (b : AddCircle L → ℝ) :
    (∫ p, f p.1 * (b p.2.1 * g p.2.2) ∂μ L) =
      (∫ x, f x) * ((∫ y, b y) * ∫ z, g z) := by
  rw [← integral_prod_mul, ← integral_prod_mul]

open TestFamily (axis cover)

theorem right_mp (p : Point L) : MeasurePreserving (fun q => q+p) (μ L) (μ L) :=
  (measurePreserving_add_right volume p.1).prod
    ((measurePreserving_add_right volume p.2.1).prod (measurePreserving_add_right volume p.2.2))

def slide (i : Fin 3) (a : ℝ) (u : Scalar (transverse L)) :=
  Lp.compMeasurePreserving (fun p => p + cover L ((-a) • axis i))
    (right_mp _) u

theorem slide_ae (i : Fin 3) (a : ℝ) (g : Test L) :
    ⇑(slide i a (g.elem (transverse L))) =ᵐ[μ L] g.path i a := by
  have mp := right_mp (cover L ((-a) • axis i))
  exact (Lp.coeFn_compMeasurePreserving _ mp).trans
    (mp.quasiMeasurePreserving.ae (g.elem_ae _))

theorem slide_deriv (i : Fin 3) (g : Test L) (u : Scalar (transverse L)) :
    HasDerivAt (fun t => ⟪u, slide i t (g.elem (transverse L))⟫)
      (-⟪u, (g.diff i).elem (transverse L)⟫) 0 := by
  have h := g.paired (ν := transverse L) i (fun t => slide i t (g.elem _))
    (fun t => -slide i t ((g.diff i).elem _)) (fun t => slide_ae i t g) (by
      intro t
      filter_upwards [Lp.coeFn_neg (slide i t ((g.diff i).elem (transverse L))),
        slide_ae i t (g.diff i)] with p hp hq
      rw [hp, Pi.neg_apply, hq]) u 0
  have he : slide i 0 ((g.diff i).elem (transverse L)) = (g.diff i).elem _ := by
    apply Lp.ext
    exact (slide_ae _ _ _).trans (by
      unfold TestFamily.Test.path
      simp only [neg_zero, zero_smul, TestFamily.cover_zero, add_zero]
      exact ((g.diff i).elem_ae _).symm)
  rwa [he, inner_neg_right] at h

theorem test_ibp (i : Fin 3) (f g : Test L) :
    ⟪(f.diff i).elem (transverse L), g.elem (transverse L)⟫ =
      -⟪f.elem (transverse L), (g.diff i).elem (transverse L)⟫ := by
  have hx := slide_deriv i g (f.elem (transverse L))
  have hy := slide_deriv i f (g.elem (transverse L))
  rw [show (0 : ℝ) = 0 - 0 by simp] at hy
  have hy' := hy.comp_const_sub (0 : ℝ) 0
  rw [real_inner_comm]
  have hz : HasDerivAt (fun t => ⟪g.elem (transverse L), slide i (-t) (f.elem _)⟫)
      ⟪g.elem (transverse L), (f.diff i).elem (transverse L)⟫ 0 := by
    simpa using hy'
  refine (hz.congr_of_eventuallyEq ?_).unique hx
  filter_upwards with t
  rw [L2.inner_def, L2.inner_def]
  have mp := right_mp (cover L ((-t) • axis i))
  rw [← mp.integral_comp (MeasurableEquiv.addRight _).measurableEmbedding
    (fun p => ⟪g.elem (transverse L) p, slide i (-t) (f.elem _) p⟫)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (g.elem _) mp,
    mp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving (f.elem _)
      (right_mp (cover L ((- -t) • axis i))))] with p hp hq
  unfold slide
  rw [hp, hq, real_inner_comm]
  simp [add_assoc, ← TestFamily.cover_add]

def productTest (L : ℝ) [Fact (0 < L)] (u v : AxisTest) : Test L where
  val := tensor u.val v.val
  smooth := by
    have hu := u.reg
    have hv := v.reg
    unfold TestFamily.Smooth tensor TestFamily.cover
    simp only [Function.comp_def]
    fun_prop
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (u.supp.isCompact.prod ((isCompact_univ (X := AddCircle L)).prod v.supp.isCompact))
    intro p hp
    have h := mul_ne_zero_iff.mp (Function.mem_support.mp hp)
    exact ⟨subset_tsupport _ h.1,trivial,subset_tsupport _ h.2⟩
  inside _ _ := trivial

theorem product_x (u v : AxisTest) (p : Point L) :
    ((productTest L u v).diff 0).val p = deriv u.val p.1 * v.val p.2.2 := by
  change TestFamily.partialD _ _ p = _
  simp only [TestFamily.partialD, TestFamily.chart_x, productTest, tensor, shift_apply]
  have h := (u.reg.differentiable (by simp) (p.1+0)).hasDerivAt
  simpa [Function.comp_def] using
    ((h.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add p.1)).mul_const (v.val p.2.2)).deriv

theorem product_z (u v : AxisTest) (p : Point L) :
    ((productTest L u v).diff 2).val p = u.val p.1 * deriv v.val p.2.2 := by
  have he (t : ℝ) : p + cover L (t • axis 2) = (p.1,p.2.1,p.2.2+t) := by
    ext <;> simp [axis, cover]
  change TestFamily.partialD _ _ p = _
  simp only [TestFamily.partialD, he, productTest, tensor]
  have h := (v.reg.differentiable (by simp) (p.2.2+0)).hasDerivAt
  simpa [Function.comp_def] using
    ((h.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add p.2.2)).const_mul (u.val p.1)).deriv

def grad (u v : AxisTest) (p : Point L) : Spin :=
  !₂[deriv u.val p.1 * v.val p.2.2, 0, u.val p.1 * deriv v.val p.2.2]

theorem product_grad (u v : AxisTest) (p : Point L) :
    (productTest L u v).vector p = grad u v p := by
  ext i
  fin_cases i
  · exact product_x u v p
  · change TestFamily.partialD (axis 1) (productTest L u v).val p = 0
    simp only [TestFamily.partialD, TestFamily.chart_y]
    exact (hasDerivAt_const (0 : ℝ) (u.val p.1 * v.val p.2.2)).deriv
  · exact product_z u v p

private theorem curl_generator (u v : AxisTest) (w : Ext L) (hw : w ∈ generators L) :
    (∫ p, tensor u.val (deriv v.val) p * w p 0 ∂μ L) =
      ∫ p, tensor (deriv u.val) v.val p * w p 2 ∂μ L := by
  obtain ⟨g,rfl⟩ := (gen_iff _).mp hw
  let f := productTest L u v
  have hx : (f.diff 0).elem (transverse L) = (tensor_mem L u.dmem v.mem).toLp _ := by
    apply Lp.ext
    filter_upwards [(f.diff 0).elem_ae (transverse L), (tensor_mem L u.dmem v.mem).coeFn_toLp]
      with p hp hq
    exact hp.trans ((product_x u v p).trans hq.symm)
  have hz : (f.diff 2).elem (transverse L) = (tensor_mem L u.mem v.dmem).toLp _ := by
    apply Lp.ext
    filter_upwards [(f.diff 2).elem_ae (transverse L), (tensor_mem L u.mem v.dmem).coeFn_toLp]
      with p hp hq
    exact hp.trans ((product_z u v p).trans hq.symm)
  have hm : ((g.diff 0).diff 2).elem (transverse L) = ((g.diff 2).diff 0).elem _ := by
    apply Lp.ext
    exact (((g.diff 0).diff 2).elem_ae _).trans
      ((EventuallyEq.of_eq (g.mixed 0 2)).trans (((g.diff 2).diff 0).elem_ae _).symm)
  rw [← tensor_pair u.mem v.dmem, ← tensor_pair u.dmem v.mem,
    TestFamily.Test.gradient_component, TestFamily.Test.gradient_component, ← hx, ← hz,
    test_ibp, test_ibp, hm]

/-- Weak curl identity for the full closed gradient subspace. -/
theorem curl_test (φ ψ : AxisTest) (w : Ext L) (hw : w ∈ gradients L) :
    (∫ p, tensor φ.val (deriv ψ.val) p * w p 0 ∂μ L) =
      ∫ p, tensor (deriv φ.val) ψ.val p * w p 2 ∂μ L := by
  let A := (innerSL ℝ ((tensor_mem L φ.mem ψ.dmem).toLp _)).comp (component 0)
  let B := (innerSL ℝ ((tensor_mem L φ.dmem ψ.mem).toLp _)).comp (component 2)
  have h (u : Ext L) : u ∈ (A - B).ker ↔
      (∫ p, tensor φ.val (deriv ψ.val) p * u p 0 ∂μ L) =
        ∫ p, tensor (deriv φ.val) ψ.val p * u p 2 ∂μ L := by
    change A u - B u = 0 ↔ _
    simp only [A, B,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, sub_eq_zero]
    rw [tensor_pair φ.mem ψ.dmem, tensor_pair φ.dmem ψ.mem]
  exact (h w).mp (generated (A - B).isClosed_ker
    (fun u hu => (h u).mpr (curl_generator φ ψ u hu)) hw)

theorem grad_uniform_mem (L : ℝ) [Fact (0 < L)] (u v : AxisTest) :
    MemLp (grad u v) 2 (μ L) := by
  apply memLp_piLp_iff.mpr
  intro i
  fin_cases i
  · simpa [grad, show tensor (L := L) (deriv u.val) v.val =
      (fun p => deriv u.val p.1 * v.val p.2.2) from rfl] using tensor_mem L u.dmem v.mem
  · simp [grad]
  · simpa [grad, show tensor (L := L) u.val (deriv v.val) =
      (fun p => u.val p.1 * deriv v.val p.2.2) from rfl] using tensor_mem L u.mem v.dmem

theorem product_mem (L : ℝ) [Fact (0 < L)] (u v : AxisTest) :
    (grad_uniform_mem L u v).toLp _ ∈ generators L := by
  refine (gen_iff _).mpr ⟨productTest L u v, ?_⟩
  apply Lp.ext
  filter_upwards [(productTest L u v).gradient_ae (ν := transverse L),
    (grad_uniform_mem L u v).coeFn_toLp] with p hp hq
  rw [hp,hq,product_grad]

theorem gradient_test (u v : AxisTest) (w : Ext L) :
    (∫ p, tensor (deriv u.val) v.val p * w p 0 ∂μ L) +
      (∫ p, tensor u.val (deriv v.val) p * w p 2 ∂μ L) =
      ⟪w, (grad_uniform_mem L u v).toLp _⟫ := by
  rw [← integral_add (cut_pair u.dmem v.mem w 0) (cut_pair u.mem v.dmem w 2), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(grad_uniform_mem L u v).coeFn_toLp] with p hp
  rw [hp]
  simp [grad, tensor, PiLp.inner_apply, Fin.sum_univ_succ]

/-- Pair the x component of the projected field with the Laplacian
of a product test, using the projection equation and weak curl. -/
theorem projected_test (φ ψ : Probe) (u : Ext L) :
    let w := (gradients L).starProjection u
    (∫ p, tensor (deriv (deriv φ.val)) ψ.val p * w p 0 ∂μ L) +
    (∫ p, tensor φ.val (deriv (deriv ψ.val)) p * w p 0 ∂μ L) =
    (∫ p, tensor (deriv (deriv φ.val)) ψ.val p * u p 0 ∂μ L) +
    (∫ p, tensor (deriv φ.val) (deriv ψ.val) p * u p 2 ∂μ L) := by
  intro w
  have hcurl := curl_test φ.axis ψ.first w ((gradients L).orthogonalProjectionOnto u).property
  simp only [Probe.axis, Probe.first] at hcurl
  rw [hcurl]
  let g := (grad_uniform_mem L φ.first ψ.axis).toLp _
  have hg : g ∈ gradients L := generated_mem
    (product_mem L φ.first ψ.axis)
  have hh := Submodule.starProjection_inner_eq_zero u g hg
  rw [inner_sub_left] at hh
  exact (gradient_test φ.first ψ.axis w).trans
    ((sub_eq_zero.mp hh).symm.trans (gradient_test φ.first ψ.axis u).symm)

/-- The y-only easy-axis source may have nonzero limits at both ends.
Only its pairings with tests use the source itself. -/
theorem easy_axis_test (g : ℝ → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ x z, |g x z| ≤ 1) (w : Ext L) (hw : w ∈ generators L) :
    Integrable (fun p => g p.1 p.2.2 * w p 1) (μ L) ∧
    (∫ p, g p.1 p.2.2 * w p 1 ∂μ L) = 0 := by
  obtain ⟨v,rfl⟩ := (gen_iff _).mp hw
  have hi := (v.diff 1).smooth.continuous.integrable_of_hasCompactSupport
    (v.diff 1).compact (μ := μ L)
  have hF : Integrable (fun p => g p.1 p.2.2 * (v.diff 1).val p) (μ L) :=
    hi.bdd_mul (c := 1) ((hg.comp (measurable_fst.prodMk measurable_snd.snd)).aestronglyMeasurable)
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _ _)
  have he : (fun p => g p.1 p.2.2 * v.gradient (transverse L) p 1) =ᵐ[μ L]
      fun p => g p.1 p.2.2 * (v.diff 1).val p := by
    filter_upwards [v.gradient_ae (ν := transverse L)] with p hp
    rw [hp]
    rfl
  exact ⟨hF.congr he.symm, (integral_congr_ae he).trans (y_pair_zero v g hF)⟩

theorem easy_axis_weak_unique (g : ℝ → ℝ → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ x z, |g x z| ≤ 1) {v : Ext L} (hv : v ∈ gradients L)
    (hP : ∀ w ∈ generators L, ⟪v, w⟫ = ∫ p, g p.1 p.2.2 * w p 1 ∂μ L) : v = 0 := by
  have h := generated (V := (innerSL ℝ v).ker) (innerSL ℝ v).isClosed_ker
    (fun w hw => (hP w hw).trans (easy_axis_test g hg hb w hw).2)
  exact inner_self_eq_zero.mp (show ⟪v,v⟫ = 0 from h hv)

end Periodic

end MicromagneticDynamicsLaw.Fourier
