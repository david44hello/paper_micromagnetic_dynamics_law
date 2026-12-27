-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.TestFamily

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

abbrev Point (L : ℝ) := ℝ × AddCircle L × ℝ
abbrev Ext (L : ℝ) [Fact (0 < L)] := Field (transverse L)
abbrev μ (L : ℝ) [Fact (0 < L)] := cyl (transverse L)

open scoped ContDiff

/-- Smooth compact tests in x or z. -/
structure AxisTest where
  val : ℝ → ℝ
  reg : ContDiff ℝ ∞ val
  supp : HasCompactSupport val

def AxisTest.mirror (ψ : AxisTest) : AxisTest where
  val z := ψ.val (-z)
  reg := ψ.reg.comp contDiff_id.neg
  supp := ψ.supp.comp_homeomorph (Homeomorph.neg ℝ)

theorem AxisTest.deriv_mirror (ψ : AxisTest) (z : ℝ) :
    deriv ψ.mirror.val z = -deriv ψ.val (-z) := by
  simpa [mirror, Function.comp_def] using
    (((ψ.reg.differentiable (by simp) (-z)).hasDerivAt.comp z
      (hasDerivAt_id' z).neg).deriv)

def AxisTest.move (φ : AxisTest) (a : ℝ) : AxisTest where
  val x := φ.val (x+a)
  reg := φ.reg.comp (contDiff_id.add contDiff_const)
  supp := φ.supp.comp_homeomorph (Homeomorph.addRight a)

theorem AxisTest.deriv_move (φ : AxisTest) (x a : ℝ) :
    deriv (φ.move a).val x = deriv φ.val (x+a) := by
  simpa [move, Function.comp_def] using
    (((φ.reg.differentiable (by simp) (x+a)).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const a)).deriv)

abbrev Test (L : ℝ) := TestFamily.Test L univ

/-- All smooth compactly supported periodic test gradients. -/
def generators (L : ℝ) [Fact (0 < L)] : Set (Ext L) :=
  (TestFamily.exterior L).gradients

def gradients (L : ℝ) [Fact (0 < L)] : Submodule ℝ (Ext L) :=
  (Submodule.span ℝ (generators L)).topologicalClosure

theorem gen_iff (w : Ext L) :
    w ∈ generators L ↔ ∃ g : Test L, g.gradient (transverse L) = w := by
  rw [generators, TestFamily.exterior_gradients]
  rfl

instance : (gradients L).HasOrthogonalProjection := by unfold gradients; infer_instance

theorem generated {V : Submodule ℝ (Ext L)} (hV : IsClosed (V : Set (Ext L)))
    (hg : ∀ w ∈ generators L, w ∈ V) : gradients L ≤ V :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (fun _ h => hg _ h)) hV

theorem generated_mem {w : Ext L} (hw : w ∈ generators L) : w ∈ gradients L :=
  (Submodule.span ℝ (generators L)).le_topologicalClosure (Submodule.subset_span hw)

theorem stable (U : Ext L →ₗᵢ[ℝ] Ext L) (hg : ∀ w ∈ generators L, U w ∈ generators L)
    (w : Ext L) (hw : w ∈ gradients L) : U w ∈ gradients L :=
  generated (V := (gradients L).comap U.toLinearMap)
    ((Submodule.isClosed_topologicalClosure _).preimage U.continuous)
    (fun _ h => generated_mem (hg _ h)) hw

def flipZ (L : ℝ) : Point L ≃ᵐ Point L :=
  (MeasurableEquiv.refl _).prodCongr
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg ℝ))

omit [Fact (0 < L)] in
@[simp] theorem flipZ_apply (p : Point L) : flipZ L p = (p.1, p.2.1, -p.2.2) := rfl

theorem flipZ_mp (L : ℝ) [Fact (0 < L)] : MeasurePreserving (flipZ L) (μ L) (μ L) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ)))

def spinFlip : Spin →ₗᵢ[ℝ] Spin where
  toFun v := !₂[v 0, v 1, -v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]

def flipValue (L : ℝ) [Fact (0 < L)] : Ext L →ₗᵢ[ℝ] Ext L where
  toLinearMap := (spinFlip.toContinuousLinearMap.compLpL 2 (μ L)).toLinearMap
  norm_map' w := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [spinFlip.toContinuousLinearMap.coeFn_compLp w] with p hp
    change ‖spinFlip.toContinuousLinearMap.compLp w p‖ = _
    rw [hp]
    exact spinFlip.norm_map _

def reflect (L : ℝ) [Fact (0 < L)] : Ext L →ₗᵢ[ℝ] Ext L :=
  (flipValue L).comp (Lp.compMeasurePreservingₗᵢ ℝ _ (flipZ_mp L))

theorem reflect_ae (w : Ext L) : ∀ᵐ p ∂μ L, reflect L w p = spinFlip (w (flipZ L p)) := by
  let v := Lp.compMeasurePreservingₗᵢ ℝ _ (flipZ_mp L) w
  have hv : ∀ᵐ p ∂μ L, v p = w (flipZ L p) := Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [spinFlip.toContinuousLinearMap.coeFn_compLp v, hv] with p hp hq
  exact hp.trans (congrArg spinFlip hq)

@[simp] theorem spinFlip_invol (v : Spin) : spinFlip (spinFlip v) = v := by
  ext i; fin_cases i <;> simp [spinFlip]

theorem reflect_invol (w : Ext L) : reflect L (reflect L w) = w := by
  apply Lp.ext
  filter_upwards [reflect_ae (reflect L w),
    (flipZ_mp L).quasiMeasurePreserving.ae (reflect_ae w)] with p hp hq
  rw [hp, hq, spinFlip_invol]
  simp

def reflectTest (g : Test L) : Test L where
  val := g.val ∘ flipZ L
  smooth := by
    let R := fun p : TestFamily.Chart => (p.1,p.2.1,-p.2.2)
    have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
    change ContDiff ℝ ∞ ((g.val ∘ TestFamily.cover L) ∘ R)
    exact ContDiff.comp g.smooth hr
  compact := g.compact.comp_homeomorph
    ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)))
  inside _ _ := trivial

omit [Fact (0 < L)] in
theorem reflectTest_eq (g : Test L) (p : Point L) :
    (reflectTest g).vector p = spinFlip (g.vector (flipZ L p)) := by
  have ht (i : Fin 3) (t : ℝ) : flipZ L (p + TestFamily.cover L (t • TestFamily.axis i)) =
      flipZ L p + TestFamily.cover L ((if i = 2 then -t else t) • TestFamily.axis i) := by
    fin_cases i <;> ext <;> simp [TestFamily.axis, TestFamily.cover, add_comm]
  have h (i : Fin 3) : (reflectTest g).vector p i =
      if i = 2 then -g.vector (flipZ L p) i else g.vector (flipZ L p) i := by
    change TestFamily.partialD _ (g.val ∘ flipZ L) p = _
    simp only [TestFamily.partialD, Function.comp_apply, ht]
    by_cases hi : i = 2
    · simp only [hi, ↓reduceIte]
      simpa [TestFamily.Test.vector, TestFamily.Test.diff] using
        (g.smooth.negative (TestFamily.axis 2) (flipZ L p) 0).deriv
    · simp only [hi, ↓reduceIte]; rfl
  ext i
  rw [h]
  fin_cases i <;> simp [spinFlip]

theorem reflect_stable (w : Ext L) (hw : w ∈ gradients L) :
    reflect L w ∈ gradients L := by
  refine stable _ ?_ w hw
  intro u hu
  obtain ⟨g,rfl⟩ := (gen_iff u).mp hu
  refine (gen_iff _).mpr ⟨reflectTest g, ?_⟩
  apply Lp.ext
  filter_upwards [(reflectTest g).gradient_ae (ν := transverse L), reflect_ae (g.gradient _),
    (flipZ_mp L).quasiMeasurePreserving.ae (g.gradient_ae (ν := transverse L))] with p h k l
  rw [h,k,l,reflectTest_eq]

theorem reflection_equivariance (w : Ext L) :
    (gradients L).starProjection (reflect L w) = reflect L ((gradients L).starProjection w) :=
  project_commute _ _ _ reflect_invol reflect_stable reflect_stable w

theorem shift_stable (a : ℝ) (w : Ext L) (hw : w ∈ gradients L) :
    translate (transverse L) a w ∈ gradients L := by
  exact (TestFamily.exterior L).stable_gradientSpace a w hw

/-- The Noether exterior construction with the TestFamily gradient space. -/
def cylinder (L : ℝ) [Fact (0 < L)] (h : ℝ) :
    Exterior (sectionMeasure L h) (Ext L) where
  Z := (Cylinder.slab L h).Z.toContinuousLinearMap
  U := translate (transverse L)
  inverse := by intro a w; simp [Noether.translate_add]
  extend_shift := (Cylinder.slab L h).Z_shift
  W := gradients L
  proj := inferInstance
  stable := shift_stable

/-- TestSpace specifies longitudinal derivatives but leaves transverse jets
open. This is the test-space identification required to use that interface. -/
def Realizes (J : TestSpace (transverse L)) : Prop := J.gradientSpace = gradients L

theorem realizes_P {J : TestSpace (transverse L)} (hJ : Realizes J) (h : ℝ)
    (u : Field (sectionMeasure L h)) :
    (J.exterior (Cylinder.slab L h)).P u = (cylinder L h).P u := by
  let B := Cylinder.slab L h
  have : J.gradientSpace.HasOrthogonalProjection := by unfold TestSpace.gradientSpace; infer_instance
  change J.gradientSpace.starProjection (B.Z u) = (gradients L).starProjection (B.Z u)
  unfold Realizes at hJ
  have aux (V W : Submodule ℝ (Ext L)) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
      (e : V = W) : V.starProjection (B.Z u) = W.starProjection (B.Z u) := by subst W; rfl
  exact aux _ _ hJ

theorem y_integral_zero (g : Test L) (x z : ℝ) :
    (∫ y, (g.diff 1).val (x,y,z)) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => g.val (x,s,z))
      ((g.diff 1).val (x,t,z)) t := by
    have hs (a : ℝ) : side L a (x,0,z) = (x,(a : AddCircle L),z) := by
      change (x, (0 : AddCircle L) + a, z) = _
      rw [zero_add]
    simpa only [TestFamily.chart_y, hs, TestFamily.Test.diff] using
      g.smooth.deriv_at (TestFamily.axis 1) (x,0,z) t
  have hc : Continuous (fun t : ℝ => (g.diff 1).val (x,t,z)) :=
    (g.diff 1).smooth.continuous.comp (by fun_prop)
  rw [← AddCircle.intervalIntegral_preimage L 0 (fun y => (g.diff 1).val (x,y,z)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp [show (L : AddCircle L) = 0 from (AddCircle.coe_eq_zero_iff L).mpr ⟨1, one_smul _ _⟩]

theorem y_pair_zero (g : Test L) (q : ℝ → ℝ → ℝ)
    (hi : Integrable (fun p => q p.1 p.2.2 * (g.diff 1).val p) (μ L)) :
    (∫ p, q p.1 p.2.2 * (g.diff 1).val p ∂μ L) = 0 := by
  rw [integral_prod _ hi]
  refine Eq.trans ?_ (show (∫ _ : ℝ, (0 : ℝ)) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_prod_symm _ hx]
  refine Eq.trans ?_ (show (∫ _ : ℝ, (0 : ℝ)) = 0 by simp)
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_const_mul, y_integral_zero, mul_zero]

theorem uniform_y_orthogonal (u : Ext L) (g : ℝ → ℝ → ℝ)
    (hu : ∀ᵐ p ∂μ L, u p = !₂[0, g p.1 p.2.2, 0])
    (w : Ext L) (hw : w ∈ generators L) : ⟪u, w⟫ = 0 := by
  obtain ⟨v,rfl⟩ := (gen_iff w).mp hw
  have he : (fun p => ⟪u p, v.gradient (transverse L) p⟫) =ᵐ[μ L]
      fun p => g p.1 p.2.2 * (v.diff 1).val p := by
    filter_upwards [hu, v.gradient_ae (ν := transverse L)] with p hp hq
    rw [hp,hq]
    simp [TestFamily.Test.vector, PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]
  rw [L2.inner_def, integral_congr_ae he]
  exact y_pair_zero v g ((L2.integrable_inner (𝕜 := ℝ) u _).congr he)

theorem uniform_y_zero (u : Ext L) (g : ℝ → ℝ → ℝ)
    (hu : ∀ᵐ p ∂μ L, u p = !₂[0, g p.1 p.2.2, 0]) :
    (gradients L).starProjection u = 0 := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  have ht := generated (V := (innerSL ℝ u).ker) (innerSL ℝ u).isClosed_ker
    (uniform_y_orthogonal u g hu)
  intro w hw
  rw [sub_zero]
  exact ht hw

/-- In-plane easy axis. A purely y-directed source independent of y
has zero projected field, even after physical slab extension. -/
theorem easy_axis_P {h : ℝ} (u : Field (sectionMeasure L h)) (g : ℝ → ℝ → ℝ)
    (hu : ∀ᵐ p ∂cyl (sectionMeasure L h), u p = !₂[0, g p.1 p.2.2, 0]) :
    (cylinder L h).P u = 0 := by
  let B := Cylinder.slab L h
  apply uniform_y_zero (B.Z u) (fun x z => (Ioo (-h/2) (h/2)).indicator (g x) z)
  filter_upwards [B.extend_ae u, B.on_film hu] with p hp hq
  change B.extend u p = _
  rw [hp]
  by_cases hz : p.2.2 ∈ Ioo (-h/2) (h/2)
  · have ht : p ∈ B.film := ⟨trivial, trivial, hz⟩
    rw [indicator_of_mem ht, hq ht, indicator_of_mem hz]
  · have ht : p ∉ B.film := fun h => hz h.2.2
    rw [indicator_of_notMem ht, indicator_of_notMem hz]
    ext i; fin_cases i <;> simp

theorem easy_axis_torque {h : ℝ} (u : Field (sectionMeasure L h)) (g : ℝ → ℝ → ℝ)
    (hu : ∀ᵐ p ∂cyl (sectionMeasure L h), u p = !₂[0, g p.1 p.2.2, 0])
    (rotation : Field (sectionMeasure L h)) (C : ℝ) :
    C * ⟪rotation, (cylinder L h).interior u⟫ = 0 := by
  change C * ⟪rotation, (cylinder L h).Z.adjoint ((cylinder L h).P u)⟫ = 0
  rw [easy_axis_P u g hu, map_zero, inner_zero_right, mul_zero]

theorem flip_film (h : ℝ) (p : Point L) :
    flipZ L p ∈ (Cylinder.slab L h).film ↔ p ∈ (Cylinder.slab L h).film := by
  simp only [Slab.film, Cylinder.slab, flipZ_apply, Set.mem_prod, Set.mem_univ,
    true_and, Set.mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem flip_extend {h : ℝ} (u v : Field (sectionMeasure L h))
    (hv : ∀ᵐ p ∂cyl (sectionMeasure L h), spinFlip (u (flipZ L p)) = v p) :
    reflect L ((Cylinder.slab L h).Z u) = (Cylinder.slab L h).Z v := by
  let B := Cylinder.slab L h
  apply Lp.ext
  filter_upwards [reflect_ae (B.Z u), (flipZ_mp L).quasiMeasurePreserving.ae
    (B.extend_ae u), B.extend_ae v, B.on_film hv] with p he hu hw hp
  change reflect L (B.Z u) p = B.extend v p
  rw [he, hw]
  change spinFlip (B.extend u (flipZ L p)) = _
  rw [hu]
  by_cases hq : p ∈ B.film
  · rw [indicator_of_mem ((flip_film h p).mpr hq), indicator_of_mem hq, hp hq]
  · rw [indicator_of_notMem (mt (flip_film h p).mp hq), indicator_of_notMem hq, map_zero]

theorem flip_P {h : ℝ} (u v : Field (sectionMeasure L h))
    (hv : ∀ᵐ p ∂cyl (sectionMeasure L h), spinFlip (u (flipZ L p)) = v p) :
    reflect L ((cylinder L h).P u) = (cylinder L h).P v := by
  change reflect L ((gradients L).starProjection ((Cylinder.slab L h).Z u)) = _
  rw [← reflection_equivariance, flip_extend u v hv]
  rfl

/-- The projected response to an even normal source transforms with a
minus sign. Its planar components are odd, while its normal component is even. -/
theorem normal_parity {h : ℝ} (u : Field (sectionMeasure L h))
    (hu : ∀ᵐ p ∂cyl (sectionMeasure L h), u p 0 = 0 ∧ u p 1 = 0 ∧
      u (flipZ L p) = u p) :
    reflect L ((cylinder L h).P u) = -(cylinder L h).P u := by
  rw [← map_neg]
  apply flip_P
  filter_upwards [hu, Lp.coeFn_neg u] with p hp hn
  rw [hp.2.2, hn, Pi.neg_apply]
  ext i
  fin_cases i <;> simp [spinFlip, hp.1, hp.2.1]

theorem even_odd_torque {h : ℝ} (u rot : Field (sectionMeasure L h))
    (hu : ∀ᵐ p ∂cyl (sectionMeasure L h), u p 0 = 0 ∧ u p 1 = 0 ∧
      u (flipZ L p) = u p)
    (hr : ∀ᵐ p ∂cyl (sectionMeasure L h), rot p 2 = 0 ∧ rot (flipZ L p) = rot p) :
    ⟪(cylinder L h).interior u, rot⟫ = 0 := by
  have he : reflect L ((Cylinder.slab L h).Z rot) = (Cylinder.slab L h).Z rot := by
    apply flip_extend
    filter_upwards [hr] with p hp
    rw [hp.2]
    ext i; fin_cases i <;> simp [spinFlip, hp.1]
  have hm := (reflect L).inner_map_map ((cylinder L h).P u) ((Cylinder.slab L h).Z rot)
  rw [normal_parity u hu, he, inner_neg_left] at hm
  change ⟪(cylinder L h).Z.adjoint ((cylinder L h).P u), rot⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (show ⟪(cylinder L h).P u, (Cylinder.slab L h).Z rot⟫ = 0 by linarith)

theorem side_mp (t : ℝ) : MeasurePreserving (side L t) (μ L) (μ L) :=
  (MeasurePreserving.id _).prod
    ((measurePreserving_add_right (volume : Measure (AddCircle L)) (t : AddCircle L)).prod
      (MeasurePreserving.id _))

def moveY (L : ℝ) [Fact (0 < L)] (t : ℝ) : Ext L →ₗᵢ[ℝ] Ext L :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (side_mp t)

theorem moveY_ae (t : ℝ) (u : Ext L) :
    ∀ᵐ p ∂μ L, moveY L t u p = u (side L t p) :=
  Lp.coeFn_compMeasurePreserving u (side_mp t)

theorem moveY_stable (t : ℝ) (w : Ext L) (hw : w ∈ gradients L) :
    moveY L t w ∈ gradients L := by
  refine stable _ ?_ w hw
  intro u hu
  obtain ⟨g,rfl⟩ := (gen_iff _).mp hu
  refine (gen_iff _).mpr ⟨g.ymove t, ?_⟩
  apply Lp.ext
  filter_upwards [(g.ymove t).gradient_ae (ν := transverse L), moveY_ae t (g.gradient _),
    (side_mp t).quasiMeasurePreserving.ae (g.gradient_ae (ν := transverse L))] with p h k l
  rw [h,k,l]
  ext i
  exact g.ymove_diff t i p

theorem moveY_commute (t : ℝ) (w : Ext L) :
    (gradients L).starProjection (moveY L t w) = moveY L t ((gradients L).starProjection w) := by
  refine project_commute _ _ (moveY L (-t)) ?_ (moveY_stable t) (moveY_stable _) w
  intro v
  apply Lp.ext
  filter_upwards [moveY_ae t (moveY L (-t) v),
    (side_mp t).quasiMeasurePreserving.ae (moveY_ae (-t) v)] with p hp hq
  rw [hp, hq]
  change v (p.1, p.2.1 + (t : AddCircle L) + ((-t : ℝ) : AddCircle L), p.2.2) = v p
  simp

end Periodic

end MicromagneticDynamicsLaw.Fourier
