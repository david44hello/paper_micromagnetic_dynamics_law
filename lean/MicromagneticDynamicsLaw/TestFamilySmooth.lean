-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherPeriodic

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether.TestFamily

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set
open scoped ContDiff

/-! Smooth functions on a cylinder via the real covering map. -/

abbrev Point (L : ℝ) := ℝ × AddCircle L × ℝ
abbrev Chart := ℝ × ℝ × ℝ

def cover (L : ℝ) (x : Chart) : Point L := (x.1, x.2.1, x.2.2)

variable {L : ℝ}

theorem cover_cont (L : ℝ) : Continuous (cover L) := by
  unfold cover
  fun_prop

theorem cover_surj (L : ℝ) : Function.Surjective (cover L) := by
  rintro ⟨x, y, z⟩
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(x,s,z),rfl⟩

theorem cover_open (L : ℝ) : IsOpenMap (cover L) := by
  have h : IsOpenMap (fun x : ℝ => (x : AddCircle L)) := QuotientAddGroup.isOpenMap_coe
  have h₀ : IsOpenMap (id : ℝ → ℝ) := fun _ hu => by simpa using hu
  exact h₀.prodMap (h.prodMap h₀)

@[simp] theorem cover_zero (L : ℝ) : cover L 0 = 0 := rfl
theorem cover_add (x y : Chart) : cover L (x+y) = cover L x + cover L y := rfl

def axis (i : Fin 3) : Chart := ![(1,0,0), (0,1,0), (0,0,1)] i

/-- The three derivatives are taken along the real one-parameter groups. -/
def partialD (v : Chart) (f : Point L → ℝ) (p : Point L) : ℝ :=
  deriv (fun t : ℝ => f (p + cover L (t • v))) 0

def Smooth (f : Point L → ℝ) : Prop := ContDiff ℝ ∞ (f ∘ cover L)

variable {f : Point L → ℝ}

theorem Smooth.continuous (h : Smooth f) : Continuous f :=
  ((cover_open L).isQuotientMap (cover_cont L) (cover_surj L)).continuous_iff.mpr
    (ContDiff.continuous h)

theorem Smooth.line (h : Smooth f) (v : Chart) (x : Chart) (a : ℝ) :
    HasDerivAt (fun t : ℝ => f (cover L x + cover L (t • v)))
      (fderiv ℝ (f ∘ cover L) (x + a • v) v) a := by
  have ht : HasDerivAt (fun t : ℝ => x + t • v) v a := by
    simpa using ((hasDerivAt_id' a).smul_const v).const_add x
  exact ((ContDiff.differentiable h (by simp)) _).hasFDerivAt.comp_hasDerivAt a ht

theorem Smooth.partial_cover (h : Smooth f) (v : Chart) (x : Chart) :
    partialD v f (cover L x) = fderiv ℝ (f ∘ cover L) x v := by
  simpa only [partialD, zero_smul, add_zero] using (h.line v x 0).deriv

theorem Smooth.partial (h : Smooth f) (v : Chart) : Smooth (partialD v f) := by
  unfold Smooth
  rw [show partialD v f ∘ cover L = (fun x => fderiv ℝ (f ∘ cover L) x v)
    from funext (h.partial_cover v)]
  exact (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const


theorem Smooth.deriv_at (h : Smooth f) (v : Chart) (p : Point L) (a : ℝ) :
    HasDerivAt (fun t : ℝ => f (p + cover L (t • v)))
      (partialD v f (p + cover L (a • v))) a := by
  obtain ⟨x,rfl⟩ := cover_surj L p
  rw [← cover_add, h.partial_cover]
  exact h.line v x a

theorem Smooth.negative (h : Smooth f) (v : Chart) (p : Point L) (a : ℝ) :
    HasDerivAt (fun t : ℝ => f (p + cover L ((-t) • v)))
      (-partialD v f (p + cover L ((-a) • v))) a := by
  simpa only [zero_sub] using (h.deriv_at v p (0 - a)).comp_const_sub 0 a

theorem Smooth.second (h : Smooth f) (v w : Chart) (x : Chart) :
    partialD w (partialD v f) (cover L x) =
      fderiv ℝ (fderiv ℝ (f ∘ cover L)) x w v := by
  rw [(h.partial v).partial_cover,
    show partialD v f ∘ cover L = (fun x => fderiv ℝ (f ∘ cover L) x v)
      from funext (h.partial_cover v)]
  have hh := (contDiff_infty_iff_fderiv.mp h).2.differentiable (by simp) x
  rw [(hh.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

theorem Smooth.commute (h : Smooth f) (v w : Chart) :
    partialD w (partialD v f) = partialD v (partialD w f) := by
  funext p
  obtain ⟨x,rfl⟩ := cover_surj L p
  rw [h.second, h.second]
  exact ((ContDiff.contDiffAt h).isSymmSndFDerivAt (by simp)).eq w v

theorem support_partial (v : Chart) (f : Point L → ℝ) :
    tsupport (partialD v f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro p hp
  by_contra h
  have h₀ : Continuous (fun t : ℝ => p + cover L (t • v)) :=
    continuous_const.add ((cover_cont L).comp (continuous_id.smul continuous_const))
  have ht : Tendsto (fun t : ℝ => p + cover L (t • v)) (𝓝 0) (𝓝 p) := by
    simpa using h₀.tendsto 0
  have he : (fun t : ℝ => f (p + cover L (t • v))) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) :=
    ht.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
  exact hp (he.deriv_eq.trans (deriv_const _ _))

/-- Smooth periodic tests compactly supported in the open z range Z. -/
structure Test (L : ℝ) (Z : Set ℝ) where
  val : Point L → ℝ
  smooth : Smooth val
  compact : HasCompactSupport val
  inside : ∀ p ∈ tsupport val, p.2.2 ∈ Z

namespace Test

variable {Z : Set ℝ} (g : Test L Z)

def diff (i : Fin 3) : Test L Z where
  val := partialD (axis i) g.val
  smooth := g.smooth.partial _
  compact := IsCompact.of_isClosed_subset g.compact (isClosed_tsupport _) (support_partial _ _)
  inside p hp := g.inside p (support_partial _ _ hp)

theorem mixed (i j : Fin 3) : ((g.diff i).diff j).val = ((g.diff j).diff i).val :=
  g.smooth.commute _ _

/-- Horizontal translates preserve the distance from the slab faces. -/
def move (d : Chart) (hd : d.2.2 = 0) : Test L Z where
  val p := g.val (p + cover L d)
  smooth := by
    have h : ContDiff ℝ ∞ (fun x : Chart => x + d) := by fun_prop
    have he : ContDiff ℝ ∞ (g.val ∘ cover L) := g.smooth
    have hc := he.comp h
    exact hc
  compact := by
    refine IsCompact.of_isClosed_subset
      (IsCompact.image g.compact (continuous_id.sub (continuous_const (y := cover L d))))
      (isClosed_tsupport _) ?_
    intro p hp
    have he := tsupport_comp_subset_preimage g.val
      (continuous_id.add (continuous_const (y := cover L d))) hp
    exact ⟨p + cover L d, he, add_sub_cancel_right _ _⟩
  inside p hp := by
    have he := tsupport_comp_subset_preimage g.val
      (continuous_id.add (continuous_const (y := cover L d))) hp
    have hz := g.inside (p + cover L d) he
    simpa [cover, hd] using hz

theorem diff_move (d : Chart) (hd : d.2.2 = 0) (i : Fin 3) (p : Point L) :
    ((g.move d hd).diff i).val p = (g.diff i).val (p + cover L d) := by
  change deriv (fun t : ℝ => g.val ((p + cover L (t • axis i)) + cover L d)) 0 =
    deriv (fun t : ℝ => g.val ((p + cover L d) + cover L (t • axis i))) 0
  congr 1
  funext t
  rw [add_right_comm]

variable (ν : Measure (AddCircle L × ℝ)) [IsFiniteMeasureOnCompacts (cyl ν)]

theorem mem : MemLp g.val 2 (cyl ν) :=
  g.smooth.continuous.memLp_of_hasCompactSupport g.compact

def elem : Scalar ν := (g.mem ν).toLp _

theorem elem_ae : g.elem ν =ᵐ[cyl ν] g.val := (g.mem ν).coeFn_toLp

def jet : Scalar ν × (Fin 3 → Scalar ν) :=
  (g.elem ν, fun i => (g.diff i).elem ν)

end Test

end MicromagneticDynamicsLaw.Noether.TestFamily
