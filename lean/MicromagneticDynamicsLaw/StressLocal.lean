-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressShift

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-! ## Inner variations for local densities on the slab

The energy density depends on height, the spin and all three components of
the spatial gradient. No derivative of a material coefficient in height is used.
-/

/-- Spatial direction of a planar translation. -/
def planeDir (v : Dynamics.Plane) : Space := (0,v)
def normal : Space := (1,0)

/-- Value and derivative columns in z, x, y order. -/
abbrev Jet := Vec × Vec × Vec × Vec
abbrev Density := ℝ → Jet → ℝ

def jet (f : Space → Vec) (p : Space) : Jet :=
  (f p, D normal f p, D (planeDir ex) f p, D (planeDir ey) f p)

def along (f : Space → Vec) (v : Dynamics.Plane) := D (planeDir v) f
def density (e : Density) (f : Space → Vec) (p : Space) := e p.1 (jet f p)
def differential (e : Density) (f : Space → Vec) (p : Space) :=
  fderiv ℝ (e p.1) (jet f p)

def variation (e : Density) (f η : Space → Vec) (p : Space) :=
  differential e f p (jet η p)

/-- Components of the stress contracted against the direction v. The second
term subtracts the energy density from the diagonal of the planar block. -/
def stressX (e : Density) (f : Space → Vec) (v : Dynamics.Plane) (p : Space) :=
  differential e f p (0,0,along f v p,0) - v.1 * density e f p
def stressY (e : Density) (f : Space → Vec) (v : Dynamics.Plane) (p : Space) :=
  differential e f p (0,0,0,along f v p) - v.2 * density e f p

def test (f : Space → Vec) (v : Dynamics.Plane) (n : ℕ) (p : Space) :=
  cut n p.2 • along f v p

def boundary (e : Density) (f : Space → Vec) (v : Dynamics.Plane) (n : ℕ) (p : Space) :=
  D ex (cut n) p.2 * stressX e f v p + D ey (cut n) p.2 * stressY e f v p

variable {f : Space → Vec} {p : Space} {e : Density}

theorem partial_regular (hf : ContDiffAt ℝ 2 f p) (w : Space) :
    ContDiffAt ℝ 1 (D w f) p :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem mixed_at (hf : ContDiffAt ℝ 2 f p) (v w : Space) :
    D v (D w f) p = D w (D v f) p := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply h (differentiableAt_const w),
    fderiv_clm_apply h (differentiableAt_const v)]
  simpa using hf.isSymmSndFDerivAt (by simp) v w

theorem move_derivative (hf : DifferentiableAt ℝ f p) (v : Dynamics.Plane) :
    HasDerivAt (fun r : ℝ => f (move (r • v) p)) (along f v p) 0 := by
  have hd := hf.hasFDerivAt.hasLineDerivAt (planeDir v)
  obtain ⟨z,x⟩ := p
  simpa [HasLineDerivAt,along,D,planeDir,Prod.mk_add_mk,Prod.smul_mk] using hd

set_option synthInstance.maxHeartbeats 80000 in
/-- On differentiating the gradient columns, the mixed derivatives occur
only in the bounded region where the cutoff is nonzero. -/
theorem jet_derivative (hf : ContDiffAt ℝ 2 f p) (v : Dynamics.Plane) :
    HasDerivAt (fun r : ℝ => jet f (move (r • v) p)) (jet (along f v) p) 0 := by
  have h (w : Space) : HasDerivAt (fun r : ℝ => D w f (move (r • v) p))
      (D w (along f v) p) 0 := by
    rw [along,mixed_at hf w (planeDir v)]
    exact move_derivative ((partial_regular hf w).differentiableAt (by simp)) v
  exact (move_derivative (hf.differentiableAt (by norm_num)) v).prodMk
    ((h normal).prodMk ((h (planeDir ex)).prodMk (h (planeDir ey))))

theorem density_derivative (hf : ContDiffAt ℝ 2 f p)
    (he : DifferentiableAt ℝ (e p.1) (jet f p)) (v : Dynamics.Plane) :
    HasDerivAt (fun r : ℝ => density e f (move (r • v) p))
      (variation e f (along f v) p) 0 := by
  have hc : HasFDerivAt (e p.1) (differential e f p) (jet f (move ((0:ℝ) • v) p)) := by
    simpa [differential] using he.hasFDerivAt
  exact hc.comp_hasDerivAt (0:ℝ) (jet_derivative hf v)

theorem test_partial (hf : ContDiffAt ℝ 2 f p) (v : Dynamics.Plane) (n : ℕ) (w : Space) :
    D w (test f v n) p = cut n p.2 • D w (along f v) p +
      D w.2 (cut n) p.2 • along f v p := by
  have hc := (cut_contDiff n).differentiable (by simp) p.2
  have hd : DifferentiableAt ℝ (along f v) p :=
    (partial_regular hf (planeDir v)).differentiableAt (by simp)
  change fderiv ℝ ((cut n ∘ (Prod.snd : Space → Dynamics.Plane)) • along f v) p w = _
  rw [fderiv_smul (hc.comp p differentiableAt_snd) hd, fderiv_comp p hc differentiableAt_snd,
    fderiv_snd]
  rfl

theorem test_jet (hf : ContDiffAt ℝ 2 f p) (v : Dynamics.Plane) (n : ℕ) :
    jet (test f v n) p = cut n p.2 • jet (along f v) p +
      D ex (cut n) p.2 • ((0,0,along f v p,0) : Jet) +
      D ey (cut n) p.2 • ((0,0,0,along f v p) : Jet) := by
  simp [jet,test_partial hf,normal,planeDir,Prod.smul_mk,Prod.mk_add_mk,
    show ∀ y : Dynamics.Plane, D 0 (cut n) y = 0 from fun y => map_zero _]
  rfl

theorem decompose (v x : Dynamics.Plane) (n : ℕ) :
    D v (cut n) x = v.1 * D ex (cut n) x + v.2 * D ey (cut n) x := by
  have he : v.1 • ex + v.2 • ey = v := by simp [ex,ey,Prod.smul_mk,Prod.mk_add_mk]
  unfold D
  conv_lhs => rw [← he]
  rw [map_add,map_smul,map_smul]
  rfl

/-- Local stress identity before integration. -/
theorem stress_identity (hf : ContDiffAt ℝ 2 f p)
    (he : DifferentiableAt ℝ (e p.1) (jet f p)) (v : Dynamics.Plane) (n : ℕ) :
    HasLineDerivAt ℝ (fun x => cut n x * density e f (p.1,x))
      (variation e f (test f v n) p - boundary e f v n p) p.2 v := by
  have hc : HasDerivAt (fun r : ℝ => cut n (p.2 + r • v)) (D v (cut n) p.2) 0 :=
    ((cut_contDiff n).differentiable (by simp) p.2).hasFDerivAt.hasLineDerivAt _
  apply (hc.mul (density_derivative hf he v)).congr_deriv
  rw [decompose v]
  simp only [zero_smul,add_zero,move_apply,Prod.mk.eta,variation,
    test_jet hf,map_add,map_smul,smul_eq_mul,boundary,stressX,stressY]
  ring

/-! ## Removal of the spatial cutoff -/

variable {μ : Measure Space}

theorem weight_limit {a : Space → ℝ} (ha : Integrable a μ)
    (χ : ℕ → Dynamics.Plane → ℝ) (hc : ∀ n, Continuous (χ n))
    {C L : ℝ} (hb : ∀ n x, |χ n x| ≤ C)
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 L)) :
    (∀ n, Integrable (fun p => χ n p.2 * a p) μ) ∧
      Tendsto (fun n => ∫ p, χ n p.2 * a p ∂μ) atTop (𝓝 (L * ∫ p, a p ∂μ)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun p => χ n p.2 * a p) μ :=
    ((hc n).comp continuous_snd).aestronglyMeasurable.mul ha.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ p ∂μ, ‖χ n p.2 * a p‖ ≤ C * ‖a p‖ := by
    filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs (χ n _)]
    exact mul_le_mul_of_nonneg_right (hb n _) (norm_nonneg _)
  have hi := ha.norm.const_mul C
  refine ⟨fun n => hi.mono' (hm n) (hbound n),?_⟩
  rw [← integral_const_mul]
  exact tendsto_integral_of_dominated_convergence _ hm hi hbound
    (Eventually.of_forall fun p => (hl p.2).mul tendsto_const_nhds)

theorem cut_limit {a : Space → ℝ} (ha : Integrable a μ) :
    (∀ n, Integrable (fun p => cut n p.2 * a p) μ) ∧
      Tendsto (fun n => ∫ p, cut n p.2 * a p ∂μ) atTop (𝓝 (∫ p, a p ∂μ)) := by
  simpa only [one_mul] using weight_limit ha cut
    (fun n => (cut_contDiff n).continuous) cut_bound cut_tendsto

theorem tail_limit {a : Space → ℝ} (ha : Integrable a μ) (v : Dynamics.Plane) :
    (∀ n, Integrable (fun p => D v (cut n) p.2 * a p) μ) ∧
      Tendsto (fun n => ∫ p, D v (cut n) p.2 * a p ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := D_cut_bound v
  have hb' (n : ℕ) (x : Dynamics.Plane) : |D v (cut n) x| ≤ C :=
    (hb n x).trans (div_le_self hC (radius_ge n))
  have hc (n : ℕ) : Continuous (D v (cut n)) :=
    ((cut_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hl (x : Dynamics.Plane) : Tendsto (fun n => D v (cut n) x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eventually x] with n hn using (D_cut_zero n v (.inl hn)).symm
  simpa only [zero_mul] using weight_limit ha (fun n => D v (cut n)) hc hb' hl

theorem boundary_limit {v : Dynamics.Plane}
    (hx : Integrable (stressX e f v) μ) (hy : Integrable (stressY e f v) μ) :
    (∀ n, Integrable (boundary e f v n) μ) ∧
      Tendsto (fun n => ∫ p, boundary e f v n p ∂μ) atTop (𝓝 0) := by
  obtain ⟨ix,lx⟩ := tail_limit hx ex
  obtain ⟨iy,ly⟩ := tail_limit hy ey
  refine ⟨fun n => (ix n).add (iy n),?_⟩
  have ht := lx.add ly
  rw [add_zero] at ht
  exact ht.congr fun n => (integral_add (ix n) (iy n)).symm

variable {F : Film}

/-- For a planar directional derivative the slab has no end faces. -/
theorem integral_planar (hS : F.S = slab F.h) {a b : Space → ℝ}
    (ha : Integrable a F.μ) (hb : Integrable b F.μ) (v : Dynamics.Plane)
    (hd : ∀ z ∈ layer F.h, ∀ x, HasLineDerivAt ℝ (fun y => a (z,y)) (b (z,x)) x v) :
    (∫ p, b p ∂F.μ) = 0 := by
  rw [measure_eq hS] at ha hb ⊢
  rw [integral_prod _ hb]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (layer F.h) from measurableSet_Icc),
    ha.prod_right_ae,hb.prod_right_ae] with z hz h1 h2
  have e' := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Dynamics.Plane))
    (f := fun _ => (1:ℝ)) (f' := fun _ => 0)
    (g := fun y => a (z,y)) (g' := fun y => b (z,y))
    (v := v) (by simp) (by simpa using h2) (by simpa using h1)
    (fun _ _ => hasDerivAt_const (0:ℝ) (1:ℝ)) (fun x _ => hd z hz x)
  simpa using e'

/-- Tangent variations of compact planar support need not vanish at either face. -/
structure Admissible (S : Set Space) (f η : Space → Vec) : Prop where
  regular : ∀ p ∈ S, ContDiffAt ℝ 1 η p
  tangent : ∀ p ∈ S, ⟪f p,η p⟫ = 0
  bounded : ∃ R : ℝ, ∀ p : Space, R ≤ ‖p.2‖ → η p = 0

/-- The first variation for a given test. -/
def VariationIdentity (F : Film) (e : Density) (f G η : Space → Vec) : Prop :=
  Integrable (variation e f η) F.μ ∧
  (∫ p, ⟪G p,η p⟫ ∂F.μ) = ∫ p, variation e f η p ∂F.μ

/-- The natural-boundary identity for the local field G. Only compactly
supported test variations are used. -/
def Natural (F : Film) (e : Density) (f G : Space → Vec) : Prop :=
  ∀ η, Admissible F.S f η → VariationIdentity F e f G η

/-- It suffices to have the weak identity for the localized derivatives. -/
def CutoffRule (F : Film) (e : Density) (f G : Space → Vec) : Prop :=
  ∀ v ∈ ({ex,ey} : Set Dynamics.Plane), ∀ n, Admissible F.S f (test f v n) →
    VariationIdentity F e f G (test f v n)

theorem Natural.cutoffs {G : Space → Vec} (h : Natural F e f G) : CutoffRule F e f G :=
  fun _ _ _ hη => h _ hη

open scoped ContDiff in
theorem smooth_test (v : Dynamics.Plane) (n : ℕ) (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (test f v n) p := by
  have hc : ContDiff ℝ ∞ (cut n) :=
    bump.contDiff.comp (f := fun x : Dynamics.Plane => (radius n)⁻¹ • x) (by fun_prop)
  exact (hc.contDiffAt.comp p contDiffAt_snd).smul
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem admissible_test (hf : ∀ p ∈ F.S, ContDiffAt ℝ 2 f p)
    {v : Dynamics.Plane} (ht : ∀ p ∈ F.S, ⟪f p,along f v p⟫ = 0) (n : ℕ) :
    Admissible F.S f (test f v n) := by
  constructor
  · intro p hp
    exact ((cut_contDiff n).contDiffAt.comp p contDiffAt_snd).smul
      (partial_regular (hf p hp) (planeDir v))
  · intro p hp
    rw [test,real_inner_smul_right,ht p hp,mul_zero]
  · exact ⟨2 * radius n, fun p hp => by rw [test,cut_zero n hp,zero_smul]⟩

/-- Differentiability is needed only along the realized spin jets at each height. -/
structure LocalData (F : Film) (e : Density) (f : Space → Vec) : Prop where
  smooth : ∀ p ∈ F.S, DifferentiableAt ℝ (e p.1) (jet f p)
  energy : Integrable (density e f) F.μ
  sx : ∀ v ∈ ({ex,ey} : Set Dynamics.Plane), Integrable (stressX e f v) F.μ
  sy : ∀ v ∈ ({ex,ey} : Set Dynamics.Plane), Integrable (stressY e f v) F.μ

/-- Testing against the actual localized derivative leaves only the stress
against the cutoff gradient. -/
theorem compact_identity (hS : F.S = slab F.h) (hf : ∀ p ∈ F.S, ContDiffAt ℝ 2 f p)
    (he : LocalData F e f) {G : Space → Vec} (hn : CutoffRule F e f G)
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane))
    (ht : ∀ p ∈ F.S, ⟪f p,along f v p⟫ = 0) (n : ℕ) :
    (∫ p, cut n p.2 * ⟪G p,along f v p⟫ ∂F.μ) = ∫ p, boundary e f v n p ∂F.μ := by
  obtain ⟨hi,hw⟩ := hn v hv n (admissible_test hf ht n)
  simp only [test,real_inner_smul_right] at hw
  rw [hw]
  have hb := (boundary_limit (he.sx v hv) (he.sy v hv)).1 n
  apply sub_eq_zero.mp
  rw [← integral_sub hi hb]
  apply integral_planar hS ((cut_limit he.energy).1 n) (hi.sub hb) v
  intro z hz x
  have hp : (z,x) ∈ F.S := hS.symm ▸ (show (z,x) ∈ slab F.h from ⟨hz,mem_univ _⟩)
  exact stress_identity (hf _ hp) (he.smooth _ hp) v n

/-- Translation cancellation without global square integrability of any
second derivative. The stress and the force pairing have only L¹ tails. -/
theorem local_cancel (hS : F.S = slab F.h) (hf : ∀ p ∈ F.S, ContDiffAt ℝ 2 f p)
    (he : LocalData F e f) {G : Space → Vec} (hn : CutoffRule F e f G)
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane))
    (ht : ∀ p ∈ F.S, ⟪f p,along f v p⟫ = 0)
    (hi : Integrable (fun p => ⟪G p,along f v p⟫) F.μ) :
    (∫ p, ⟪G p,along f v p⟫ ∂F.μ) = 0 :=
  tendsto_nhds_unique ((cut_limit hi).2.congr (compact_identity hS hf he hn hv ht))
    (boundary_limit (he.sx v hv) (he.sy v hv)).2

end MicromagneticDynamicsLaw.Stress
