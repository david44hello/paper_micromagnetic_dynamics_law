-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressEnergy

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-! ## Sufficient conditions for integrable density and stress -/

/-- The reference spin has no spatial gradient. -/
def base (ref : Vec) : Jet := (ref,0,0,0)
def delta (f : Space → Vec) (ref : Vec) (p : Space) : Jet := jet f p - base ref

/-- A normalized density with continuous derivative in the jet variables.
The continuity assumptions allow dependence on the height. No differentiability
with respect to the height is required. -/
structure Material (h : ℝ) (e : Density) (ref : Vec) : Prop where
  value : ContinuousOn (fun q : ℝ × Jet => e q.1 q.2) (layer h ×ˢ univ)
  first : ContinuousOn (fun q : ℝ × Jet => fderiv ℝ (e q.1) q.2) (layer h ×ˢ univ)
  diff : ∀ z ∈ layer h, Differentiable ℝ (e z)
  zero : ∀ z ∈ layer h, e z (base ref) = 0
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ layer h, ∀ j : Jet,
    ‖fderiv ℝ (e z) j‖ ≤ C * (1 + ‖j - base ref‖)

/-- The remaining first-order decay input for the full three-dimensional gradient. -/
structure SpatialDecay (F : Film) (t : ℝ) (ref : Vec) : Prop extends Decay F t ref where
  dz : Integrable (D normal (profile F t)) F.μ
  dz2 : MemLp (D normal (profile F t)) 2 F.μ

variable {F : Film} {e : Density} {ref : Vec} {t : ℝ}

theorem along_mem {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane))
    (hd : Decay F t ref) (ht : 0 ≤ t) :
    Integrable (along (profile F t) v) F.μ ∧ MemLp (along (profile F t) v) 2 F.μ := by
  have h : Integrable (partialField F.m t (axis v)) F.μ := by
    rcases (show v = ex ∨ v = ey by simpa using hv) with rfl | rfl
    · exact hd.dx
    · exact hd.dy
  have he : partialField F.m t (axis v) =ᵐ[F.μ] along (profile F t) v := by
    filter_upwards [ae_restrict_mem F.measurable] with p hp using (along_eq ht hp v).symm
  exact ⟨h.congr he,(F.mem ht (axis_mem hv)).ae_eq he⟩

theorem SpatialDecay.jet_mem (H : SpatialDecay F t ref) (ht : 0 ≤ t) :
    Integrable (delta (profile F t) ref) F.μ ∧ MemLp (delta (profile F t) ref) 2 F.μ := by
  obtain ⟨ix,mx⟩ := along_mem (v := ex) (by simp) H.toDecay ht
  obtain ⟨iy,my⟩ := along_mem (v := ey) (by simp) H.toDecay ht
  have he : delta (profile F t) ref = fun p =>
      (deviation F t ref p,D normal (profile F t) p,
        along (profile F t) ex p,along (profile F t) ey p) := by
    funext p
    simp [delta,jet,base,along,profile,deviation,Prod.mk_sub_mk]
  rw [he]
  constructor
  · exact (H.excess.prodMk (H.dz.prodMk (ix.prodMk iy)))
  · exact memLp_prod_iff.mpr ⟨H.toDecay.square ht,memLp_prod_iff.mpr
      ⟨H.dz2,memLp_prod_iff.mpr ⟨mx,my⟩⟩⟩

theorem jet_cont {S : Set Space} {f : Space → Vec} (hf : ∀ p ∈ S, ContDiffAt ℝ 1 f p) :
    ContinuousOn (jet f) S := by
  intro p hp
  have hd (w : Space) : ContinuousAt (D w f) p :=
    ((hf p hp).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  exact ((hf p hp).continuousAt.prodMk ((hd normal).prodMk
    ((hd (planeDir ex)).prodMk (hd (planeDir ey))))).continuousWithinAt

theorem profile_jet (ht : 0 ≤ t) :
    ContinuousOn (fun p => (p.1,jet (profile F t) p)) F.S :=
  continuousOn_fst.prodMk (jet_cont fun _ hp => (profile_regular ht hp).of_le (by norm_num))

theorem Material.field_cont (H : Material F.h e ref) (ht : 0 ≤ t) :
    ContinuousOn (differential e (profile F t)) F.S :=
  H.first.comp (profile_jet ht) (fun _ hp => ⟨(F.sub hp).1,mem_univ _⟩)

theorem value_bound {g : Jet → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : Differentiable ℝ g)
    {j₀ : Jet} (hz : g j₀ = 0) (h : ∀ j : Jet, ‖fderiv ℝ g j‖ ≤ C * (1 + ‖j-j₀‖))
    (j : Jet) : ‖g j‖ ≤ C * (1 + ‖j - j₀‖) * ‖j - j₀‖ := by
  let r := ‖j - j₀‖
  have hb (x : Jet) (hx : x ∈ Metric.closedBall j₀ r) :
      ‖fderiv ℝ g x‖ ≤ C * (1 + r) := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    exact (h x).trans (mul_le_mul_of_nonneg_left (by gcongr) hC)
  have hj : j ∈ Metric.closedBall j₀ r := by rw [Metric.mem_closedBall,dist_eq_norm]
  simpa only [hz,sub_zero] using
    (convex_closedBall j₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hg x) hb (Metric.mem_closedBall_self (norm_nonneg _)) hj

theorem estimate {E : Type*} [NormedAddCommGroup E] {μ : Measure Space}
    {g : Space → ℝ} (hm : AEStronglyMeasurable g μ)
    {a : Space → Jet} (ha : MemLp a 2 μ) {w : Space → E}
    (iw : Integrable w μ) (mw : MemLp w 2 μ) (C : ℝ)
    (hb : ∀ᵐ p ∂μ, ‖g p‖ ≤ C * (1 + ‖a p‖) * ‖w p‖) : Integrable g μ := by
  apply ((iw.norm.add (ha.norm.integrable_mul mw.norm)).const_mul C).mono' hm
  filter_upwards [hb] with p hp
  change ‖g p‖ ≤ C * (‖w p‖ + ‖a p‖ * ‖w p‖)
  exact hp.trans_eq (by ring)

theorem Material.energy (H : Material F.h e ref) (hd : SpatialDecay F t ref) (ht : 0 ≤ t) :
    Integrable (density e (profile F t)) F.μ := by
  have hc : ContinuousOn (density e (profile F t)) F.S :=
    H.value.comp (profile_jet ht) (fun _ hp => ⟨(F.sub hp).1,mem_univ _⟩)
  obtain ⟨hi,hm⟩ := hd.jet_mem ht
  obtain ⟨C,hC,hb⟩ := H.growth
  apply estimate (hc.aestronglyMeasurable F.measurable) hm hi hm C
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  have h := (F.sub hp).1
  exact value_bound hC (H.diff _ h) (H.zero _ h) (hb _ h) _

theorem Material.pair (H : Material F.h e ref) (hd : SpatialDecay F t ref) (ht : 0 ≤ t)
    {w : Space → Jet} (hi : Integrable w F.μ) (hm : MemLp w 2 F.μ) (hc : ContinuousOn w F.S) :
    Integrable (fun p => differential e (profile F t) p (w p)) F.μ := by
  obtain ⟨C,_,hb⟩ := H.growth
  apply estimate (((H.field_cont ht).clm_apply hc).aestronglyMeasurable F.measurable)
    (hd.jet_mem ht).2 hi hm C
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  exact ((differential e (profile F t) p).le_opNorm (w p)).trans
    (mul_le_mul_of_nonneg_right (hb _ (F.sub hp).1 _) (norm_nonneg _))

/-- The growth bound and the L¹ and L² first-order hypotheses imply
all stress and energy integrability assumptions. -/
theorem Material.localData (H : Material F.h e ref) (hd : SpatialDecay F t ref) (ht : 0 ≤ t) :
    LocalData F e (profile F t) := by
  have hc (v : Dynamics.Plane) : ContinuousOn (along (profile F t) v) F.S := by
    intro p hp
    exact (partial_regular (profile_regular ht hp) _).continuousAt.continuousWithinAt
  have hi : Integrable (fun _ : Space => (0 : Vec)) F.μ := memLp_one_iff_integrable.mp MemLp.zero'
  have he := H.energy hd ht
  refine ⟨fun _ hp => H.diff _ (F.sub hp).1 _,he,?_,?_⟩
  · intro v hv
    obtain ⟨i,m⟩ := along_mem hv hd.toDecay ht
    have h := H.pair hd ht (w := fun p => (0,0,along (profile F t) v p,0))
      (hi.prodMk (hi.prodMk (i.prodMk hi))) (memLp_prod_iff.mpr ⟨MemLp.zero',
        memLp_prod_iff.mpr ⟨MemLp.zero',memLp_prod_iff.mpr ⟨m,MemLp.zero'⟩⟩⟩)
      (continuousOn_const.prodMk (continuousOn_const.prodMk ((hc v).prodMk continuousOn_const)))
    exact h.sub (he.const_mul v.1)
  · intro v hv
    obtain ⟨i,m⟩ := along_mem hv hd.toDecay ht
    have h := H.pair hd ht (w := fun p => (0,0,0,along (profile F t) v p))
      (hi.prodMk (hi.prodMk (hi.prodMk i))) (memLp_prod_iff.mpr ⟨MemLp.zero',
        memLp_prod_iff.mpr ⟨MemLp.zero',memLp_prod_iff.mpr ⟨MemLp.zero',m⟩⟩⟩)
      (continuousOn_const.prodMk (continuousOn_const.prodMk (continuousOn_const.prodMk (hc v))))
    exact h.sub (he.const_mul v.2)

theorem patch_integrable {E : Type*} [NormedAddCommGroup E] (hS : F.S = slab F.h)
    {g : Space → E} (hc : ContinuousOn g F.S) {R : ℝ} (hb : ∀ p, R < ‖p.2‖ → g p = 0) :
    Integrable g F.μ := by
  let K := layer F.h ×ˢ Metric.closedBall (0 : Dynamics.Plane) R
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : K ⊆ F.S := by
    rw [hS]
    exact fun p hp => ⟨hp.1,mem_univ _⟩
  apply ((hc.mono hs).integrableOn_compact hk).of_forall_sdiff_eq_zero F.measurable
  intro p hp
  apply hb
  by_contra! h
  exact hp.2 ⟨(F.sub hp.1).1,by simpa [Metric.mem_closedBall] using h⟩

theorem test_spaces (hS : F.S = slab F.h) {f η : Space → Vec} (hη : Admissible F.S f η) :
    Integrable η F.μ ∧ MemLp η 2 F.μ := by
  obtain ⟨R,hR⟩ := hη.bounded
  have hc : ContinuousOn η F.S :=
    fun p hp => (hη.regular p hp).continuousAt.continuousWithinAt
  have hi := patch_integrable hS hc (R := R) (fun p hp => hR p hp.le)
  refine ⟨hi,(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr ?_⟩
  apply patch_integrable hS (hc.norm.pow 2) (R := R)
  intro p hp
  simp [hR p hp.le]

theorem jet_zero {η : Space → Vec} {R : ℝ} (hb : ∀ p : Space, R ≤ ‖p.2‖ → η p = 0)
    {p : Space} (hp : R < ‖p.2‖) : jet η p = 0 := by
  have he : η =ᶠ[𝓝 p] fun _ => (0 : Vec) :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp)
      (fun q hq => hb q hq.le)
  simp [jet,hb p hp.le,D,he.fderiv_eq]

theorem Material.test_integrable (H : Material F.h e ref) (hS : F.S = slab F.h)
    (ht : 0 ≤ t) {η : Space → Vec} (hη : Admissible F.S (profile F t) η) :
    Integrable (variation e (profile F t) η) F.μ := by
  obtain ⟨R,hR⟩ := hη.bounded
  apply patch_integrable hS ((H.field_cont ht).clm_apply (jet_cont hη.regular)) (R := R)
  intro p hp
  rw [jet_zero hR hp,map_zero]

/-! ## Natural boundary data for the whole field -/

variable {L : Flow F} {Q : Interaction F} {c B : Vec} {pin : Field F.μ}

open scoped ContDiff

/-- First variation of the full internal energy for an individual test.
The source in this identity is unprojected. -/
def FirstVariation (L : Flow F) (t : ℝ) (e : Density) (Q : Interaction F) (ref c B : Vec)
    (pin : Field F.μ) (η : Space → Vec) : Prop :=
    (∫ p, ⟪L.internalGradient B pin t p,η p⟫ ∂F.μ) =
      (∫ p, variation e (profile F t) η p ∂F.μ) +
        ∫ p, ⟪Q.source (excess F ref (profile F t)) p + c,η p⟫ ∂F.μ

/-- At a single time, the natural weak first variation against compact planar
C¹ tangent variations. Both faces are free. -/
def Weak (L : Flow F) (t : ℝ) (e : Density) (Q : Interaction F) (ref c B : Vec)
    (pin : Field F.μ) : Prop :=
  ∀ η, Admissible F.S (profile F t) η → FirstVariation L t e Q ref c B pin η

/-- For smooth profiles the weak identity may be restricted to smooth tests. -/
def SmoothWeak (L : Flow F) (t : ℝ) (e : Density) (Q : Interaction F) (ref c B : Vec)
    (pin : Field F.μ) : Prop :=
  ∀ η, Admissible F.S (profile F t) η → (∀ p ∈ F.S, ContDiffAt ℝ ∞ η p) →
    FirstVariation L t e Q ref c B pin η

theorem test_internal (hS : F.S = slab F.h) (L : Flow F) (ht : 0 < t)
    (B : Vec) (pin : Field F.μ) {η : Space → Vec}
    (hη : Admissible F.S (profile F t) η) :
    Integrable (fun p => ⟪L.internalGradient B pin t p,η p⟫) F.μ := by
  obtain ⟨hi,hm⟩ := test_spaces hS hη
  have hu := inner_integrable ((L.effective_mem ht).sub (Lp.memLp pin)) hm
  apply (hu.add (hi.const_inner B)).congr
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [Pi.add_apply,Pi.sub_apply,Flow.internalGradient,inner_add_left,
    tangent_pair (F.m (t,p)) _ _ (hη.tangent p hp)]

theorem FirstVariation.identity {η : Space → Vec} (hw : FirstVariation L t e Q ref c B pin η)
    (hS : F.S = slab F.h) (ht : 0 < t) (H : Material F.h e ref)
    (hη : Admissible F.S (profile F t) η) :
    VariationIdentity F e (profile F t) (remainder L Q ref c B pin t) η := by
  unfold FirstVariation at hw
  refine ⟨H.test_integrable hS ht.le hη,?_⟩
  let g := Q.source (excess F ref (profile F t))
  have he : (fun p => ⟪remainder L Q ref c B pin t p,η p⟫) =ᵐ[F.μ]
      fun p => ⟪L.internalGradient B pin t p,η p⟫ - ⟪g p + c,η p⟫ := by
    filter_upwards [ae_restrict_mem F.measurable] with p hp
    rw [remainder,inner_sub_left,projected,tangent_pair (F.m (t,p)) _ _ (hη.tangent p hp)]
  obtain ⟨hi,hm⟩ := test_spaces hS hη
  have hg : Integrable (fun p => ⟪g p + c,η p⟫) F.μ := by
    simp_rw [inner_add_left]
    exact (inner_integrable (Lp.memLp g) hm).add (hi.const_inner c)
  rw [integral_congr_ae he,integral_sub (test_internal hS L ht B pin hη) hg, hw,
    add_sub_cancel_right]

theorem Weak.natural (hw : Weak L t e Q ref c B pin) (hS : F.S = slab F.h)
    (ht : 0 < t) (H : Material F.h e ref) :
    Natural F e (profile F t) (remainder L Q ref c B pin t) :=
  fun η hη => (hw η hη).identity hS ht H hη

theorem SmoothWeak.cutoffs (hw : SmoothWeak L t e Q ref c B pin) (hS : F.S = slab F.h)
    (ht : 0 < t) (H : Material F.h e ref)
    (hf : ∀ p ∈ F.S, ContDiffAt ℝ ∞ (profile F t) p) :
    CutoffRule F e (profile F t) (remainder L Q ref c B pin t) := by
  intro v _ n hη
  exact (hw _ hη (fun p hp => smooth_test v n (hf p hp))).identity hS ht H hη

theorem SmoothWeak.translation (hw : SmoothWeak L t e Q ref c B pin) (hS : F.S = slab F.h)
    (ht : 0 < t) (H : Material F.h e ref) (hd : SpatialDecay F t ref)
    (hf : ∀ p ∈ F.S, ContDiffAt ℝ ∞ (profile F t) p)
    (hQ : Q.Invariant hS) (hr : Q.Regular (excess F ref (profile F t))) :
    L.Translation (energy F e Q ref c) B pin t :=
  translation_of_cutoffs hS ht hd.toDecay (H.localData hd ht.le) hQ hr (hw.cutoffs hS ht H hf)

theorem Weak.translation (hw : Weak L t e Q ref c B pin) (hS : F.S = slab F.h)
    (ht : 0 < t) (H : Material F.h e ref) (hd : SpatialDecay F t ref) (hQ : Q.Invariant hS)
    (hr : Q.Regular (excess F ref (profile F t))) :
    L.Translation (energy F e Q ref c) B pin t :=
  Stress.translation hS ht hd.toDecay (H.localData hd ht.le) hQ hr (hw.natural hS ht H)

end MicromagneticDynamicsLaw.Stress
