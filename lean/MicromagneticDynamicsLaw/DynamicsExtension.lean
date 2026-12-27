-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsSlab

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-! ## Extending a unit texture from a closed slab -/

section

/-- Smoothly send the ambient space into an open neighborhood of a closed convex set,
fixing that set pointwise. The neighborhood need not have uniform width. -/
theorem smooth_into {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S U : Set E} (hs : IsClosed S) (hne : S.Nonempty)
    (hv : Convex ℝ S) (hu : IsOpen U) (hsub : S ⊆ U) :
    ∃ R : E → E, ContDiff ℝ 2 R ∧ EqOn R id S ∧ ∀ p, R p ∈ U := by
  obtain ⟨c,hc⟩ := hne
  let seg := fun q : E × ℝ => (1-q.2) • c + q.2 • q.1
  let V := interior {p | ∀ t ∈ Icc (0:ℝ) 1, seg (p,t) ∈ U}
  have hsV : S ⊆ V := by
    intro p hp
    have ho : IsOpen (seg ⁻¹' U) := hu.preimage (by unfold seg; fun_prop)
    have hseg : {p} ×ˢ Icc (0:ℝ) 1 ⊆ seg ⁻¹' U := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      have hx' : x = p := hx
      exact hsub (hv hc (hx' ▸ hp) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
    obtain ⟨A,B,hA,_,hpA,hB,hAB⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc ho hseg
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (hA.mem_nhds (hpA (mem_singleton p))) (fun x hx t ht => hAB ⟨hx,hB ht⟩))
  obtain ⟨f,hf,hfr,hfs,hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_interior hs hsV
  refine ⟨fun p => (1-f p) • c + f p • p, by fun_prop, ?_, ?_⟩
  · intro p hp
    simp [(hf1 p).mp hp]
  · intro p
    by_cases hp : p ∈ V
    · exact (show ∀ t ∈ Icc (0:ℝ) 1, seg (p,t) ∈ U from interior_subset hp) (f p)
        (hfr (mem_range_self _))
    · have hz : f p = 0 := by
        apply Function.notMem_support.mp
        rw [hfs]
        exact hp
      simpa [hz] using hsub hc

def cylinder (h a b : ℝ) : Set Event := Icc a b ×ˢ slab h

theorem cylinder_closed (h a b : ℝ) : IsClosed (cylinder h a b) :=
  isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ)

theorem cylinder_convex (h a b : ℝ) : Convex ℝ (cylinder h a b) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod convex_univ)

theorem cylinder_unique {h a b : ℝ} (hh : 0 < h) (hab : a < b) :
    UniqueDiffOn ℝ (cylinder h a b) :=
  (uniqueDiffOn_Icc hab).prod
    ((uniqueDiffOn_Icc (show -(h/2) < h/2 by linarith)).prod uniqueDiffOn_univ)

/-- Smoothness is local at each point of the closed cylinder. No global unit constraint or
smoothness at distant points outside the cylinder is needed. -/
structure SmoothSlab (m : Event → Spin) (h a b : ℝ) : Prop where
  thickness : 0 < h
  times : a < b
  smooth : ∀ p ∈ cylinder h a b, ContDiffAt ℝ 2 m p
  unit : ∀ p ∈ cylinder h a b, ‖m p‖ = 1

variable {m : Event → Spin} {h a b : ℝ}

def good (m : Event → Spin) : Set Event := {p | ContDiffAt ℝ 2 m p ∧ m p ≠ 0}

theorem good_open (m : Event → Spin) : IsOpen (good m) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hc,hn⟩
  exact (hc.eventually (by norm_num)).and (hc.continuousAt.eventually (isOpen_ne.mem_nhds hn))

def normalizeSpin (v : Spin) := ‖v‖⁻¹ • v

theorem SmoothSlab.subset_good (H : SmoothSlab m h a b) : cylinder h a b ⊆ good m := by
  intro p hp
  refine ⟨H.smooth p hp, norm_ne_zero_iff.mp ?_⟩
  rw [H.unit p hp]
  exact one_ne_zero

theorem texture_of_range {R : Event → Event} (hr : ContDiff ℝ 2 R)
    (hg : ∀ p, R p ∈ good m) :
    ∃ u : Texture, u.m = fun p => normalizeSpin (m (R p)) := by
  refine ⟨⟨fun p => normalizeSpin (m (R p)), ?_, ?_⟩, rfl⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    have hc := (hg p).1.comp p hr.contDiffAt
    exact ((hc.norm ℝ (hg p).2).inv (norm_ne_zero_iff.mpr (hg p).2)).smul hc
  · intro p
    simp only [normalizeSpin, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg p).2)

theorem SmoothSlab.extension (H : SmoothSlab m h a b) :
    ∃ u : Texture, EqOn u.m m (cylinder h a b) := by
  have hn : (cylinder h a b).Nonempty :=
    ⟨(a,0,0), ⟨le_rfl,H.times.le⟩, ⟨by linarith [H.thickness],by linarith [H.thickness]⟩, trivial⟩
  obtain ⟨R,hr,he,hg⟩ := smooth_into (cylinder_closed h a b) hn (cylinder_convex h a b)
    (good_open m) H.subset_good
  obtain ⟨u,hu⟩ := texture_of_range hr hg
  refine ⟨u, fun p hp => ?_⟩
  simp [hu, he hp, normalizeSpin, H.unit p hp]

theorem eqOn_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Event → E} {S : Set Event} (hs : UniqueDiffOn ℝ S)
    (hf : ∀ p ∈ S, DifferentiableAt ℝ f p) (hg : ∀ p ∈ S, DifferentiableAt ℝ g p)
    (he : EqOn f g S) (v : Event) : EqOn (D v f) (D v g) S := by
  intro p hp
  unfold D
  rw [← fderivWithin_eq_fderiv (hs _ hp) (hf _ hp),
    ← fderivWithin_eq_fderiv (hs _ hp) (hg _ hp), fderivWithin_congr' he hp]

theorem SmoothSlab.agree_D (H : SmoothSlab m h a b) {u : Texture}
    (he : EqOn u.m m (cylinder h a b)) (v : Event) :
    EqOn (D v u.m) (D v m) (cylinder h a b) :=
  eqOn_D (cylinder_unique H.thickness H.times)
    (fun p _ => u.smooth.differentiable (by norm_num) p)
    (fun p hp => (H.smooth p hp).differentiableAt (by norm_num)) he v

theorem SmoothSlab.agree_area (H : SmoothSlab m h a b) {u : Texture}
    (he : EqOn u.m m (cylinder h a b)) (v w : Event) :
    EqOn (area u.m v w) (area m v w) (cylinder h a b) := by
  intro p hp
  rw [area, area, he hp, H.agree_D he v hp, H.agree_D he w hp]

theorem smooth_area_at {p : Event} (hm : ContDiffAt ℝ 2 m p) (v w : Event) :
    ContDiffAt ℝ 1 (area m v w) p := by
  have hd (r : Event) : ContDiffAt ℝ 1 (D r m) p :=
    (hm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact contDiffAt_const.mul ((hm.of_le (by norm_num)).inner ℝ
    ((spinCross.contDiff.contDiffAt.comp p (hd v)).clm_apply (hd w)))

/-- The restriction agrees even for first derivatives of all the area components. -/
theorem SmoothSlab.agree_D_area (H : SmoothSlab m h a b) {u : Texture}
    (he : EqOn u.m m (cylinder h a b)) (r v w : Event) :
    EqOn (D r (area u.m v w)) (D r (area m v w)) (cylinder h a b) :=
  eqOn_D (cylinder_unique H.thickness H.times)
    (fun p _ => (smooth_area u.smooth v w).differentiable (by simp) p)
    (fun p hp => (smooth_area_at (H.smooth p hp) v w).differentiableAt (by simp))
    (H.agree_area he v w) r

theorem SmoothSlab.pointwise (H : SmoothSlab m h a b) {p : Event}
    (hp : p ∈ cylinder h a b) :
    D T (area m X Y) p + D X (area m Y T) p + D Y (area m T X) p = 0 := by
  obtain ⟨u,he⟩ := H.extension
  rw [← H.agree_D_area he T X Y hp, ← H.agree_D_area he X Y T hp,
    ← H.agree_D_area he Y T X hp]
  exact u.current.law _

end

/-! ## Restriction of the observables to the given domain -/

section

/-- The open and closed choices of the two thickness faces induce the same volume. -/
theorem slab_volume (h : ℝ) : volume.restrict (slab h) =
    volume.restrict (Ioo (-(h/2)) (h/2) ×ˢ (univ : Set Plane)) := by
  unfold slab layer
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Observables directly on a space-time map. -/
def number (m : Event → Spin) (μ : Measure Space) (h t : ℝ) :=
  (∫ p, area m X Y (t,p) ∂μ) / h

def dipole (m : Event → Spin) (μ : Measure Space) (t : ℝ) : Plane :=
  (∫ p, p.2.1 * area m X Y (t,p) ∂μ, ∫ p, p.2.2 * area m X Y (t,p) ∂μ)

def flux (m : Event → Spin) (μ : Measure Space) (t : ℝ) : Plane :=
  (∫ p, area m Y T (t,p) ∂μ, ∫ p, area m T X (t,p) ∂μ)

def velocity (m : Event → Spin) (μ : Measure Space) (h Q t : ℝ) : Plane :=
  (h*Q)⁻¹ • flux m μ t

def Ptop (m : Event → Spin) (μ : Measure Space) (t : ℝ) : Plane :=
  (∫ p, triple (m (t,p)) (D X m (t,p)) (D T m (t,p)) ∂μ,
   ∫ p, triple (m (t,p)) (D Y m (t,p)) (D T m (t,p)) ∂μ)

variable {m : Event → Spin} {h a b : ℝ} {u : Texture}

theorem SmoothSlab.agree_number (H : SmoothSlab m h a b) (he : EqOn u.m m (cylinder h a b))
    {S : Set Space} (hs : MeasurableSet S) (hS : S ⊆ slab h) :
    EqOn (u.current.charge (volume.restrict S) h) (number m (volume.restrict S) h) (Icc a b) := by
  intro t ht
  refine congrArg (· / h) (integral_congr_ae ?_)
  exact ae_restrict_of_forall_mem hs (fun p hp => H.agree_area he X Y ⟨ht,hS hp⟩)

theorem SmoothSlab.agree_flux (H : SmoothSlab m h a b) (he : EqOn u.m m (cylinder h a b))
    {S : Set Space} (hs : MeasurableSet S) (hS : S ⊆ slab h) :
    EqOn (u.current.flux (volume.restrict S)) (flux m (volume.restrict S)) (Icc a b) := by
  intro t ht
  have hh (v w : Event) :
      (∫ p in S, area u.m v w (t,p)) = ∫ p in S, area m v w (t,p) :=
    integral_congr_ae (ae_restrict_of_forall_mem hs fun _ hp => H.agree_area he v w ⟨ht,hS hp⟩)
  exact Prod.ext (hh Y T) (hh T X)

theorem SmoothSlab.agree_dipole (H : SmoothSlab m h a b) (he : EqOn u.m m (cylinder h a b))
    {S : Set Space} (hs : MeasurableSet S) (hS : S ⊆ slab h) :
    EqOn (u.current.dipole (volume.restrict S)) (dipole m (volume.restrict S)) (Icc a b) := by
  intro t ht
  have hh (w : Plane → ℝ) :
      (∫ p in S, w p.2 * area u.m X Y (t,p)) = ∫ p in S, w p.2 * area m X Y (t,p) :=
    integral_congr_ae (ae_restrict_of_forall_mem hs fun _ hp =>
      congrArg (_ * ·) (H.agree_area he X Y ⟨ht,hS hp⟩))
  exact Prod.ext (hh Prod.fst) (hh Prod.snd)

theorem SmoothSlab.agree_Ptop (H : SmoothSlab m h a b) (he : EqOn u.m m (cylinder h a b))
    {S : Set Space} (hs : MeasurableSet S) (hS : S ⊆ slab h) :
    EqOn (u.Ptop (volume.restrict S)) (Ptop m (volume.restrict S)) (Icc a b) := by
  intro t ht
  have hh (v : Event) : (∫ p in S, u.pontryagin v (t,p)) =
      ∫ p in S, triple (m (t,p)) (D v m (t,p)) (D T m (t,p)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs] with p hp
    have hpt : (t,p) ∈ cylinder h a b := ⟨ht,hS hp⟩
    rw [Texture.pontryagin, he hpt, H.agree_D he v hpt, H.agree_D he T hpt]
  exact Prod.ext (hh X) (hh Y)

theorem SmoothSlab.guiding (H : SmoothSlab m h a b)
    {S : Set Space} (hs : MeasurableSet S) (hS : S ⊆ slab h)
    {Q t : ℝ} (hQ : Q ≠ 0) (ht : t ∈ Icc a b) :
    let v := velocity m (volume.restrict S) h Q t
    Ptop m (volume.restrict S) t = (4*Real.pi*Q*h) • (-v.2,v.1) := by
  obtain ⟨u,he⟩ := H.extension
  dsimp only [velocity]
  rw [← H.agree_Ptop he hs hS ht, ← H.agree_flux he hs hS ht]
  exact u.guiding_law _ H.thickness hQ t

theorem Motion.congr {M V N W : ℝ → ℝ} (H : Motion M V a b)
    (hM : EqOn M N (Icc a b)) (hV : EqOn V W (Icc a b)) : Motion N W a b where
  order := H.order
  integrable := H.integrable.congr (hV.mono (by rw [uIoc_of_le H.order]; exact Ioc_subset_Icc_self))
  increment s t ha hst hb := by
    rw [← hM (show t ∈ Icc a b from ⟨ha.trans hst,hb⟩),
      ← hM (show s ∈ Icc a b from ⟨ha,hst.trans hb⟩), H.increment s t ha hst hb]
    exact intervalIntegral.integral_congr (hV.mono (by
      rw [uIcc_of_le hst]; exact Icc_subset_Icc ha hb))

theorem PlaneMotion.congr {M V N W : ℝ → Plane} (H : PlaneMotion M V a b)
    (hM : EqOn M N (Icc a b)) (hV : EqOn V W (Icc a b)) : PlaneMotion N W a b where
  x := H.x.congr (fun _ ht => congrArg Prod.fst (hM ht)) (fun _ ht => congrArg Prod.fst (hV ht))
  y := H.y.congr (fun _ ht => congrArg Prod.snd (hM ht)) (fun _ ht => congrArg Prod.snd (hV ht))

theorem slab_measurable (h : ℝ) : MeasurableSet (slab h) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem SmoothSlab.transfer (H : SmoothSlab m h a b) (he : EqOn u.m m (cylinder h a b))
    (A : FiniteEnergy m h a b) : SlabData u h a b := by
  have h1 (v : Event) : D v m =ᵐ[window h a b] D v u.m := by
    rw [window, Measure.prod_restrict]
    exact (H.agree_D he v).symm.aeEq_restrict (cylinder_closed h a b).measurableSet
  have h2 (v : Event) (t : ℝ) (ht : t ∈ Icc a b) :
      (fun p => D v m (t,p)) =ᵐ[volume.restrict (slab h)] fun p => D v u.m (t,p) :=
    ae_restrict_of_forall_mem (slab_measurable h) (fun p hp => (H.agree_D he v ⟨ht,hp⟩).symm)
  refine ⟨A.order, (A.dx.ae_eq (h1 X)), (A.dy.ae_eq (h1 Y)), (A.dt.ae_eq (h1 T)),
    (fun t ht => (A.sliceX t ht).ae_eq (h2 X t ht)),
    (fun t ht => (A.sliceY t ht).ae_eq (h2 Y t ht)), ?_⟩
  intro t ht
  apply (A.first t ht).congr
  filter_upwards [ae_restrict_mem (slab_measurable h)] with p hp
  rw [H.agree_area he X Y (show (t,p) ∈ cylinder h a b from ⟨ht,hp⟩)]

theorem SmoothSlab.transport (H : SmoothSlab m h a b) (A : FiniteEnergy m h a b) :
    PlaneMotion (dipole m (volume.restrict (slab h))) (flux m (volume.restrict (slab h))) a b := by
  obtain ⟨u,he⟩ := H.extension
  exact (H.transfer he A).transport.congr
    (H.agree_dipole he (slab_measurable h) Subset.rfl)
    (H.agree_flux he (slab_measurable h) Subset.rfl)

theorem SmoothSlab.conserved (H : SmoothSlab m h a b) (A : FiniteEnergy m h a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    number m (volume.restrict (slab h)) h t = number m (volume.restrict (slab h)) h a := by
  obtain ⟨u,he⟩ := H.extension
  have hn := H.agree_number he (slab_measurable h) Subset.rfl
  rw [← hn ht, ← hn (left_mem_Icc.mpr H.times.le)]
  exact (H.transfer he A).conserved ht

end

/-! ## Existence of the instantaneous integrals -/

section

/-- Finiteness of the integrals that occur in the instantaneous identities. -/
structure SliceIntegrable (m : Event → Spin) (μ : Measure Space) (t : ℝ) : Prop where
  areas : ∀ v ∈ ({X,Y,T} : Set Event), ∀ w ∈ ({X,Y,T} : Set Event),
    Integrable (fun p => area m v w (t,p)) μ
  first : Integrable (fun p : Space => radial p.2 * |area m X Y (t,p)|) μ

variable {m : Event → Spin} {μ : Measure Space} {a b t h : ℝ}

theorem SmoothSlab.slice_integrable (H : SmoothSlab m h a b) (A : FiniteEnergy m h a b)
    (ht : t ∈ Icc a b) (hT : MemLp (fun p => D T m (t,p)) 2 (volume.restrict (slab h))) :
    SliceIntegrable m (volume.restrict (slab h)) t := by
  obtain ⟨u,he⟩ := H.extension
  have hl (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) :
      MemLp (fun p => D v u.m (t,p)) 2 (volume.restrict (slab h)) := by
    apply (memLp_congr_ae (f := fun p => D v m (t,p)) (g := fun p => D v u.m (t,p))
      (μ := volume.restrict (slab h)) (ae_restrict_of_forall_mem (slab_measurable h)
        (fun p hp => (H.agree_D he v ⟨ht,hp⟩).symm))).mp
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact A.sliceX _ ht
    · exact A.sliceY _ ht
    · exact hT
  refine ⟨?_, A.first _ ht⟩
  intro v hv w hw
  have hi := u.area_integrable (ρ := fun p => (t,p)) (by fun_prop) (hl v hv) (hl w hw)
  exact hi.congr (ae_restrict_of_forall_mem (slab_measurable h)
    (fun p hp => H.agree_area he v w ⟨ht,hp⟩))

theorem SmoothSlab.cell_integrable (H : SmoothSlab m h a b) (B : Box) (ht : t ∈ Icc a b) :
    SliceIntegrable m (volume.restrict (B.cell h)) t := by
  have hd (v w : Event) : ContinuousOn (fun p => area m v w (t,p)) (B.cell h) := by
    intro p hp
    have hpt : (t,p) ∈ cylinder h a b := ⟨ht,hp.1,mem_univ _⟩
    exact ((smooth_area_at (H.smooth _ hpt) v w).continuousAt.comp
      (show ContinuousAt (fun p => (t,p)) p by fun_prop)).continuousWithinAt
  refine ⟨fun v _ w _ => (hd v w).integrableOn_compact (B.compact h), ?_⟩
  have hc : Continuous (fun p : Space => radial p.2) := by unfold radial; fun_prop
  exact (hc.continuousOn.mul (hd X Y).abs).integrableOn_compact (B.compact h)

namespace SliceIntegrable

theorem triple_integrable (H : SliceIntegrable m μ t) {v : Event}
    (hv : v ∈ ({X,Y,T} : Set Event)) :
    Integrable (fun p => triple (m (t,p)) (D v m (t,p)) (D T m (t,p))) μ := by
  have hi := H.areas v hv T (by simp)
  apply (hi.const_mul (4*Real.pi)).congr
  filter_upwards with p
  rw [area, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem flux_vector (H : SliceIntegrable m μ t) :
    Integrable (fun p => (area m Y T (t,p),area m T X (t,p))) μ ∧
    flux m μ t = ∫ p, (area m Y T (t,p),area m T X (t,p)) ∂μ := by
  have hx := H.areas Y (by simp) T (by simp)
  have hy := H.areas T (by simp) X (by simp)
  exact ⟨hx.prodMk hy, (integral_pair hx hy).symm⟩

theorem Ptop_vector (H : SliceIntegrable m μ t) :
    let F := fun p => (triple (m (t,p)) (D X m (t,p)) (D T m (t,p)),
      triple (m (t,p)) (D Y m (t,p)) (D T m (t,p)))
    Integrable F μ ∧ Ptop m μ t = ∫ p, F p ∂μ := by
  have hx := H.triple_integrable (v := X) (by simp)
  have hy := H.triple_integrable (v := Y) (by simp)
  exact ⟨hx.prodMk hy, (integral_pair hx hy).symm⟩

theorem dipole_vector (H : SliceIntegrable m μ t) :
    Integrable (fun p : Space => area m X Y (t,p) • p.2) μ ∧
    dipole m μ t = ∫ p : Space, area m X Y (t,p) • p.2 ∂μ := by
  have hm := (H.areas X (by simp) Y (by simp)).aestronglyMeasurable
  have hi : Integrable (fun p : Space => area m X Y (t,p) • p.2) μ := by
    refine H.first.mono' (hm.smul measurable_snd.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (max_norm_le_radial _) (abs_nonneg _)
  refine ⟨hi, Prod.ext ?_ ?_⟩
  · rw [fst_integral hi]
    apply integral_congr_ae
    filter_upwards with p using mul_comm _ _
  · rw [snd_integral hi]
    apply integral_congr_ae
    filter_upwards with p using mul_comm _ _

end SliceIntegrable

end

end MicromagneticDynamicsLaw.Dynamics
