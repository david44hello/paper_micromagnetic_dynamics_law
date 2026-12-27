-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridgeHall

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-- A planar displacement, with the thickness coordinate fixed. -/
def move (a : Dynamics.Plane) : Space ≃ᵐ Space :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight a)

@[simp] theorem move_apply (a : Dynamics.Plane) (p : Space) :
    move a p = (p.1, p.2 + a) := rfl

variable {F : Film} (hS : F.S = slab F.h)

theorem move_mem {p : Space} (hp : p ∈ slab F.h) (a : Dynamics.Plane) :
    move a p ∈ slab F.h := ⟨hp.1,mem_univ _⟩

theorem measure_eq (h : F.S = slab F.h) :
    F.μ = (volume.restrict (layer F.h)).prod (volume : Measure Dynamics.Plane) := by
  rw [Film.μ, h, slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

include hS in
theorem move_mp (a : Dynamics.Plane) : MeasurePreserving (move a) F.μ F.μ := by
  rw [measure_eq hS]
  exact (MeasurePreserving.id _).prod (measurePreserving_add_right (volume : Measure Dynamics.Plane) a)

/-- Translation of physical L² fields on the whole slab. -/
def pull (a : Dynamics.Plane) : Field F.μ →ₗᵢ[ℝ] Field F.μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (move_mp hS a)

theorem pull_ae (a : Dynamics.Plane) (u : Field F.μ) :
    ∀ᵐ p ∂F.μ, pull hS a u p = u (move a p) :=
  Lp.coeFn_compMeasurePreserving u (move_mp hS a)

theorem pull_rep (a : Dynamics.Plane) {u : Field F.μ} {f : Space → Vec}
    (hu : ∀ᵐ p ∂F.μ, u p = f p) :
    ∀ᵐ p ∂F.μ, pull hS a u p = f (move a p) := by
  filter_upwards [pull_ae hS a u,(move_mp hS a).quasiMeasurePreserving.ae hu]
    with p hp he using hp.trans he

@[simp] theorem pull_zero (u : Field F.μ) : pull hS 0 u = u := by
  apply Lp.ext
  filter_upwards [pull_ae hS 0 u] with p hp
  simpa using hp

theorem pull_continuous (v : Dynamics.Plane) (u : Field F.μ) :
    Continuous (fun s : ℝ => pull hS (s • v) u) := by
  let f (s : ℝ) : C(Space,Space) := ⟨fun p => (p.1,p.2 + s • v),by fun_prop⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ℝ × Space => (q.2.1,q.2.2 + q.1 • v))
    fun_prop
  have hm (s : ℝ) : MeasurePreserving (f s) F.μ F.μ := move_mp hS _
  exact (continuous_const (y := u)).compMeasurePreservingLp hf hm (by simp)

theorem inner_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Vec} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun p => ⟪u p,v p⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with p hp hq
  rw [hp,hq]

/-- Joint square integrability of the actual translates on bounded parameter intervals. -/
theorem orbit_square (h : F.S = slab F.h) (v : Dynamics.Plane)
    {g : Space → Vec} (hg : MemLp g 2 F.μ) (hc : ContinuousOn g F.S) (a b : ℝ) :
    MemLp (fun q : ℝ × Space => g (move (q.1 • v) q.2)) 2
      ((volume.restrict (uIoc a b)).prod F.μ) := by
  let G (q : ℝ × Space) := g (move (q.1 • v) q.2)
  have hm : AEStronglyMeasurable G ((volume.restrict (uIoc a b)).prod F.μ) := by
    rw [Film.μ,Measure.prod_restrict]
    have hc' : ContinuousOn G (uIoc a b ×ˢ F.S) := by
      refine hc.comp (f := fun q : ℝ × Space => (q.2.1,q.2.2 + q.1 • v)) ?_ ?_
      · fun_prop
      · intro q hq
        rw [h]
        exact move_mem (F.sub hq.2) _
    exact hc'.aestronglyMeasurable (measurableSet_uIoc.prod F.measurable)
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := by unfold uIoc; infer_instance
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine ⟨Eventually.of_forall fun s =>
    ((move_mp h (s • v)).integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  apply (integrable_const (∫ p, ‖g p‖ ^ 2 ∂F.μ)).congr
  filter_upwards with s
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm, G] using
    ((move_mp h (s • v)).integral_comp' (fun p => ‖g p‖ ^ 2)).symm

/-- The fundamental theorem of calculus promoted from the spatial lines to L².
Joint integrability is proved by pairing with an arbitrary fixed L² field. -/
theorem orbit_increment (v : Dynamics.Plane) {f g : Space → Vec} {u w : Field F.μ}
    (hu : ∀ᵐ p ∂F.μ, u p = f p) (hw : ∀ᵐ p ∂F.μ, w p = g p)
    (hc : ContinuousOn g F.S)
    (hd : ∀ p ∈ F.S, ∀ s : ℝ, HasDerivAt (fun r => f (move (r • v) p))
      (g (move (s • v) p)) s) (a : ℝ) :
    (∫ s in (0:ℝ)..a, pull hS (s • v) w) = pull hS (a • v) u - u := by
  apply ext_inner_left ℝ
  intro z
  let G (s : ℝ) (p : Space) := g (move (s • v) p)
  have : IsFiniteMeasure (volume.restrict (uIoc 0 a)) := by unfold uIoc; infer_instance
  have hi : Integrable (Function.uncurry (fun s p => ⟪z p, G s p⟫))
      ((volume.restrict (uIoc 0 a)).prod F.μ) :=
    inner_integrable ((Lp.memLp z).comp_snd _)
      (orbit_square hS v ((Lp.memLp w).ae_eq hw) hc 0 a)
  have eq (s : ℝ) : (innerSL ℝ z) (pull hS (s • v) w) = ∫ p, ⟪z p,G s p⟫ ∂F.μ := by
    change ⟪z,pull hS (s • v) w⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pull_rep hS (s • v) hw] with p hp
    rw [hp]
  change (innerSL ℝ z) _ = _
  rw [← (innerSL ℝ z).intervalIntegral_comp_comm ((pull_continuous hS v w).intervalIntegrable 0 a),
    L2.inner_def]
  simp_rw [eq]
  rw [intervalIntegral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem F.measurable, Lp.coeFn_sub (pull hS (a • v) u) u,
    pull_rep hS (a • v) hu,hu] with p hp hs ha he
  rw [hs,Pi.sub_apply,ha,he,inner_sub_right]
  have hcp : Continuous (fun s : ℝ => G s p) := by
    refine hc.comp_continuous (f := fun s : ℝ => (p.1,p.2 + s • v)) (by fun_prop) ?_
    intro s
    rw [hS]
    exact move_mem (F.sub hp) _
  have hdp (s : ℝ) : HasDerivAt (fun r : ℝ => ⟪z p,f (move (r • v) p)⟫) ⟪z p,G s p⟫ s :=
    (innerSL ℝ (z p)).hasFDerivAt.comp_hasDerivAt s (hd p hp s)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun s _ => hdp s) ((continuous_const.inner hcp).intervalIntegrable 0 a)

/-- Strong differentiation of a planar orbit requires only the derivative in
the direction being tested. -/
theorem orbit_derivative (v : Dynamics.Plane) {f g : Space → Vec} {u w : Field F.μ}
    (hu : ∀ᵐ p ∂F.μ, u p = f p) (hw : ∀ᵐ p ∂F.μ, w p = g p)
    (hc : ContinuousOn g F.S)
    (hd : ∀ p ∈ F.S, ∀ s : ℝ, HasDerivAt (fun r => f (move (r • v) p))
      (g (move (s • v) p)) s) :
    HasDerivAt (fun r : ℝ => pull hS (r • v) u) w 0 := by
  have hv := pull_continuous hS v w
  have h := (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 0)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).add_const u
  simpa only [orbit_increment hS v hu hw hc hd,sub_add_cancel,zero_smul,pull_zero] using h

def profile (F : Film) (t : ℝ) (p : Space) : Vec := F.m (t,p)
def deviation (F : Film) (t : ℝ) (ref : Vec) (p : Space) := F.m (t,p) - ref

theorem move_shift (m : Event → Vec) (t : ℝ) (v : Dynamics.Plane) (r : ℝ) (p : Space) :
    shift m t v r p = m (t,move (r • v) p) := by
  obtain ⟨z,x⟩ := p
  simp [shift,axis,Prod.mk_add_mk,Prod.smul_mk]

theorem axis_mem {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    axis v ∈ ({X,Y,T} : Set Event) := by
  rcases (show v = ex ∨ v = ey by simpa using hv) with rfl | rfl
  · exact Set.mem_insert X _
  · exact Set.mem_insert_of_mem X (Set.mem_insert Y _)

theorem partial_ae {t : ℝ} (ht : 0 ≤ t) {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    ∀ᵐ p ∂F.μ, F.field t v hv p = partialField F.m t v p := by
  simpa only [partialField,clock_eq ht] using F.coe t v hv

/-- Applied to the film, the derivative of the translated L² deviation is the
actual space-time partial, viewed as an L² field. -/
theorem deviation_derivative {t : ℝ} (ht : 0 ≤ t) {ref : Vec}
    (hm : MemLp (deviation F t ref) 2 F.μ)
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    HasDerivAt (fun r : ℝ => pull hS (r • v) (hm.toLp _)) (F.field t (axis v) (axis_mem hv)) 0 := by
  apply orbit_derivative hS v hm.coeFn_toLp (partial_ae ht (axis_mem hv))
  · intro p hp
    exact ((continuous_partial (F.regular ht (F.sub hp)) _).comp
      (show ContinuousAt (fun q => (t,q)) p by fun_prop)).continuousWithinAt
  intro p hp s
  let l (r : ℝ) := (t,p) + r • axis v
  have hl : HasDerivAt l (axis v) s := by
    simpa [l] using (((hasDerivAt_id' s).smul_const (axis v)).const_add (t,p))
  have he (r : ℝ) : l r = (t,move (r • v) p) := by
    simp [l,axis,Prod.mk_add_mk,Prod.smul_mk]
    exact Prod.ext (add_zero _) rfl
  have hf : DifferentiableAt ℝ F.m (l s) := by
    rw [he]
    exact (F.regular ht (move_mem (F.sub hp) _)).differentiableAt (by norm_num)
  have hd := (hf.hasFDerivAt.comp_hasDerivAt s hl).sub_const ref
  simpa only [Function.comp_def,he,deviation,partialField,D] using hd

end MicromagneticDynamicsLaw.Stress
