-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsIncrement

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace


open Sharp

lemma primitive_ac {v : ℝ → Vec} (hv : LocallyIntegrable v volume)
    (c : Vec) (r a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => c + ∫ t in r..x, v t) a b := by
  have hi (x y : ℝ) : IntervalIntegrable v volume x y :=
    intervalIntegrable_iff.mpr
      ((hv.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hg := (hi a b).norm.absolutelyContinuousOnInterval_intervalIntegral
    (c := a) left_mem_uIcc
  refine squeeze_zero' ?_ ?_ hg
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with I _
  apply Finset.sum_le_sum
  intro i _
  rw [dist_add_left,dist_eq_norm,Real.dist_eq,
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
    intervalIntegral.integral_interval_sub_left (hi _ _).norm (hi _ _).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

lemma continuous_rep {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (ha : ∀ a b, AbsolutelyContinuousOnInterval f a b) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (ha (x-1) (x+1)).continuousOn.continuousAt
    (mem_of_superset (Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
      Icc_subset_uIcc)

lemma component_ac {f : ℝ → Vec} {a b : ℝ} (h : AbsolutelyContinuousOnInterval f a b)
    (j : Fin 3) : AbsolutelyContinuousOnInterval (fun x => f x j) a b := by
  let p : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  change AbsolutelyContinuousOnInterval (p ∘ f) a b
  exact p.lipschitzWith.comp_absolutelyContinuousOnInterval h

lemma component_deriv {f : ℝ → Vec} {x : ℝ} {v : Vec} (h : HasDerivAt f v x)
    (j : Fin 3) : HasDerivAt (fun z => f z j) (v j) x := by
  let p : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  change HasDerivAt (p ∘ f) (p v) x
  exact p.hasFDerivAt.comp_hasDerivAt x h

theorem line_of_primitive {q dx v : ℝ → Vec} {b : ℝ}
    (hv : LocallyIntegrable v volume)
    (hf : ∀ᵐ x, q x = q b + ∫ r in b..x, v r)
    (hx : ∀ᵐ x, dx x = v x)
    (hu : ∀ᵐ x, ‖q x‖ = 1) {z : ℝ → ℝ}
    (hz : ∀ᵐ x, z x = q x 2) (hc : Continuous z)
    (hl : Tendsto z atBot (𝓝 1)) (hr : Tendsto z atTop (𝓝 (-1))) :
    Nonempty (Line q dx) := by
  let f (x : ℝ) := q b + ∫ r in b..x, v r
  have ha : ∀ a c, AbsolutelyContinuousOnInterval f a c :=
    primitive_ac hv (q b) b
  have hfc := continuous_rep ha
  have hnorm : (fun x => ‖f x‖) = fun _ => 1 := by
    apply (hfc.norm.ae_eq_iff_eq (μ := volume) continuous_const).mp
    filter_upwards [hu,hf] with x h1 h2
    exact (congrArg norm h2.symm).trans h1
  let p (j : Fin 3) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  have hz' : (fun x => f x 2) = z := by
    apply (((p 2).continuous.comp hfc).ae_eq_iff_eq (μ := volume) hc).mp
    filter_upwards [hz,hf] with x h1 h2
    exact ((congrArg (fun w : Vec => w 2) h2.symm).trans h1.symm)
  refine ⟨⟨f,hf,fun x => congrFun hnorm x,?_,?_,by rwa [hz'],by rwa [hz']⟩⟩
  · intro j a c
    exact component_ac (f := f) (ha a c) j
  · filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hv,hx] with x h1 h2
    intro j
    rw [h2]
    exact component_deriv (f := f) ((h1 b).const_add (q b)) j

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}

variable {R : Noether.Reference ν} {J : Noether.TestSpace ν}

/-- Longitudinal line representatives are consequences of the first
weak derivative, the sphere constraint and the axial end traces. -/
theorem Evolution.lines (h : Evolution m R J) (hz : m.axis.z = Walker.ez) (he : m.Ends) :
    Lines m := by
  filter_upwards [h.slices,h.longitudinal,Path.on_window he,
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hs hd ht hi
  have hm : Measurable (fun z => m.q.m (t,z)) :=
    h.measurable.comp (measurable_const.prodMk measurable_id)
  have hu : ∀ᵐ z ∂Noether.cyl ν, ‖m.q.m (t,z)‖ = 1 := by
    filter_upwards [hs.2.2.1,h.sphere t ⟨hi.1.le,hi.2⟩] with z h1 h2
    rwa [h1]
  have hv : Integrable (fun z => ‖m.G t 0 z‖ ^ 2) (Noether.cyl ν) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (m.G t 0) (m.G t 0)
  filter_upwards [ht,orbit_primitive hm hs.2.2.1 hd (h.translations _),
    Path.along hs.2.2.2.1,Path.along hu,hv.prod_left_ae] with y hy hf hx hyu hyv
  obtain ⟨b,hb⟩ := hf
  obtain ⟨z,hz',hac,_,hl,hr⟩ := hy
  have hi' : MemLp (fun x => m.G t 0 (x,y)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable (m.G t 0)).comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hyv
  refine line_of_primitive (hi'.locallyIntegrable (by norm_num)) hb hx hyu ?_
    (continuous_rep hac) hl hr
  filter_upwards [hz'] with x hx'
  rw [hx',hz,real_inner_comm,axial_dot]

end MicromagneticDynamicsLaw.Limits
