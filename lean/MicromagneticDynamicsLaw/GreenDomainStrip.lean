-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMISurface

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.GreenDomain

open MeasureTheory Filter Set DMI
open scoped Topology RealInnerProductSpace

/-- On the unit sphere the axial trace alone forces both transverse components
to vanish at either pole. No choice of limiting azimuth is required. -/
theorem pole_product {f : ℝ → Vec} {l : Filter ℝ} {c : ℝ}
    (hu : ∀ x, ‖f x‖ = 1) (hc : c ^ 2 = 1)
    (hz : Tendsto (fun x => f x 2) l (𝓝 c)) (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    Tendsto (fun x => f x 2 * f x j) l (𝓝 0) := by
  have hlim : Tendsto (fun x => Real.sqrt (1 - f x 2 ^ 2)) l (𝓝 0) := by
    simpa [hc] using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hz.pow 2)).sqrt
  have ht : Tendsto (fun x => f x j) l (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) hlim
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h := real_inner_self_eq_norm_sq (f x)
    rw [DMI.dot, hu] at h
    rcases hj with rfl | rfl
    · nlinarith [sq_nonneg (f x 1)]
    · nlinarith [sq_nonneg (f x 0)]
  simpa using hz.mul ht

/-- The longitudinal representative is continuous on each line. This upgrades
the volume-a.e. sphere constraint to a pointwise one on almost every line. -/
theorem unit_line {f : ℝ → Vec}
    (ha : ∀ k a b, AbsolutelyContinuousOnInterval (fun x => f x k) a b)
    (hu : ∀ᵐ x, ‖f x‖ = 1) : ∀ x, ‖f x‖ = 1 := by
  have hf : Continuous f := by
    suffices h : Continuous (fun x => WithLp.ofLp (f x)) from
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h
    refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun x => ?_
    exact (ha k (x-1) (x+1)).continuousOn.continuousAt
      (mem_of_superset (Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
        Icc_subset_uIcc)
  exact congrFun ((hf.norm.ae_eq_iff_eq (μ := volume) continuous_const).mp hu)

section Strip
open DMI.Strip

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
  {a b : ℝ} {m : (Z × ℝ) × ℝ → Vec} {g : (Z × ℝ) × ℝ → Grad}

/-- The line representative has only axial end data. The derivative is the
x-column of the spatial gradient. This does not impose lateral periodicity. -/
def OrientedLines (ν : Measure Z) (a b : ℝ) (m : (Z × ℝ) × ℝ → Vec)
    (g : (Z × ℝ) × ℝ → Grad) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioc a b), ∀ᵐ z ∂ν,
    (∀ k l r, AbsolutelyContinuousOnInterval (fun x => m ((z,x),y) k) l r) ∧
    (∀ k, ∀ᵐ x, deriv (fun t => m ((z,t),y) k) x = g ((z,x),y) 0 k) ∧
    Tendsto (fun x => m ((z,x),y) 2) atBot (𝓝 1) ∧
    Tendsto (fun x => m ((z,x),y) 2) atTop (𝓝 (-1))

theorem longitudinal_of_oriented (hu : ∀ᵐ p ∂vol ν a b, ‖m p‖ = 1)
    (hx : OrientedLines ν a b m g) : Longitudinal ν a b m g := by
  have hu' : ∀ᵐ y ∂volume.restrict (Ioc a b), ∀ᵐ p ∂ν.prod volume, ‖m (p,y)‖ = 1 := by
    refine Measure.ae_ae_of_ae_prod (p := fun w : ℝ × (Z × ℝ) => ‖m w.swap‖ = 1) ?_
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu
  filter_upwards [hx, hu'] with y hy hyu
  filter_upwards [hy, Measure.ae_ae_of_ae_prod hyu] with z hz hzu
  have hline := unit_line (f := fun x => m ((z,x),y)) hz.1 hzu
  refine ⟨hz.1, hz.2.1, fun j hj => ?_⟩
  exact ⟨pole_product hline (by norm_num) hz.2.2.1 j hj,
    pole_product hline (by norm_num) hz.2.2.2 j hj⟩

/-- Theorem 1.2(d), strip calculation for oriented walls. The two *differences*
of lateral products are integrable. Edge-canted backgrounds are not covered. -/
theorem strip_of_oriented (hab : a ≤ b) (hm : AEStronglyMeasurable m (vol ν a b))
    (hu : ∀ᵐ p ∂vol ν a b, ‖m p‖ = 1)
    (hg : ∀ i, Integrable (fun p => g p i) (vol ν a b))
    (hx : OrientedLines ν a b m g) (hy : Lateral ν a b m g) (Di Db : ℝ) :
    (∀ j, Integrable (edge m a b j) (ν.prod volume)) ∧
    HasDerivAt (energy (vol ν a b) Di Db m g)
      (-2 * Di * (∫ p, across (m p) (g p) ∂vol ν a b) +
        Di * (∫ p, edge m a b 0 p ∂ν.prod volume) +
       (-2 * Db * (∫ p, along (m p) (g p) ∂vol ν a b) +
        Db * (∫ p, edge m a b 1 p ∂ν.prod volume))) 0 := by
  have hp := products_of_unit hm hu hg
  exact ⟨fun j => (face_y hab hp hy j).1,
    strip_deriv hab hp (longitudinal_of_oriented hu hx) hy Di Db⟩

end Strip

/-- A locally absolutely continuous line with integrable derivative has
limits at both ends. An L¹ difference from a reference with known limits
identifies them even if only the derivative of the line is controlled. -/
theorem line_endpoints {f d r : ℝ → ℝ} {a b : ℝ}
    (ha : ∀ l s, AbsolutelyContinuousOnInterval f l s)
    (hd : ∀ᵐ x, deriv f x = d x) (hi : Integrable d)
    (he : Integrable (fun x => f x - r x))
    (hl : Tendsto r atBot (𝓝 a)) (hr : Tendsto r atTop (𝓝 b)) :
    Tendsto f atBot (𝓝 a) ∧ Tendsto f atTop (𝓝 b) := by
  have hft (l s : ℝ) : (∫ x in l..s, d x) = f s - f l := by
    rw [← (ha l s).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx _
    exact hx.symm
  have hbot : Tendsto f atBot (𝓝 (f 0 - ∫ x in Iic (0 : ℝ), d x)) := by
    refine ((intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn tendsto_id).const_sub
      (f 0)).congr' ?_
    filter_upwards with x
    simp [hft]
  have htop : Tendsto f atTop (𝓝 ((∫ x in Ioi (0 : ℝ), d x) + f 0)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id).add_const
      (f 0)).congr' ?_
    filter_upwards with x
    simp [hft]
  constructor
  · have hz := IntegrableAtFilter.eq_zero_of_tendsto
      (show IntegrableAtFilter (fun x => f x - r x) atBot volume from
        ⟨univ, univ_mem, he.integrableOn⟩) (by
          intro s hs
          obtain ⟨c,hc⟩ := mem_atBot_sets.mp hs
          rw [← top_le_iff, ← Real.volume_Iic (a := c)]
          exact measure_mono hc) (hbot.sub hl)
    rwa [sub_eq_zero.mp hz] at hbot
  · have hz := IntegrableAtFilter.eq_zero_of_tendsto
      (show IntegrableAtFilter (fun x => f x - r x) atTop volume from
        ⟨univ, univ_mem, he.integrableOn⟩) (by
          intro s hs
          obtain ⟨c,hc⟩ := mem_atTop_sets.mp hs
          rw [← top_le_iff, ← Real.volume_Ici (a := c)]
          exact measure_mono hc) (htop.sub hr)
    rwa [sub_eq_zero.mp hz] at htop

section StripTails
open DMI.Strip

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
  {a b : ℝ} {m : (Z × ℝ) × ℝ → Vec} {g : (Z × ℝ) × ℝ → Grad}

/-- Longitudinal regularity of the representative, without any end data. -/
def Lines (ν : Measure Z) (a b : ℝ) (m : (Z × ℝ) × ℝ → Vec)
    (g : (Z × ℝ) × ℝ → Grad) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioc a b), ∀ᵐ z ∂ν,
    (∀ k l r, AbsolutelyContinuousOnInterval (fun x => m ((z,x),y) k) l r) ∧
    (∀ k, ∀ᵐ x, deriv (fun t => m ((z,t),y) k) x = g ((z,x),y) 0 k)

/-- Fubini transfers the L¹ tail and the x derivative to almost every
longitudinal line. Only the axial excess is needed for orientation. -/
theorem oriented_of_excess {r : ℝ → Vec}
    (hl : Tendsto (fun x => r x 2) atBot (𝓝 1))
    (hr : Tendsto (fun x => r x 2) atTop (𝓝 (-1)))
    (he : Integrable (fun p => m p - r p.1.2) (vol ν a b))
    (hg : Integrable (fun p => g p 0) (vol ν a b))
    (hx : Lines ν a b m g) : OrientedLines ν a b m g := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  filter_upwards [hx, he.prod_left_ae, hg.prod_left_ae] with y hy hey hgy
  filter_upwards [hy, hey.prod_right_ae, hgy.prod_right_ae] with z hz hez hgz
  refine ⟨hz.1, hz.2, ?_⟩
  exact line_endpoints (f := fun x => m ((z,x),y) 2) (d := fun x => g ((z,x),y) 0 2)
    (r := fun x => r x 2) (hz.1 2) (hz.2 2)
    (P.integrable_comp hgz) (P.integrable_comp hez) hl hr

/-- Strip derivative from the wall tail class and ACL representatives.
The lateral products occur as integrable differences with outward signs. -/
theorem strip_of_excess {r : ℝ → Vec} (hab : a ≤ b)
    (hl : Tendsto (fun x => r x 2) atBot (𝓝 1))
    (hr : Tendsto (fun x => r x 2) atTop (𝓝 (-1)))
    (he : Integrable (fun p => m p - r p.1.2) (vol ν a b))
    (hm : AEStronglyMeasurable m (vol ν a b))
    (hu : ∀ᵐ p ∂vol ν a b, ‖m p‖ = 1)
    (hg : ∀ i, Integrable (fun p => g p i) (vol ν a b))
    (hx : Lines ν a b m g) (hy : Lateral ν a b m g) (Di Db : ℝ) :
    (∀ j, Integrable (edge m a b j) (ν.prod volume)) ∧
    HasDerivAt (energy (vol ν a b) Di Db m g)
      (-2 * Di * (∫ p, across (m p) (g p) ∂vol ν a b) +
        Di * (∫ p, edge m a b 0 p ∂ν.prod volume) +
       (-2 * Db * (∫ p, along (m p) (g p) ∂vol ν a b) +
        Db * (∫ p, edge m a b 1 p ∂ν.prod volume))) 0 :=
  strip_of_oriented hab hm hu hg (oriented_of_excess hl hr he (hg 0) hx) hy Di Db

end StripTails

section SeparateFaces

open DMI.Strip

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
  {a b : ℝ} {m : (Z × ℝ) × ℝ → Vec} {g : (Z × ℝ) × ℝ → Grad}

/-- Scalar product trace before multiplication by the outward normal sign. -/
def plane (m : (Z × ℝ) × ℝ → Vec) (y : ℝ) (j : Fin 3) (p : Z × ℝ) : ℝ :=
  m (p,y) 2 * m (p,y) j

theorem substrip_edge {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hp : Products (vol ν a b) m g) (hy : Lateral ν a b m g) (j : Fin 3) :
    Integrable (edge m c d j) (ν.prod volume) := by
  have hab := hac.trans (hcd.trans hdb)
  have hm : vol ν c d ≤ vol ν a b :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc hac hdb) le_rfl)
  have hp' : Products (vol ν c d) m g := fun i l k => (hp i l k).mono_measure hm
  have hy' : Lateral ν c d m g := by
    filter_upwards [hy] with p h
    refine ⟨fun k => (h.1 k).mono ?_, fun k => ?_⟩
    · rw [uIcc_of_le hcd, uIcc_of_le hab]
      exact Icc_subset_Icc hac hdb
    · have hsub : uIoc c d ⊆ uIoc a b := by
        rw [uIoc_of_le hcd, uIoc_of_le hab]
        exact Ioc_subset_Ioc hac hdb
      filter_upwards [h.2 k] with y hd hx
      exact hd (hsub hx)
  exact (face_y hcd hp' hy' j).1

/-- For positive width and an L¹ volume product, Fubini gives an integrable
interior slice. Integrating the derivative on the two substrips gives L¹
on each of the two faces, without assuming measurability there. -/
theorem planes_integrable (hab : a < b) (hp : Products (vol ν a b) m g)
    (hy : Lateral ν a b m g) (j : Fin 3)
    (hi : Integrable (fun p => m p 2 * m p j) (vol ν a b)) :
    Integrable (plane m a j) (ν.prod volume) ∧ Integrable (plane m b j) (ν.prod volume) := by
  let _ : NeZero ((volume : Measure ℝ).restrict (Ioc a b)) :=
    ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ioc, hab]⟩
  obtain ⟨c,hc,hci⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioc).and hi.prod_left_ae).exists
  have hca := substrip_edge le_rfl hc.1.le hc.2 hp hy j
  have hcb := substrip_edge hc.1.le hc.2 le_rfl hp hy j
  constructor
  · refine (hci.sub hca).congr (Eventually.of_forall fun p => ?_)
    simp [plane, edge]
  · refine (hcb.add hci).congr (Eventually.of_forall fun p => ?_)
    simp [plane, edge]

/-- Lateral integral with the two outward signs. -/
def lateralIntegral (ν : Measure Z) (m : (Z × ℝ) × ℝ → Vec) (a b : ℝ) (j : Fin 3) :=
  (∫ p, plane m b j p ∂ν.prod volume) - (∫ p, plane m a j p ∂ν.prod volume)

/-- The two faces are separately integrable for finite depth and a reference
with transverse components in L¹. The strict width assumption is used to
obtain a slice from the volume data. -/
theorem strip_faces_of_excess [IsFiniteMeasure ν] {r : ℝ → Vec} (hab : a < b)
    (hl : Tendsto (fun x => r x 2) atBot (𝓝 1))
    (hr : Tendsto (fun x => r x 2) atTop (𝓝 (-1)))
    (hrt : ∀ j, j = 0 ∨ j = 1 → Integrable (fun x => r x j))
    (he : Integrable (fun p => m p - r p.1.2) (vol ν a b))
    (hm : AEStronglyMeasurable m (vol ν a b))
    (hu : ∀ᵐ p ∂vol ν a b, ‖m p‖ = 1)
    (hg : ∀ i, Integrable (fun p => g p i) (vol ν a b))
    (hx : Lines ν a b m g) (hy : Lateral ν a b m g) (Di Db : ℝ) :
    (∀ j, j = 0 ∨ j = 1 →
      Integrable (plane m a j) (ν.prod volume) ∧ Integrable (plane m b j) (ν.prod volume)) ∧
    HasDerivAt (energy (vol ν a b) Di Db m g)
      (-2 * Di * (∫ p, across (m p) (g p) ∂vol ν a b) +
        Di * lateralIntegral ν m a b 0 +
       (-2 * Db * (∫ p, along (m p) (g p) ∂vol ν a b) +
        Db * lateralIntegral ν m a b 1)) 0 := by
  have hp := products_of_unit hm hu hg
  have hi (j : Fin 3) (hj : j = 0 ∨ j = 1) :
      Integrable (plane m a j) (ν.prod volume) ∧ Integrable (plane m b j) (ν.prod volume) := by
    have ht : Integrable (fun p => r p.1.2 j) (vol ν a b) :=
      ((hrt j hj).comp_snd ν).comp_fst _
    have hd : Integrable (fun p => m p j - r p.1.2 j) (vol ν a b) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp he
    have hj' : Integrable (fun p => m p j) (vol ν a b) := by
      simpa only [sub_add_cancel] using hd.fun_add ht
    apply planes_integrable hab hp hy
    refine hj'.bdd_mul (c := 1) (hm.eval_piLp 2) ?_
    filter_upwards [hu] with p h
    exact (PiLp.norm_apply_le (m p) 2).trans_eq h
  have heq (j : Fin 3) (hj : j = 0 ∨ j = 1) :
      (∫ p, edge m a b j p ∂ν.prod volume) = lateralIntegral ν m a b j :=
    integral_sub (hi j hj).2 (hi j hj).1
  refine ⟨hi, (strip_of_excess hab.le hl hr he hm hu hg hx hy Di Db).2.congr_deriv ?_⟩
  rw [heq 0 (.inl rfl), heq 1 (.inr rfl)]

end SeparateFaces

end MicromagneticDynamicsLaw.GreenDomain
