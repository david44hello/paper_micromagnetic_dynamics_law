-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsLocal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-! ## Spatial integration and differentiation under the integral -/

section

/-- Closed thickness interval. Changing the faces to open endpoints has no effect on volume. -/
def layer (h : ℝ) := Icc (-(h/2)) (h/2)
def slab (h : ℝ) : Set Space := layer h ×ˢ (univ : Set Plane)

structure Box where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hx : a ≤ b
  hy : c ≤ d

def Box.base (B : Box) := Icc B.a B.b ×ˢ Icc B.c B.d
def Box.cell (B : Box) (h : ℝ) : Set Space := layer h ×ˢ B.base
theorem Box.compact (B : Box) (h : ℝ) : IsCompact (B.cell h) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

def Box.jumpX (B : Box) (h : ℝ) (f : Event → ℝ) (t : ℝ) :=
  ∫ z in layer h, ∫ y in Icc B.c B.d, f (t,z,B.b,y) - f (t,z,B.a,y)

def Box.jumpY (B : Box) (h : ℝ) (f : Event → ℝ) (t : ℝ) :=
  ∫ z in layer h, ∫ x in Icc B.a B.b, f (t,z,x,B.d) - f (t,z,x,B.c)

theorem integral_partial {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    (∫ x in Icc a b, g x) = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hg.intervalIntegrable a b)

theorem Box.slice (B : Box) (h : ℝ) {f : Space → ℝ} (hf : Continuous f) :
    (∫ p in B.cell h, f p) = ∫ z in layer h, ∫ p in B.base, f (z,p) := by
  have hi := hf.continuousOn.integrableOn_compact (B.compact h) (μ := volume)
  unfold IntegrableOn cell at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [cell, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi]

theorem Box.integral_X (B : Box) (h : ℝ) {f : Event → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    (∫ p in B.cell h, D X f (t,p)) = B.jumpX h f t := by
  have hD := continuous_D hf X
  rw [B.slice h (f := fun p => D X f (t,p)) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  have hc : Continuous (fun p : Plane => D X f (t,z,p)) := by fun_prop
  have hi := hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc :
    IsCompact B.base) (μ := volume)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [base, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  exact integral_partial B.hx (fun x => x_partial hf t z x y) (by fun_prop)

theorem Box.integral_Y (B : Box) (h : ℝ) {f : Event → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    (∫ p in B.cell h, D Y f (t,p)) = B.jumpY h f t := by
  have hD := continuous_D hf Y
  rw [B.slice h (f := fun p => D Y f (t,p)) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  have hc : Continuous (fun p : Plane => D Y f (t,z,p)) := by fun_prop
  have hi := hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc :
    IsCompact B.base) (μ := volume)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [base, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_partial B.hy (fun y => y_partial hf t z x y) (by fun_prop)

/-- Differentiate under the spatial integral on a compact set. -/
theorem hasDerivAt_cell {K : Set Space} (hK : IsCompact K) {f : Event → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) :
    HasDerivAt (fun r => ∫ p in K, f (r,p)) (∫ p in K, D T f (t,p)) t := by
  have hc := hf.continuous
  have hd := continuous_D hf T
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F := fun s p => f (s,p)) (F' := fun s p => D T f (s,p))
    (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    ?_ ?_ ?_ ?_ (integrableOn_const hK.measure_lt_top.ne) ?_).2
  · exact Eventually.of_forall fun s =>
      (show Continuous (fun p => f (s,p)) by fun_prop).aestronglyMeasurable
  · exact (show Continuous (fun p => f (t,p)) by fun_prop).continuousOn.integrableOn_compact hK
  · exact (show Continuous (fun p => D T f (t,p)) by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp s hs using hC (s,p) ⟨hs,hp⟩
  · exact Eventually.of_forall fun p s _ => time_partial hf s p

end

/-! ## The weighted identity on a box -/

section

/-- Lift a planar test function to space-time. -/
def lift (w : Plane → ℝ) (p : Event) := w p.2.2

theorem smooth_lift {w : Plane → ℝ} (hw : ContDiff ℝ 1 w) : ContDiff ℝ 1 (lift w) :=
  hw.comp (contDiff_snd.comp contDiff_snd)

theorem D_lift {w : Plane → ℝ} (hw : ContDiff ℝ 1 w) (v p : Event) :
    D v (lift w) p = D v.2.2 w p.2.2 := by
  let L : Event →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  change fderiv ℝ (w ∘ L) p v = _
  rw [fderiv_comp p (hw.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  rfl

theorem D_mul {f g : Event → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (v p : Event) :
    D v (f * g) p = f p * D v g p + g p * D v f p := by
  unfold D
  rw [fderiv_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

def Current.source (J : Current) (w : Plane → ℝ) (p : Event) : ℝ :=
  D ex w p.2.2 * J.jx p + D ey w p.2.2 * J.jy p

def Current.moment (J : Current) (μ : Measure Space) (w : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ p, w p.2 * J.q (t,p) ∂μ

theorem Current.source_cont (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (J.source w) := by
  have h (v : Plane) : Continuous (D v w) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((h ex |>.comp (continuous_snd.comp continuous_snd)).mul J.cx.continuous).add
    ((h ey |>.comp (continuous_snd.comp continuous_snd)).mul J.cy.continuous)

theorem Current.weighted_law (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w) (p : Event) :
    D T (lift w * J.q) p = J.source w p - D X (lift w * J.jx) p - D Y (lift w * J.jy) p := by
  rw [D_mul (smooth_lift hw) J.cq, D_mul (smooth_lift hw) J.cx,
    D_mul (smooth_lift hw) J.cy, D_lift hw, D_lift hw, D_lift hw]
  have ht : D T.2.2 w p.2.2 = 0 := map_zero (fderiv ℝ w p.2.2)
  rw [ht]
  change _ = D ex w p.2.2 * J.jx p + D ey w p.2.2 * J.jy p -
    (lift w p * D X J.jx p + J.jx p * D ex w p.2.2) -
    (lift w p * D Y J.jy p + J.jy p * D ey w p.2.2)
  linear_combination lift w p * J.law p

theorem integrable_cell {f : Event → ℝ} (hf : Continuous f) {K : Set Space}
    (hK : IsCompact K) (t : ℝ) : Integrable (fun p => f (t,p)) (volume.restrict K) :=
  (show Continuous (fun p => f (t,p)) by fun_prop).continuousOn.integrableOn_compact hK

/-- Weighted continuity on a box, with both oriented side fluxes retained. -/
theorem Current.cell_law (J : Current) (B : Box) (h : ℝ) {w : Plane → ℝ}
    (hw : ContDiff ℝ 1 w) (t : ℝ) :
    HasDerivAt (J.moment (volume.restrict (B.cell h)) w)
      ((∫ p in B.cell h, J.source w (t,p)) - B.jumpX h (lift w * J.jx) t -
        B.jumpY h (lift w * J.jy) t) t := by
  have hx := (smooth_lift hw).mul J.cx
  have hy := (smooth_lift hw).mul J.cy
  have hq := (smooth_lift hw).mul J.cq
  have hS := integrable_cell (J.source_cont hw) (B.compact h) t
  have hX := integrable_cell (continuous_D hx X) (B.compact h) t
  have hY := integrable_cell (continuous_D hy Y) (B.compact h) t
  have hder := hasDerivAt_cell (B.compact h) hq t
  change HasDerivAt _ (∫ p in B.cell h, D T (lift w * J.q) (t,p)) _ at hder
  simp_rw [J.weighted_law hw] at hder
  erw [integral_sub (hS.sub hX) hY, integral_sub hS hX,
    B.integral_X h hx, B.integral_Y h hy] at hder
  exact hder

theorem Current.source_x (J : Current) : J.source Prod.fst = J.jx := by
  funext p
  simp [source, D, fderiv_fst, ex, ey]

theorem Current.source_y (J : Current) : J.source Prod.snd = J.jy := by
  funext p
  simp [source, D, fderiv_snd, ex, ey]

theorem Current.source_one (J : Current) : J.source (fun _ => 1) = 0 := by
  funext p
  simp [source, D]

theorem Current.charge_moment (J : Current) (μ : Measure Space) (h t : ℝ) :
    J.charge μ h t = J.moment μ (fun _ => 1) t / h := by
  simp [charge, moment]

end

end MicromagneticDynamicsLaw.Dynamics
