-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierModes

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-- A constant remainder on a depth slice vanishes. If it were nonzero,
every sufficiently far translated unit interval would carry a fixed
positive lower bound on the L² mass of the comparison field. -/
theorem unit_tail {H G : ℝ → ℝ} {c : ℝ} (hH : Tendsto H atTop (𝓝 0))
    (hG : MemLp G 2) (he : ∀ᵐ x, H x - G x = c) : c = 0 := by
  by_contra hc
  have hpos := half_pos (abs_pos.mpr hc)
  have hb : ∀ᶠ x in atTop, |H x| < |c| / 2 := by
    have h := hH.abs
    rw [abs_zero] at h
    exact h.eventually (gt_mem_nhds hpos)
  obtain ⟨R,hR⟩ := eventually_atTop.1 hb
  have htail : Tendsto (fun a : ℝ => ∫ x in Ioi a, G x ^ 2) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨a,ha,hsmall⟩ := ((eventually_ge_atTop R).and
    (htail.eventually (gt_mem_nhds (pow_pos hpos 2)))).exists
  have hbig : (|c| / 2) ^ 2 ≤ ∫ x in Ioc a (a+1), G x ^ 2 := by
    calc
      _ = (∫ _x in Ioc a (a+1), (|c| / 2) ^ 2) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring
      _ ≤ _ := by
        apply integral_mono_ae (integrable_const _) hG.integrable_sq.integrableOn
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae he] with x hx he'
        have h₁ := hR x (ha.trans (mem_Ioc.mp hx).1.le)
        have h₂ := abs_sub (H x) (G x)
        rw [he'] at h₂
        rw [← sq_abs (G x)]
        exact pow_le_pow_left₀ hpos.le (by linarith) _
  exact hsmall.not_ge (hbig.trans (setIntegral_mono_set hG.integrable_sq.integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)))

/-- A jointly a.e. invariant function has a.e. constant x slices.
This argument does not require a global finite-energy bound. -/
theorem invariant_slices {u : Point L → ℝ} (hu : AEStronglyMeasurable u (μ L))
    (hi : ∀ t : ℝ, ∀ᵐ p ∂μ L, u (shift t p) = u p) :
    ∀ᵐ p ∂μ L, ∀ᵐ x : ℝ, u (x,p.2) = u p := by
  let v := hu.mk u
  have hv : Measurable v := hu.stronglyMeasurable_mk.measurable
  have hm : MeasurableSet {r : ℝ × Point L | v (shift r.1 r.2) = v r.2} :=
    measurableSet_eq_fun (hv.comp (show Measurable (fun r : ℝ × Point L =>
      (r.2.1 + r.1, r.2.2)) by fun_prop)) (hv.comp measurable_snd)
  have he : ∀ᵐ p ∂μ L, ∀ᵐ t : ℝ, v (shift t p) = v p := by
    apply (Measure.ae_ae_comm (p := fun t p => v (shift t p) = v p) hm).mp
    filter_upwards with t
    filter_upwards [hu.ae_eq_mk, (shift_mp (transverse L) t).quasiMeasurePreserving.ae
      hu.ae_eq_mk, hi t] with p hp hq ht using hq.symm.trans (ht.trans hp)
  have he' : ∀ᵐ s ∂transverse L, ∀ᵐ x : ℝ, u (x,s) = v (x,s) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu.ae_eq_mk)
  filter_upwards [he, hu.ae_eq_mk, Measure.quasiMeasurePreserving_snd.ae he'] with p hp hq ht
  filter_upwards [ht, (measurePreserving_add_left volume (-p.1)).quasiMeasurePreserving.ae hp]
    with x h k
  rw [h,hq]
  simpa using k

/-- Unbundled magnetization of the x-dependent reference, with its fixed
end states. There is no field datum or finite-energy assumption here. -/
structure Magnet where
  r : ℝ → Spin
  cont : Continuous r
  unit : ∀ x, ‖r x‖ = 1
  r_x : ∀ x, r x 0 = 0
  r_z : ∀ x, r (-x) 2 = -r x 2
  width : ℝ
  positive : 0 < width
  left : ∀ x, x ≤ -width → r x = ez
  right : ∀ x, width ≤ x → r x = -ez
  reg : ContDiff ℝ 1 (fun x => r x 2)

def Magnet.z (m : Magnet) (x : ℝ) := m.r x 2

/-- The temporary Noether chart is used only for the magnetization
increments. Its stored field does not occur in the Maxwell equations. -/
def Magnet.chart (m : Magnet) (L : ℝ) [Fact (0 < L)] (h : ℝ) :
    Profile (sectionMeasure L h) where
  r := m.r
  cont := m.cont
  unit := m.unit
  r_x := m.r_x
  r_z := m.r_z
  L := m.width
  positive := m.positive
  left := m.left
  right := m.right
  H := 0
  meas := aestronglyMeasurable_const
  bound := 0
  bdd := Eventually.of_forall fun _ => by simp
  H_x := by simp
  H_y := Eventually.of_forall fun _ => by simp
  H_z := Eventually.of_forall fun _ => by simp

theorem Magnet.deriv_compact (m : Magnet) : HasCompactSupport (deriv m.z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -m.width) (b := m.width))
  intro x hx
  have hn := Function.mem_support.mp hx
  by_contra he
  apply hn
  rcases not_and_or.mp (mt mem_Icc.mpr he) with hl | hr
  · have ht : m.z =ᶠ[𝓝 x] (fun _ => ez 2) := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge hl)] with t ht
      rw [Magnet.z, m.left t ht.le]
    rw [ht.deriv_eq, deriv_const]
  · have ht : m.z =ᶠ[𝓝 x] (fun _ => (-ez) 2) := by
      filter_upwards [lt_mem_nhds (lt_of_not_ge hr)] with t ht
      rw [Magnet.z, m.right t ht.le]
    rw [ht.deriv_eq, deriv_const]

/-- The field at the positive longitudinal end, equal to +M e_z inside
and zero in the vacuum. The opposite end has the opposite sign. -/
def endField (h M z : ℝ) : Spin :=
  M • (Ioo (-h/2) (h/2)).indicator (fun _ => ez) z

/-- Physical reference data on the entire cylinder. The far field is
imposed on almost every (y,z) slice. No uniqueness or parity is imposed. -/
structure Maxwell (m : Magnet) (h M : ℝ) (H : Point L → Spin) : Prop where
  potential : Potential H
  sol : (TestFamily.exterior L).Solenoidal
    ((Cylinder.slab L h).induction (fun p => m.r p.1) H M)
  left : ∀ᵐ s ∂transverse L, Tendsto (fun x => H (x,s)) atBot (𝓝 (-endField h M s.2))
  right : ∀ᵐ s ∂transverse L, Tendsto (fun x => H (x,s)) atTop (𝓝 (endField h M s.2))

namespace Maxwell

variable {m : Magnet} {h M : ℝ} {H : Point L → Spin} (D : Maxwell m h M H)

include D

theorem reference : ReferenceField H :=
  D.potential.reference (D.potential.uniform (P := m.chart L h) (cylinder_liouville L) D.sol)

theorem increment (t : ℝ) : ∀ᵐ p ∂μ L,
    H (shift t p) - H p = responseStep (m.chart L h) M t p :=
  step_identification (liouville L) (P := m.chart L h) (M := M) (X := TestFamily.exterior L) (product_mem L)
    D.reference D.sol t

/-- The signed x-field discrepancy is invariant on the whole exterior,
including every depth outside the film. -/
theorem discrepancy (hh : 0 < h) (t : ℝ) :
    let F (p : Point L) := H p 0 - -M * (sheetField (h/2) (deriv m.z) p.2.2 p.1).re
    ∀ᵐ p ∂μ L, F (shift t p) = F p := by
  exact x_discrepancy (liouville L) hh (m.chart L h) m.reg m.deriv_compact D.increment t

/-- Identification from physical normalization. The x-slice of the sheet
field is in L² for each depth, including exterior depths. No integrability
of the physical x component is used. -/
theorem exterior_x (hh : 0 < h) :
    ∀ᵐ p ∂μ L, H p 0 = -M * (sheetField (h/2) (deriv m.z) p.2.2 p.1).re := by
  have hc : ContDiff ℝ 1 m.z := m.reg
  have hi : Integrable (deriv m.z) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport m.deriv_compact
  have hf : MemLp (deriv m.z) 2 :=
    (hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport m.deriv_compact
  let f (p : Point L) := H p 0 - -M * (sheetField (h/2) (deriv m.z) p.2.2 p.1).re
  have hm : AEStronglyMeasurable f (μ L) := by
    let τ : Point L → ℝ × ℝ := fun p => (p.2.2,p.1)
    have ht : Measurable τ := measurable_snd.snd.prodMk measurable_fst
    have hs := (sheet_meas hi (h/2)).comp ht
    have hv := (Complex.continuous_re.measurable.comp hs).aestronglyMeasurable (μ := μ L)
    exact (D.reference.measurable.eval_piLp 0).sub (hv.const_mul (-M))
  have he := invariant_slices (u := f) hm (D.discrepancy hh)
  filter_upwards [he, Measure.quasiMeasurePreserving_snd.ae D.right] with p hp ht
  have h0 : Tendsto (fun x => H (x,p.2) 0) atTop (𝓝 0) := by
    have h₀ : endField h M p.2.2 0 = 0 := by
      simp [endField, indicator, ez]
      split <;> simp
    rw [← h₀]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto (endField h M p.2.2)).comp ht
  have h₂ : MemLp (fun x => (sheetField (h/2) (deriv m.z) p.2.2 x).re) 2 :=
    (sheetField_mem (half_pos hh) p.2.2 hi hf).re
  exact sub_eq_zero.mp (unit_tail (H := fun x => H (x,p.2) 0) (c := f p) h0 (h₂.const_mul (-M)) hp)

theorem interior_L2 (hh : 0 < h) :
    MemLp (fun p => H p 0) 2 (cyl (sectionMeasure L h)) := by
  have hc : ContDiff ℝ 1 m.z := m.reg
  have hi : Integrable (deriv m.z) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport m.deriv_compact
  have hf : MemLp (deriv m.z) 2 :=
    (hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport m.deriv_compact
  exact ((film_field_mem L h hi hf).const_mul (-M)).ae_eq
    (EventuallyEq.symm ((Cylinder.slab L h).restrict_ae (D.exterior_x hh)))

end Maxwell

end Periodic

end MicromagneticDynamicsLaw.Fourier
