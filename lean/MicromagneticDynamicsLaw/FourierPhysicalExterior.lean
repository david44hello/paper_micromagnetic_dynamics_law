-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierParity

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

open FourierTransform

/-- Upper half-space, using the same coordinate order as Noether. -/
def upper (L : ℝ) [Fact (0 < L)] (a : ℝ) : Measure (Point L) :=
  (volume : Measure ℝ).prod ((volume : Measure (AddCircle L)).prod (volume.restrict (Ioi a)))

theorem upper_le (L : ℝ) [Fact (0 < L)] (a : ℝ) : upper L a ≤ μ L :=
  Measure.prod_mono le_rfl (Measure.prod_mono le_rfl Measure.restrict_le_self)

theorem upper_cycle (L : ℝ) [Fact (0 < L)] (a : ℝ) :
    MeasurePreserving (cycle L) (upper L a)
      ((volume : Measure (AddCircle L)).prod ((volume.restrict (Ioi a)).prod volume)) :=
  (measurePreserving_prodAssoc _ _ _).comp Measure.measurePreserving_swap

theorem Magnet.limit_left (m : Magnet) : Tendsto m.z atBot (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-m.width)] with x hx
  simp [Magnet.z,m.left _ hx,ez]

theorem Magnet.limit_right (m : Magnet) : Tendsto m.z atTop (𝓝 (-1)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m.width] with x hx
  simp [Magnet.z,m.right _ hx,ez]

/-- The angular-frequency spectrum of the physical x field. -/
def physicalSpectrum (m : Magnet) (h M k z : ℝ) : ℂ :=
  (-M) • (sheets (h/2) k z • angular (deriv m.z) k)

/-- Upper exterior x-field energy density in angular frequency. -/
def physicalDensity (m : Magnet) (h M k : ℝ) :=
  ∫ z in Ioi (h/2), ‖physicalSpectrum m h M k z‖ ^ 2

theorem physicalDensity_eq (m : Magnet) (h M k : ℝ) :
    physicalDensity m h M k = M ^ 2 * exteriorEnergy (h/2) (angular (deriv m.z)) k := by
  simp only [physicalDensity, physicalSpectrum, exteriorEnergy, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, neg_sq, integral_const_mul]

namespace Maxwell

variable {m : Magnet} {h M : ℝ} {H : Point L → Spin} (D : Maxwell m h M H)

include D

theorem complex_eq (hh : 0 < h) : ∀ᵐ p ∂μ L,
    (H p 0 : ℂ) = (-M) • sheetField (h/2) (deriv m.z) p.2.2 p.1 := by
  filter_upwards [D.exterior_x hh] with p hp
  rw [hp, Complex.ofReal_mul, sheetField_real, Complex.real_smul]

/-- Plancherel identification for almost every transverse slice, on both
sides of the boundary. The Fourier variable ξ is in cycles per unit length. -/
theorem physical_spectrum (hh : 0 < h) :
    ∀ᵐ s ∂transverse L, ∃ v : Line,
      (∀ᵐ x : ℝ, v x = (H (x,s) 0 : ℂ)) ∧
      (∀ᵐ ξ : ℝ, (𝓕 v : Line) ξ = physicalSpectrum m h M (2 * π * ξ) s.2) := by
  have hc : ContDiff ℝ 1 m.z := m.reg
  have hi : Integrable (deriv m.z) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport m.deriv_compact
  have hf : MemLp (deriv m.z) 2 :=
    (hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport m.deriv_compact
  have he : ∀ᵐ s ∂transverse L, ∀ᵐ x : ℝ, (H (x,s) 0 : ℂ) =
      (-M) • sheetField (h/2) (deriv m.z) s.2 x :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (D.complex_eq hh))
  filter_upwards [he] with s hs
  obtain ⟨hi',h₂⟩ := sheetSpectrum_mem (half_pos hh) s.2 hi hf
  let w : Line := 𝓕⁻ (h₂.toLp _)
  refine ⟨((-M : ℝ) : ℂ) • w, ?_, ?_⟩
  · filter_upwards [hs, fourierInv_L2_ae hi' h₂, Lp.coeFn_smul ((-M : ℝ) : ℂ) w]
      with x hx hp hv
    change w x = _ at hp
    rw [hv, Pi.smul_apply, hp, hx, Complex.real_smul]
    rfl
  · rw [FourierTransform.fourier_smul, show 𝓕 w = h₂.toLp _ from fourier_fourierInv_eq _]
    filter_upwards [h₂.coeFn_toLp, Lp.coeFn_smul ((-M : ℝ) : ℂ) (h₂.toLp _)] with ξ he hu
    have hπ : 0 < 2 * π := by positivity
    rw [hu, Pi.smul_apply, he, sheetSpectrum, physicalSpectrum, angular,
      mul_div_cancel_left₀ _ hπ.ne', Complex.real_smul]
    rfl

/-- Failure of physical square integrability on the actual three-dimensional
upper half-space. The reference input does not assume any x-field L² estimate. -/
theorem exterior_not_mem (hh : 0 < h) (hM : 0 < M) :
    ¬ MemLp (fun p => H p 0) 2 (upper L (h/2)) := by
  intro hv
  have hc : ContDiff ℝ 1 m.z := m.reg
  have hi : Integrable (deriv m.z) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport m.deriv_compact
  let G := Function.uncurry (sheetField (h/2) (deriv m.z))
  have he : MemLp (fun p => G (p.2.2, p.1)) 2 (upper L (h/2)) := by
    apply ((hv.ofReal (K := ℂ)).const_smul (-M)⁻¹).ae_eq
    filter_upwards [(D.complex_eq hh).filter_mono (ae_mono (upper_le L (h/2)))] with p hp
    change (-M)⁻¹ • (H p 0 : ℂ) = _
    rw [hp, inv_smul_smul₀ (neg_ne_zero.mpr hM.ne')]
    rfl
  have hy : Integrable (fun p : AddCircle L × ℝ × ℝ => ‖G p.2‖ ^ 2)
      ((volume : Measure (AddCircle L)).prod ((volume.restrict (Ioi (h/2))).prod volume)) :=
    ((upper_cycle L (h/2)).integrable_comp_emb (cycle L).measurableEmbedding).mp
      he.norm.integrable_sq
  have hz : MemLp G 2 ((volume.restrict (Ioi (h/2))).prod volume) :=
    (memLp_two_iff_integrable_sq_norm (sheet_meas hi (h/2)).aestronglyMeasurable).mpr
      (Integrable.of_comp_snd hy (by exact NeZero.ne _))
  exact (reference_exterior (half_pos hh) hc m.deriv_compact m.limit_left m.limit_right).2.2 hz

/-- The physical field and the logarithmic divergence in one statement.
The positive-frequency singularity above the upper face has coefficient
2 M² (h/2)², before the angular Plancherel factor 1/(2π). -/
theorem exterior_logarithmic (hh : 0 < h) (hM : 0 < M) :
    ¬ MemLp (fun p => H p 0) 2 (upper L (h/2)) ∧
    Tendsto (fun k => k * physicalDensity m h M k) (𝓝[>] 0)
      (𝓝 (2 * M ^ 2 * (h/2) ^ 2)) ∧
    ∃ b > 0, (∀ ε ∈ Ioc (0 : ℝ) b,
      M ^ 2 * (h/2) ^ 2 * log (b/ε) ≤ ∫ k in ε..b, physicalDensity m h M k) ∧
      Tendsto (fun ε => ∫ k in ε..b, physicalDensity m h M k) (𝓝[>] 0) atTop := by
  have hc : ContDiff ℝ 1 m.z := m.reg
  obtain ⟨ht,⟨b,hb,hl,hlim⟩,_⟩ := reference_exterior (half_pos hh) hc m.deriv_compact
    m.limit_left m.limit_right
  refine ⟨D.exterior_not_mem hh hM, ?_, b, hb, ?_, ?_⟩
  · rw [show 2 * M ^ 2 * (h/2)^2 = M ^ 2 * (2 * (h/2)^2) by ring]
    refine (ht.const_mul (M^2)).congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [physicalDensity_eq]
    ring
  · intro ε hε
    simp_rw [physicalDensity_eq, intervalIntegral.integral_const_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl ε hε) (sq_nonneg _)
  · simp_rw [physicalDensity_eq, intervalIntegral.integral_const_mul]
    exact hlim.const_mul_atTop (sq_pos_of_pos hM)

end Maxwell

theorem Maxwell.interior_estimate {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) (hh : 0 < h) :
    (∫ p, ‖H p 0‖ ^ 2 ∂cyl (sectionMeasure L h)) ≤
      M ^ 2 * (h / 2) ^ 2 * ∫ p, ‖deriv m.z p.1‖ ^ 2 ∂cyl (sectionMeasure L h) := by
  have hc : ContDiff ℝ 1 m.z := m.reg
  have hi : Integrable (deriv m.z) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport m.deriv_compact
  have hf : MemLp (deriv m.z) 2 :=
    (hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport m.deriv_compact
  have hB := slab_contraction (volume : Measure (AddCircle L)) (half_pos hh) hi hf
  have mp := cycle_inside L h
  rw [← mp.integral_comp' (fun p => ‖longitudinal (h/2) (deriv m.z) p‖ ^ 2),
    ← mp.integral_comp' (fun p => ‖deriv m.z p.2.2‖ ^ 2)] at hB
  rw [mul_assoc (M^2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(Cylinder.slab L h).restrict_ae (D.complex_eq hh)] with p hp
  rw [← Complex.norm_real, hp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  rfl

end Periodic

end MicromagneticDynamicsLaw.Fourier
