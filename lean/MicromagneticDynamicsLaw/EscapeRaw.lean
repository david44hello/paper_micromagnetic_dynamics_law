-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingGilbert
public import MicromagneticDynamicsLaw.SwitchingUniform

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.EscapeRaw

open MeasureTheory Set Switching
open scoped RealInnerProductSpace

variable {μ : Measure Vec} {α γ s T : ℝ} {z : Vec}

/-- The sphere path uses only magnetization and velocity. Both physical fields
will enter the Gilbert equation separately as pointwise functions. -/
def path (m p : ℝ → Switching.Field μ) : Motion μ :=
  ⟨m, p, 0, 0, 0⟩

/-- Scalar density tested against the infinitesimal rotation around z. -/
def axial (z : Vec) (m : Switching.Field μ) (F : Vec → Vec) (x : Vec) : ℝ :=
  ⟪cross z (m x), F x⟫

/-- Signed total azimuthal torque. H is the negative internal gradient
divided by s, B is μ₀ Hₐ and s γ = Mₛ. -/
def totalTorque (s γ : ℝ) (z : Vec) (m : Switching.Field μ) (H B : Vec → Vec) : ℝ :=
  -s * (∫ x, axial z m H x ∂μ) - s * γ * (∫ x, axial z m B x ∂μ)

/-- The original field-only Gilbert equation on a time slice. -/
def Gilbert (α γ : ℝ) (m p : Switching.Field μ) (H B : Vec → Vec) : Prop :=
  ∀ᵐ x ∂μ, p x = -cross (m x) (H x + γ • B x) + α • cross (m x) (p x)

section Slices

variable {m p : Switching.Field μ} {H B : Vec → Vec}

/-- The tangent part of the combined field is represented by an L² field
even when neither physical field has a square-integrable projection. -/
theorem tangent_sum (hm : UnitField m) (hp : Tangent m p) (he : Gilbert α γ m p H B) :
    ∀ᵐ x ∂μ, (J hm p + α • p : Switching.Field μ) x =
      perp (m x) (H x) + γ • perp (m x) (B x) := by
  filter_upwards [hm, hp, he, J_ae hm p, Lp.coeFn_add (J hm p) (α • p),
    Lp.coeFn_smul α p] with x hu ht hgil hj hadd hsmul
  simp only [hadd, Pi.add_apply, hj, hsmul, Pi.smul_apply, force_of_gilbert hu ht hgil]
  abel

/-- The reconstructed field supplies the full tangent force, so the auxiliary
applied field can be zero. -/
theorem reconstructed (α γ : ℝ) (hm : UnitField m) (hp : Tangent m p) :
    LLG α γ m p (J hm p + α • p) 0 := by
  refine ⟨hm, hp, ?_⟩
  have hzero : project hm 0 = 0 := by
    apply Lp.ext
    filter_upwards [project_ae hm 0, Lp.coeFn_zero Vec 2 μ] with x hx h0
    rw [hx, h0]
    simp [perp]
  rw [hzero, smul_zero]
  abel

variable [IsFiniteMeasure μ]

/-- Pairing the reconstructed field with z × m removes both longitudinal
components pointwise. -/
theorem axial_sum (hz : ‖z‖ = 1) (hm : UnitField m) (hp : Tangent m p)
    (he : Gilbert α γ m p H B) :
    ∀ᵐ x ∂μ, ⟪eta hz m x, (J hm p + α • p : Switching.Field μ) x⟫ =
      axial z m H x + γ * axial z m B x := by
  filter_upwards [tangent_sum hm hp he, eta_ae hz m, eta_tangent hz m] with x hsum heq ht
  rw [heq] at ht
  rw [hsum, inner_add_right, real_inner_smul_right]
  simp only [perp, inner_sub_right, real_inner_smul_right, ht, mul_zero, sub_zero, heq, axial]

/-- Integrability of the applied scalar pairing already gives integrability
of the internal pairing by the Gilbert equation. -/
theorem internal_integrable (hz : ‖z‖ = 1) (hm : UnitField m) (hp : Tangent m p)
    (he : Gilbert α γ m p H B) (hB : Integrable (axial z m B) μ) :
    Integrable (axial z m H) μ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (eta hz m) (J hm p + α • p)
  refine (hi.sub (hB.const_mul γ)).congr ?_
  filter_upwards [axial_sum hz hm hp he] with x hx
  exact (congrArg (· - γ * axial z m B x) hx).trans (add_sub_cancel_right _ _)

/-- The Hilbert-space torque of the reconstruction is exactly the sum of
the two signed physical torques. Only the scalar densities are integrated. -/
theorem torque_eq (s : ℝ) (hz : ‖z‖ = 1) (hm : UnitField m) (hp : Tangent m p)
    (he : Gilbert α γ m p H B)
    (hH : Integrable (axial z m H) μ) (hB : Integrable (axial z m B) μ) :
    torque s γ (J hm p + α • p) 0 (eta hz m) = totalTorque s γ z m H B := by
  have hpair : ⟪eta hz m, J hm p + α • p⟫ =
      (∫ x, axial z m H x ∂μ) + γ * (∫ x, axial z m B x ∂μ) := by
    rw [L2.inner_def, ← integral_const_mul, ← integral_add hH (hB.const_mul γ)]
    exact integral_congr_ae (axial_sum hz hm hp he)
  rw [torque, inner_zero_left, real_inner_comm, hpair, totalTorque]
  ring

/-- Instantaneous estimate on any unit slice with tangent velocity. -/
theorem escape_at (hz : ‖z‖ = 1) (hv : 0 < V μ) (ha : 0 < α) (hs : 0 < s)
    (hm : UnitField m) (hp : Tangent m p) (he : Gilbert α γ m p H B)
    (hH : Integrable (axial z m H) μ) (hB : Integrable (axial z m B) μ)
    (hi : |mean z m| < 1) :
    V μ * mean z p ^ 2 / (1 - mean z m ^ 2) +
      1 / α ^ 2 * ((V μ * mean z p - totalTorque s γ z m H B / s) ^ 2 /
        (V μ * (1 - mean z m ^ 2))) ≤ ‖p‖ ^ 2 := by
  rw [← torque_eq s hz hm hp he hH hB]
  exact (reconstructed α γ hm hp).escape hz hv ha hs hi

end Slices

section Paths

variable [IsFiniteMeasure μ] {m p : ℝ → Switching.Field μ} {H B : ℝ → Vec → Vec}

/-- Theorem 1.4(c)(i) for the original Gilbert path. Here H is the raw
internal field in frequency units and B is the applied induction. Spatial
integrability of the applied axial pairing at almost every time suffices.
The equation supplies the corresponding integrability for the internal field.
The rate is the derivative of the spatial mean, and the right hand side is
the spatial integral of squared speed. -/
theorem escape (hz : ‖z‖ = 1) (hv : 0 < V μ) (ha : 0 < α) (hs : 0 < s)
    (h : SpherePath (path m p) T)
    (he : ∀ᵐ t ∂window T, ∀ᵐ x ∂μ,
      p t x = -cross (m t x) (H t x + γ • B t x) + α • cross (m t x) (p t x))
    (hB : ∀ᵐ t ∂window T, Integrable (axial z (m t) (B t)) μ) :
    ∀ᵐ t ∂window T, |mean z (m t)| < 1 →
      let d := deriv (fun r => mean z (m r)) t
      V μ * d ^ 2 / (1 - mean z (m t) ^ 2) +
        1 / α ^ 2 * ((V μ * d - totalTorque s γ z (m t) (H t) (B t) / s) ^ 2 /
          (V μ * (1 - mean z (m t) ^ 2))) ≤ ∫ x, ‖p t x‖ ^ 2 ∂μ := by
  filter_upwards [he, hB, h.velocity, h.tangent,
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hg hj hd hp ht hmean
  have hu : UnitField (m t) := h.unit t (Ioc_subset_Icc_self ht)
  have hi := internal_integrable hz hu hp hg hj
  have hm := mean_deriv (m := m) (p := p t) hd z
  dsimp only
  rw [hm.deriv, ← norm_sq_integral]
  exact escape_at hz hv ha hs hu hp hg hi hj hmean

/-- The same estimate with the internal torque written as the derivative
of the energy along spin rotations. This version uses the first variation
in that direction only. -/
theorem escape_variation (hz : ‖z‖ = 1) (hv : 0 < V μ) (ha : 0 < α) (hs : 0 < s)
    (h : SpherePath (path m p) T)
    (he : ∀ᵐ t ∂window T, Gilbert α γ (m t) (p t) (H t) (B t))
    (hB : ∀ᵐ t ∂window T, Integrable (axial z (m t) (B t)) μ)
    (F : Switching.Field μ → ℝ)
    (hF : ∀ᵐ t ∂window T, HasDerivAt (fun φ => F (rotate hz (m t) φ))
      (-s * ∫ x, axial z (m t) (H t) x ∂μ) 0) :
    ∀ᵐ t ∂window T, |mean z (m t)| < 1 →
      let d := deriv (fun r => mean z (m r)) t
      let τ := internalTorque hz F (m t) - s * γ * (∫ x, axial z (m t) (B t) x ∂μ)
      V μ * d ^ 2 / (1 - mean z (m t) ^ 2) +
        1 / α ^ 2 * ((V μ * d - τ / s) ^ 2 /
          (V μ * (1 - mean z (m t) ^ 2))) ≤ ∫ x, ‖p t x‖ ^ 2 ∂μ := by
  filter_upwards [escape (H := H) (γ := γ) hz hv ha hs h he hB, hF] with t hb hf hi
  simp only [internalTorque, hf.deriv]
  exact hb hi

end Paths

namespace ParallelPulse

/-- Equatorial spin and a uniform parallel pulse of amplitude t^(-1/2)
for positive t. Its value at zero is set to zero. -/
def spin : Vec := !₂[1, 0, 0]

def drive (t : ℝ) (_ : Vec) : Vec := (Real.sqrt t)⁻¹ • spin

lemma spin_unit : ‖spin‖ = 1 := by
  have he : ‖spin‖ ^ 2 = 1 := by rw [spin, vec_sq]; norm_num
  nlinarith [norm_nonneg spin]

/-- The spatial integral of the squared induction is V/t on (0,T]. -/
lemma exposure (μ : Measure Vec) (t : ℝ) (ht : 0 < t) :
    (∫ x, ‖drive t x‖ ^ 2 ∂μ) = V μ * t⁻¹ := by
  simp only [drive, norm_smul, Real.norm_eq_abs, sq_abs, spin_unit, mul_one,
    inv_pow, Real.sq_sqrt ht.le, integral_const, smul_eq_mul, V]

/-- The space-time RMS integral diverges on every positive window. -/
theorem no_rms (hv : 0 < V μ) (ht : 0 < T) :
    ¬ Integrable (fun t => ∫ x, ‖drive t x‖ ^ 2 ∂μ) (window T) := by
  intro h
  have hi : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 T) := by
    have h' : IntegrableOn (fun t => ∫ x, ‖drive t x‖ ^ 2 ∂μ) (Ioc 0 T) := h
    refine ((h'.mono_set Ioo_subset_Ioc_self).const_mul (V μ)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    rw [exposure μ t ht'.1, inv_mul_cancel_left₀ hv.ne', Real.rpow_neg_one]
  exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp hi)

/-- No choice of spatial L² representatives of this pulse can satisfy
the time L² condition. -/
theorem no_memLp (hv : 0 < V μ) (ht : 0 < T) (b : ℝ → Switching.Field μ)
    (hb : ∀ᵐ t ∂window T, ∀ᵐ x ∂μ, b t x = drive t x) :
    ¬ MemLp b 2 (window T) := by
  intro h
  apply no_rms hv ht
  refine ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).congr ?_
  filter_upwards [hb] with t ht'
  rw [norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [ht'] with x hx
  rw [hx]

variable [IsFiniteMeasure μ]

lemma stationary (ht : 0 < T) :
    SpherePath (path (fun _ => uniform μ spin) (fun _ => 0)) T := by
  refine SpherePath.of_integral ht ?_ (fun _ _ => uniform_unit spin_unit) ?_
  · exact MemLp.zero
  · intro t _
    simp [path]

lemma equation (α γ t : ℝ) :
    Gilbert α γ (uniform μ spin) 0 0 (drive t) := by
  filter_upwards [uniform_ae (μ := μ) spin, Lp.coeFn_zero Vec 2 μ] with x hx h0
  rw [hx, h0]
  ext i
  fin_cases i <;> simp [drive, spin, cross, cross_apply]

lemma pairing_zero (t : ℝ) :
    axial axis (uniform μ spin) (drive t) =ᵐ[μ] 0 := by
  filter_upwards [uniform_ae (μ := μ) spin] with x hx
  rw [axial, hx, drive, real_inner_smul_right, real_inner_comm, cross_right, mul_zero]
  rfl

/-- The stationary equatorial spin satisfies the escape estimate on the whole
nonpolar window up to a null set, although the parallel drive has infinite
squared exposure. The internal field and the velocity are both zero. -/
theorem escape_without_rms (hv : 0 < V μ) (ht : 0 < T) (ha : 0 < α) (hs : 0 < s)
    (γ : ℝ) :
    ¬ Integrable (fun t => ∫ x, ‖drive t x‖ ^ 2 ∂μ) (window T) ∧
    ∀ᵐ t ∂window T,
      let m := uniform μ spin
      let d := deriv (fun _ : ℝ => mean axis m) t
      |mean axis m| < 1 ∧
      V μ * d ^ 2 / (1 - mean axis m ^ 2) +
        1 / α ^ 2 * ((V μ * d - totalTorque s γ axis m 0 (drive t) / s) ^ 2 /
          (V μ * (1 - mean axis m ^ 2))) ≤ ∫ x, ‖(0 : Switching.Field μ) x‖ ^ 2 ∂μ := by
  have hi : |mean axis (uniform μ spin)| < 1 := by
    rw [mean_uniform hv, axis, spin, vec_inner]
    norm_num
  have he : ∀ᵐ t ∂window T, Gilbert α γ (uniform μ spin) 0 0 (drive t) :=
    Filter.Eventually.of_forall (equation α γ)
  have hb : ∀ᵐ t ∂window T, Integrable (axial axis (uniform μ spin) (drive t)) μ := by
    filter_upwards with t
    exact (integrable_zero _ _ _).congr (pairing_zero t).symm
  have bound := escape (H := 0) (B := drive) (γ := γ) axis_unit hv ha hs (stationary ht) he hb
  refine ⟨no_rms hv ht, ?_⟩
  filter_upwards [bound] with t h
  exact ⟨hi, h hi⟩

end ParallelPulse

end MicromagneticDynamicsLaw.EscapeRaw
