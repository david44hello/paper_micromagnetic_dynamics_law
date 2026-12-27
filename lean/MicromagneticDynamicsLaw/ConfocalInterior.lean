-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ConfocalSharp
public import MicromagneticDynamicsLaw.ConfocalMass

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

theorem transport : A.Transport where
  compact := fun C _ hs i => A.V_supp C hs i
  pairing := fun C g hg _ hs => A.deriv_pair C g hg hs
  vanish := fun C g hg => A.pair_limit C g hg

theorem coeff_apply (m : Vec) (i : Fin 3) : A.N.act m i = A.coeff i * m i := by
  simp only [N, Demag.act, factors, coeff, d, WithLp.ofLp_toLp]
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- The projected uniform source paired with a scalar test in component i. -/
theorem component (m : Vec) (i : Fin 3) {g : Vec → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (ht : tsupport g ⊆ A.Ω) :
    (∫ x, g x * axis i (gradients.starProjection (A.source m)) x) =
      (∫ x, g x * A.N.act m i) := by
  have hm : MemLp (fun x => g x • e i) 2 :=
    (hg.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
  let u := hm.toLp _
  have hu : ∀ᵐ x, u x ≠ 0 → x ∈ tsupport g := by
    filter_upwards [hm.coeFn_toLp] with x hx hn
    apply subset_tsupport
    intro h
    apply hn
    change hm.toLp _ x = 0
    simp [hx,h]
  have he : ⟪gradients.starProjection (A.source m), u⟫ =
      ∫ x, g x * axis i (gradients.starProjection (A.source m)) x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [axis_ae i (gradients.starProjection (A.source m)),hm.coeFn_toLp]
      with x hx hy
    dsimp only [u]
    rw [hx,hy,real_inner_smul_right]
    simp [e,EuclideanSpace.inner_single_right]
  rw [← he, Submodule.inner_starProjection_left_eq_right, A.source_inner, coeff_apply,
    integral_mul_const]
  simp_rw [fun j => A.sharp_pair A.transport u j hc ht hu]
  have hv (j : Fin 3) : (∫ x, u x j) = (∫ x, g x) * (e i j) := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    dsimp only [u]
    rw [hx]
    rfl
  rw [Finset.sum_eq_single i]
  · rw [hv]
    simp [e,mul_comm,mul_left_comm,mul_assoc]
  · intro j _ hji
    rw [hv]
    simp [e,hji]
  · simp

/-- In the open ellipsoid the full-space gradient projection agrees almost
everywhere with the constant vector given by the three semiaxis integrals. -/
theorem uniform (m : Vec) :
    ∀ᵐ x ∂volume.restrict A.Ω, gradients.starProjection (A.source m) x = A.N.act m := by
  let P := gradients.starProjection (A.source m)
  have hi (i : Fin 3) : ∀ᵐ x, x ∈ A.Ω → P x i = A.N.act m i := by
    have hl := (Lp.memLp (axis i P)).locallyIntegrable (by norm_num)
    have hf : LocallyIntegrable (fun x => axis i P x - A.N.act m i) volume :=
      hl.sub (continuous_const.locallyIntegrable)
    have hz : ∀ᵐ x, x ∈ A.Ω → axis i P x - A.N.act m i = 0 := by
      apply (body_open A.a A.b A.c).ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hf.locallyIntegrableOn A.Ω)
      intro g hg hc ht
      simp only [smul_eq_mul, mul_sub]
      have hi : Integrable (fun x => g x * axis i P x) volume :=
        hl.integrable_smul_left_of_hasCompactSupport hg.continuous hc
      rw [integral_sub hi
        ((hg.continuous.integrable_of_hasCompactSupport hc).mul_const _),sub_eq_zero]
      exact A.component m i hg hc ht
    filter_upwards [hz,axis_ae i P] with x hx he h
    rw [← he]
    exact sub_eq_zero.mp (hx h)
  rw [ae_restrict_iff' A.Ω_meas]
  filter_upwards [ae_all_iff.mpr hi] with x hx h
  ext i
  exact hx i h

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
