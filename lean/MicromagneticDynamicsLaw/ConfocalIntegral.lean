-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ConfocalTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

/-- Auxiliary analytic facts about the smooth approximations. -/
structure Transport (A : Axes) : Prop where
  compact : ∀ (C : Cut) {s : ℝ}, 0 ≤ s → ∀ i, HasCompactSupport (A.V C s i)
  pairing : ∀ (C : Cut) (g : Vec → ℝ), LocallyIntegrable g volume → ∀ {s : ℝ}, 0 ≤ s →
    HasDerivAt (fun t => ∫ x, A.ρ C t x * g x) (∫ x, A.rate C s x * g x) s
  vanish : ∀ (C : Cut) (g : Vec → ℝ), MemLp g 2 volume →
    Tendsto (fun s => ∫ x, A.ρ C s x * g x) atTop (𝓝 0)

def coeff (j : Fin 3) := factor A.a A.b A.c (A.d j)

theorem smooth_pair (hp : A.Transport) (u : Fields) (j : Fin 3)
    (hu : ∀ᵐ x, u x ≠ 0 → A.q 0 x < C.r) :
    (∫ x, C.χ (A.q 0 x) * axis j (gradients.starProjection u) x) =
      A.coeff j * ∫ x, u x j := by
  let g := axis j (gradients.starProjection u)
  have hg := Lp.memLp g
  have h (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => ∫ x, A.ρ C t x * g x)
        (-A.K j s * ∫ x, u x j) s :=
    (hp.pairing C g (hg.locallyIntegrable (by norm_num)) hs).congr_deriv
      (A.test_rate C hs u j (hp.compact C hs) hu)
  have hk : IntegrableOn (A.K j) (Ioi (0:ℝ)) :=
    kernel_integrable A.ha A.hb A.hc (by fin_cases j <;> simp [d])
  have r := integral_Ioi_of_hasDerivAt_of_tendsto' h (hk.neg.mul_const _) (hp.vanish C g hg)
  rw [integral_mul_const, integral_neg, neg_mul, zero_sub, neg_inj] at r
  simpa [ρ, w_zero, g, coeff, factor, K] using r.symm

open Real

def cut (n : ℕ) : Cut where
  χ y := smoothTransition (((n : ℝ)+1)*(1-y))
  r := 1 - 1 / ((n:ℝ)+1)
  smooth := smoothTransition.contDiff.comp (by fun_prop)
  range _ := ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  inside := by
    intro y hy
    apply smoothTransition.one_of_one_le
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp
    linarith
  outside := by
    intro y hy
    exact smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr hy))

theorem tendsto_r : Tendsto (fun n => (cut n).r) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  simpa [cut] using (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)

theorem sublevel {K : Set Vec} (hc : IsCompact K) (h : K ⊆ A.Ω) :
    ∀ᶠ n in atTop, ∀ x ∈ K, A.q 0 x < (cut n).r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hne (A.q_smooth 0).continuous.continuousOn
  rw [A.body_eq] at h
  filter_upwards [tendsto_r.eventually (lt_mem_nhds (show A.q 0 x < 1 from h hx))]
    with n hn y hy
  exact lt_of_le_of_lt (hm hy) hn

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
