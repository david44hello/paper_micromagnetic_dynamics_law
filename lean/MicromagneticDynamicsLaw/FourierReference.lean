-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherPoisson
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierIdentification

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-- A bounded function cannot have a translate difference equal to a
nonzero constant modulo L². The proof telescopes the translates. -/
theorem constant_increment {H v : Point L → ℝ} {B a c : ℝ}
    (hb : ∀ᵐ p ∂μ L, |H p| ≤ B) (hv : MemLp v 2 (μ L))
    (he : ∀ᵐ p ∂μ L, H (shift a p) - H p - v p = c) : c = 0 := by
  have hstep (n : ℕ) : ∃ w : Point L → ℝ, MemLp w 2 (μ L) ∧
      ∀ᵐ p ∂μ L, H (shift (n * a) p) - H p - w p = n * c := by
    induction n with
    | zero => exact ⟨0, MemLp.zero, Eventually.of_forall fun p => by simp⟩
    | succ n ih =>
      obtain ⟨w, hw, h⟩ := ih
      refine ⟨fun p => w p + v (shift (n * a) p),
        hw.add (hv.comp_measurePreserving (shift_mp _ _)), ?_⟩
      filter_upwards [h, (shift_mp (transverse L) (n * a)).quasiMeasurePreserving.ae he]
        with p hp hq
      have h' : shift ((↑(n+1) : ℝ) * a) p = shift a (shift (n * a) p) := by
        simp [add_mul, add_assoc]
      rw [h', Nat.cast_add, Nat.cast_one]
      linarith
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * B / |c|)
  have hp : 0 < (n : ℝ) * |c| - 2 * B :=
    sub_pos.mpr ((div_lt_iff₀ (abs_pos.mpr hn)).mp hn')
  obtain ⟨w, hw, he'⟩ := hstep n
  apply hp.ne'
  apply L2_constant (L := L)
  refine hw.of_le aestronglyMeasurable_const ?_
  filter_upwards [he', hb, (shift_mp (transverse L) (n * a)).quasiMeasurePreserving.ae hb]
    with p h₁ h₂ h₃
  rw [Real.norm_eq_abs, abs_of_pos hp, Real.norm_eq_abs]
  have hx := abs_sub (H (shift (n * a) p) - H p) (w p)
  rw [h₁, abs_mul, Nat.abs_cast] at hx
  linarith [abs_sub (H (shift (n * a) p)) (H p)]

/-- Hypotheses on the reference field on the entire cylinder. The curl
condition is the scalar x,z distributional equation for a gradient. -/
structure ReferenceField (H : Point L → Spin) : Prop where
  measurable : AEStronglyMeasurable H (μ L)
  bounded : ∃ C : ℝ, ∀ᵐ p ∂μ L, ‖H p‖ ≤ C
  uniform : ∀ t : ℝ, ∀ᵐ p ∂μ L, H (side L t p) = H p
  lateral : ∀ᵐ p ∂μ L, H p 1 = 0
  curl : ∀ φ ψ : AxisTest,
    (∫ p, tensor φ.val (deriv ψ.val) p * H p 0 ∂μ L) =
      ∫ p, tensor (deriv φ.val) ψ.val p * H p 2 ∂μ L

theorem ReferenceField.shifted {H : Point L → Spin} (hH : ReferenceField H) (a : ℝ) :
    ReferenceField (H ∘ shift a) where
  measurable := hH.measurable.comp_measurePreserving (shift_mp _ _)
  bounded := by
    obtain ⟨C,h⟩ := hH.bounded
    exact ⟨C, (shift_mp _ _).quasiMeasurePreserving.ae h⟩
  uniform t := (shift_mp _ _).quasiMeasurePreserving.ae (hH.uniform t)
  lateral := (shift_mp _ _).quasiMeasurePreserving.ae hH.lateral
  curl φ ψ := by
    have he := hH.curl (φ.move (-a)) ψ
    rw [← integral_shift _ a, ← integral_shift _ a
        (fun p => tensor (deriv (φ.move (-a)).val) ψ.val p * H p 2)] at he
    simp only [tensor, AxisTest.deriv_move, shift_apply, add_neg_cancel_right] at he
    simp only [AxisTest.move, add_neg_cancel_right] at he
    exact he

theorem ReferenceField.mult {H : Point L → Spin} (hH : ReferenceField H)
    {g : Point L → ℝ} (hg : Integrable g (μ L)) (i : Fin 3) :
    Integrable (fun p => g p * H p i) (μ L) := by
  obtain ⟨C,h⟩ := hH.bounded
  refine hg.mul_bdd (c := C) (hH.measurable.eval_piLp i) ?_
  filter_upwards [h] with p hp using (PiLp.norm_apply_le _ _).trans hp

theorem tensor_int (L : ℝ) [Fact (0 < L)] {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) : Integrable (tensor f g) (μ L) :=
  hf.mul_prod (hg.comp_snd _)

theorem AxisTest.int (u : AxisTest) : Integrable u.val :=
  u.reg.continuous.integrable_of_hasCompactSupport u.supp

theorem AxisTest.dint (u : AxisTest) : Integrable (deriv u.val) :=
  (u.reg.continuous_deriv (by simp)).integrable_of_hasCompactSupport u.supp.deriv

def residual (H : Point L → Spin) (a : ℝ) (w : Ext L) (p : Point L) :=
  H (shift a p) - H p - w p

theorem residual_pair {H : Point L → Spin} (hH : ReferenceField H) (a : ℝ) (w : Ext L)
    {f g : ℝ → ℝ} (hi : Integrable f) (hj : Integrable g) (hf : MemLp f 2)
    (hg : MemLp g 2) (i : Fin 3) :
    Integrable (fun p => tensor f g p * residual H a w p i) (μ L) ∧
    (∫ p, tensor f g p * residual H a w p i ∂μ L) =
      (∫ p, tensor f g p * (H ∘ shift a) p i ∂μ L) -
      (∫ p, tensor f g p * H p i ∂μ L) - (∫ p, tensor f g p * w p i ∂μ L) := by
  have h₁ := (hH.shifted a).mult (tensor_int L hi hj) i
  have h₂ := hH.mult (tensor_int L hi hj) i
  have h₃ := cut_pair hf hg w i
  simp only [residual, PiLp.sub_apply, mul_sub]
  exact ⟨(h₁.sub h₂).sub h₃, (integral_sub (h₁.sub h₂) h₃).trans
    (congrArg (fun x : ℝ => x - _) (integral_sub h₁ h₂))⟩

theorem residual_curl {H : Point L → Spin} (hH : ReferenceField H) (a : ℝ) {w : Ext L}
    (hw : w ∈ gradients L) (φ ψ : AxisTest) :
    (∫ p, tensor φ.val (deriv ψ.val) p * residual H a w p 0 ∂μ L) =
      ∫ p, tensor (deriv φ.val) ψ.val p * residual H a w p 2 ∂μ L := by
  rw [(residual_pair hH a w φ.int ψ.dint φ.mem ψ.dmem 0).2,
    (residual_pair hH a w φ.dint ψ.int φ.dmem ψ.mem 2).2, hH.curl,
    (hH.shifted a).curl, curl_test φ ψ w hw]

/-- The two divergence terms necessary to test a normal increment. -/
def DivergenceFree (v : Point L → Spin) : Prop :=
  ∀ φ ψ : AxisTest,
    (∫ p, tensor (deriv φ.val) ψ.val p * v p 0 ∂μ L) +
    (∫ p, tensor φ.val (deriv ψ.val) p * v p 2 ∂μ L) = 0

theorem residual_harmonic {H : Point L → Spin} (hH : ReferenceField H) (a : ℝ) {w : Ext L}
    (hw : w ∈ gradients L) (hv : DivergenceFree (residual H a w))
    (i : Fin 3) (hi : i = 0 ∨ i = 2) (φ ψ : Probe) :
    (∫ p, testValue φ ψ p * residual H a w p i ∂μ L) = 0 := by
  simp only [testValue, add_mul]
  refine (integral_add (residual_pair hH a w φ.first.dint ψ.axis.int φ.first.dmem
    ψ.axis.mem i).1 (residual_pair hH a w φ.axis.int ψ.first.dint φ.axis.mem
    ψ.first.dmem i).1).trans ?_
  rcases hi with rfl | rfl
  · have h := hv φ.first ψ.axis
    have hc := residual_curl hH a hw φ.axis ψ.first
    simp only [Probe.first, Probe.axis] at h hc ⊢
    rwa [hc]
  · have h := hv φ.axis ψ.first
    have hc := residual_curl hH a hw φ.first ψ.axis
    simp only [Probe.first, Probe.axis] at h hc ⊢
    rwa [← hc]

theorem residual_vanish (hl : Liouville L) {H : Point L → Spin} (hH : ReferenceField H)
    (a : ℝ) {w : Ext L} (hw : w ∈ gradients L) (hy : ∀ t, moveY L t w = w)
    (hv : DivergenceFree (residual H a w)) :
    ∀ᵐ p ∂μ L, H (shift a p) - H p = w p := by
  have hcoord (i : Fin 3) : ∀ᵐ p ∂μ L, residual H a w p i = 0 := by
    by_cases hi : i = 1
    · subst i
      filter_upwards [hH.lateral, (hH.shifted a).lateral, uniform_grad_y_zero hw hy]
        with p h₁ h₂ h₃
      simp only [residual, PiLp.sub_apply, h₁, show H (shift a p) 1 = 0 from h₂, h₃, sub_zero]
    have hh := residual_harmonic hH a hw hv i (by omega)
    have hm : AEStronglyMeasurable (fun p => residual H a w p i) (μ L) :=
      ((((hH.shifted a).measurable.sub hH.measurable).sub
        (Lp.aestronglyMeasurable w)).eval_piLp i)
    have hU : UniformY (fun p => residual H a w p i) := by
      intro t
      filter_upwards [(hH.shifted a).uniform t, hH.uniform t, projected_uniform hy i t]
        with p h₁ h₂ h₃
      simp only [Function.comp_apply] at h₁
      simp only [residual, PiLp.sub_apply, h₁, h₂, h₃]
    obtain ⟨B, hb⟩ := hH.bounded
    have hb' : ∀ᵐ p ∂μ L, |H p i| ≤ B := by
      filter_upwards [hb] with p hp
      exact (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ _).trans hp)
    have hg : ∀ᵐ p ∂μ L, |residual H a w p i| ≤ B + B + |w p i| := by
      filter_upwards [hb', (shift_mp (transverse L) a).quasiMeasurePreserving.ae hb']
        with p h₁ h₂
      simp only [residual, PiLp.sub_apply]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₂ h₁)) le_rfl)
    obtain ⟨c,hc⟩ := hl _ hm hU ⟨_, _, (Lp.memLp w).eval_piLp i, hg⟩ hh
    have he : c = 0 := constant_increment (a := a) (H := fun p => H p i) hb'
      ((Lp.memLp w).eval_piLp i) hc
    rwa [he] at hc
  filter_upwards [ae_all_iff.mpr hcoord] with p hp
  apply sub_eq_zero.mp
  ext i
  exact hp i

/-- The actual test family contains the y-independent products as tests,
so their induction pairings are available even for infinite-energy data. -/
def ContainsProducts (X : TestSpace (transverse L)) : Prop :=
  ∀ φ ψ : AxisTest, (grad_uniform_mem L φ ψ).toLp _ ∈ X.gradients

def responseStep {h : ℝ} (P : Profile (sectionMeasure L h)) (M a : ℝ) : Ext L :=
  (-M) • (cylinder L h).P (P.reference.step a)

theorem step_mem {h : ℝ} (P : Profile (sectionMeasure L h)) (M a : ℝ) :
    responseStep P M a ∈ gradients L :=
  (gradients L).smul_mem _ ((gradients L).orthogonalProjectionOnto
    ((Cylinder.slab L h).Z (P.reference.step a))).property

theorem step_uniform {h : ℝ} (P : Profile (sectionMeasure L h)) (M a t : ℝ) :
    moveY L t (responseStep P M a) = responseStep P M a := by
  let B := Cylinder.slab L h
  let r := P.reference
  have he : moveY L t (B.Z (r.step a)) = B.Z (r.step a) := by
    apply Lp.ext
    filter_upwards [moveY_ae t (B.Z (r.step a)), B.extend_step r a,
      (side_mp t).quasiMeasurePreserving.ae (B.extend_step r a)] with p hp h₁ h₂
    rw [hp, h₁, h₂]
    by_cases hq : p ∈ B.film
    · rw [indicator_of_mem (show shift a (side L t p) ∈ B.film from ⟨trivial,trivial,hq.2.2⟩),
        indicator_of_mem (show side L t p ∈ B.film from ⟨trivial,trivial,hq.2.2⟩),
        indicator_of_mem (show shift a p ∈ B.film from hq), indicator_of_mem hq]
      rfl
    · have hx : side L t p ∉ B.film := fun hp => hq ⟨trivial,trivial,hp.2.2⟩
      rw [indicator_of_notMem (show shift a (side L t p) ∉ B.film from hx),
        indicator_of_notMem hx, indicator_of_notMem (show shift a p ∉ B.film from hq),
        indicator_of_notMem hq]
  change moveY L t ((-M) • (gradients L).starProjection (B.Z (r.step a))) = _
  rw [map_smul, ← moveY_commute, he]
  rfl

theorem step_divergence {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {X : TestSpace (transverse L)} (hx : ContainsProducts X)
    {H : Point L → Spin} (hH : ReferenceField H)
    (hd : X.Solenoidal ((Cylinder.slab L h).induction P.reference.r H M))
    (a : ℝ) : DivergenceFree (residual H a (responseStep P M a)) := by
  intro φ ψ
  let B := Cylinder.slab L h
  let r := P.reference
  let F := B.induction r.r H M
  let u := B.Z (r.step a)
  let w := responseStep P M a
  let g := (grad_uniform_mem L φ ψ).toLp _
  have hg : g ∈ gradients L := generated_mem (product_mem L φ ψ)
  have ho : ⟪M • u + w, g⟫ = 0 := by
    have ht := Submodule.starProjection_inner_eq_zero u g hg
    change ⟪M • u + -M • (gradients L).starProjection u, g⟫ = _
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, real_inner_smul_left, ht, mul_zero]
  obtain ⟨h₁, e₁⟩ := X.solenoidal_shift hd a g (hx φ ψ)
  obtain ⟨h₂, e₂⟩ := hd g (hx φ ψ)
  have h₃ := L2.integrable_inner (𝕜 := ℝ) (M • u + w) g
  have he : (∫ p, ⟪residual H a w p, g p⟫ ∂μ L) = 0 := by
    calc
      _ = ∫ p, (⟪F (shift a p), g p⟫ - ⟪F p, g p⟫) - ⟪(M • u + w) p, g p⟫ ∂μ L := by
        apply integral_congr_ae
        filter_upwards [B.extend_step r a, Lp.coeFn_add (M • u) w,
          Lp.coeFn_smul M u] with p hp hq hk
        change u p = _ at hp
        rw [hq, Pi.add_apply, hk, Pi.smul_apply, hp, ← inner_sub_left, ← inner_sub_left]
        unfold residual F Slab.induction
        rw [smul_sub]
        congr 1
        abel
      _ = _ := by
        refine (integral_sub (h₁.sub h₂) h₃).trans ?_
        simp only [Pi.sub_apply]
        rw [integral_sub h₁ h₂, e₁, e₂, ← L2.inner_def, ho]
        simp
  refine Eq.trans ?_ he
  rw [← integral_add (residual_pair hH a w φ.dint ψ.int φ.dmem ψ.mem 0).1
    (residual_pair hH a w φ.int ψ.dint φ.mem ψ.dmem 2).1]
  apply integral_congr_ae
  filter_upwards [(grad_uniform_mem L φ ψ).coeFn_toLp] with p hp
  change g p = _ at hp
  rw [hp]
  simp [grad, tensor, PiLp.inner_apply, Fin.sum_univ_succ]

/-- Identification on the entire exterior, not just inside the slab. -/
theorem step_identification (hl : Liouville L) {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {X : TestSpace (transverse L)} (hx : ContainsProducts X)
    {H : Point L → Spin} (hH : ReferenceField H)
    (hd : X.Solenoidal ((Cylinder.slab L h).induction P.reference.r H M))
    (a : ℝ) :
    ∀ᵐ p ∂μ L, H (shift a p) - H p = responseStep P M a p :=
  residual_vanish hl hH a (step_mem P M a) (step_uniform P M a) (step_divergence hx hH hd a)

/-- Exactly the exterior membership hypothesis used in periodic Noether. -/
theorem reference_gradient (hl : Liouville L) {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {X : TestSpace (transverse L)} (hX : Realizes X) (hx : ContainsProducts X)
    {H : Point L → Spin} (hH : ReferenceField H)
    (hd : X.Solenoidal ((Cylinder.slab L h).induction P.reference.r H M))
    (a : ℝ) :
    ∃ d ∈ X.gradientSpace, ∀ᵐ p ∂μ L, H (shift a p) - H p = d p := by
  exact ⟨responseStep P M a, (show X.gradientSpace = gradients L from hX).symm ▸
    step_mem P M a, step_identification hl hx hH hd a⟩

theorem poisson_difference (hl : Liouville L) {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {X : TestSpace (transverse L)} (hX : Realizes X) (hx : ContainsProducts X)
    {H : Point L → Spin} (hH : ReferenceField H)
    (hr : ∀ᵐ p ∂cyl (sectionMeasure L h), H p = P.H p)
    (hd : X.Solenoidal ((Cylinder.slab L h).induction P.reference.r H M)) :
    X.PoissonDifference (Cylinder.slab L h) P.reference M :=
  X.difference_of_reference _ _ _ H hr (reference_gradient hl hX hx hH hd) hd

end Periodic

end MicromagneticDynamicsLaw.Fourier
