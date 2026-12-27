-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierPhysical
public import MicromagneticDynamicsLaw.FourierUniqueness

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-- Weak scalar potential for the physical field, with the factor −M
absorbed in the scalar. No curl condition is needed as a separate input. -/
structure Potential (H : Point L → Spin) : Prop where
  localInt : LocallyIntegrable H (μ L)
  bounded : ∃ C : ℝ, ∀ᵐ p ∂μ L, ‖H p‖ ≤ C
  potential : ∃ U : Point L → ℝ, LocallyIntegrable U (μ L) ∧
    ∀ (g : Test L) (i : Fin 3),
      (∫ p, H p i * g.val p ∂μ L) = -(∫ p, U p * (g.diff i).val p ∂μ L)

theorem Potential.curl {H : Point L → Spin} (hH : Potential H) (g : Test L) (i j : Fin 3) :
    (∫ p, H p i * (g.diff j).val p ∂μ L) = ∫ p, H p j * (g.diff i).val p ∂μ L := by
  obtain ⟨_,_,h⟩ := hH.potential
  rw [h _ _, h _ j, g.mixed]

theorem Potential.axial {H : Point L → Spin} (hH : Potential H)
    (φ ψ : AxisTest) :
    (∫ p, tensor φ.val (deriv ψ.val) p * H p 0 ∂μ L) =
      ∫ p, tensor (deriv φ.val) ψ.val p * H p 2 ∂μ L := by
  have h := hH.curl (productTest L φ ψ) 0 2
  simpa only [product_z, product_x, tensor, mul_comm (H _ _)] using h

theorem Potential.lateral_test {H : Point L → Spin} (hH : Potential H) (u v : AxisTest) :
    (∫ p, tensor u.val v.val p * H p 1 ∂μ L) = 0 := by
  obtain ⟨U,_,he⟩ := hH.potential
  have h := he (productTest L u v) 1
  have hz (p : Point L) : ((productTest L u v).diff 1).val p = 0 := by
    change (productTest L u v).vector p 1 = 0
    rw [product_grad]
    rfl
  simp only [hz, mul_zero, integral_zero, neg_zero, mul_comm (H _ _)] at h
  exact h

theorem Potential.test_int {H : Point L → Spin} (hH : Potential H)
    (g : Test L) (i : Fin 3) : Integrable (fun p => H p i * g.val p) (μ L) :=
  (hH.localInt.mono (hH.localInt.aestronglyMeasurable.eval_piLp i)
    (Eventually.of_forall fun p => PiLp.norm_apply_le (H p) i)).integrable_smul_right_of_hasCompactSupport
      g.smooth.continuous g.compact

theorem Potential.lateral {H : Point L → Spin} (hH : Potential H)
    (hY : UniformY (fun p => H p 1)) : ∀ᵐ p ∂μ L, H p 1 = 0 := by
  have hh (u v : Probe) : (∫ p, testValue u v p * H p 1 ∂μ L) = 0 := by
    have ht (a b : AxisTest) : Integrable (fun p => tensor a.val b.val p * H p 1) (μ L) := by
      simpa only [productTest, mul_comm (H _ _)] using hH.test_int (productTest L a b) 1
    let d₂ (g : Probe) := Probe.first g.first
    simp only [testValue, add_mul]
    refine (integral_add (ht (d₂ u) v) (ht u (d₂ v))).trans ?_
    rw [hH.lateral_test, hH.lateral_test, add_zero]
  obtain ⟨B,hb⟩ := hH.bounded
  have hM : AEStronglyMeasurable H (μ L) := hH.localInt.aestronglyMeasurable
  have hg : ∀ᵐ p ∂μ L, |H p 1| ≤ B + |(0 : Point L → ℝ) p| := by
    filter_upwards [hb] with p hp
    simpa using (PiLp.norm_apply_le (H p) 1).trans hp
  obtain ⟨c,hc⟩ := liouville L _ (hM.eval_piLp 1) hY ⟨_, _, MemLp.zero, hg⟩ hh
  let u : AxisTest := ⟨(bump 0).normed volume, (bump 0).contDiff_normed,
    (bump 0).hasCompactSupport_normed⟩
  have he := hH.lateral_test u u
  have hi : (∫ x, u.val x) = 1 := (bump 0).integral_normed
  have h : lateralLength L * ((1:ℝ)*1) * c = 0 := by
    rw [← hi, ← integral_prod_mul u.val u.val, ← Measure.volume_eq_prod,
      ← plane_pair L (fun p => u.val p.1 * u.val p.2), ← integral_mul_const]
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards [hc] with p hp
    rw [hp]; rfl
  have hne : lateralLength L ≠ 0 := measureReal_univ_ne_zero
  have hz := (mul_eq_zero.mp h).resolve_left (by simpa using hne)
  rwa [hz] at hc

theorem Potential.reference {H : Point L → Spin} (hH : Potential H)
    (hU : ∀ t : ℝ, ∀ᵐ p ∂μ L, H (side L t p) = H p) : ReferenceField H where
  measurable := hH.localInt.aestronglyMeasurable
  bounded := hH.bounded
  uniform := hU
  lateral := hH.lateral fun t => (hU t).mono fun _ hp => congrArg (fun v : Spin => v 1) hp
  curl := hH.axial

/-- Bounded harmonic uniqueness on the periodic cylinder. This statement
is proved in `cylinder_liouville` by separation of Fourier modes. -/
def CylinderLiouville (L : ℝ) [Fact (0 < L)] : Prop :=
  ∀ f : Point L → ℝ, AEStronglyMeasurable f (μ L) →
    (∃ C : ℝ, ∀ᵐ p ∂μ L, |f p| ≤ C) →
    (∀ g : Test L, ∑ i : Fin 3, (∫ p, f p * ((g.diff i).diff i).val p ∂μ L) = 0) →
    ∃ c : ℝ, ∀ᵐ p ∂μ L, f p = c

omit [Fact (0 < L)] in
theorem side_cancel (t : ℝ) (p : Point L) : side L (-t) (side L t p) = p := by
  change (p.1, p.2.1 + (t : AddCircle L) + ((-t : ℝ) : AddCircle L), p.2.2) = p
  simp

theorem side_test (t : ℝ) (H : Point L → ℝ) (g : Test L) :
    (∫ p, H (side L t p) * g.val p ∂μ L) =
    ∫ p, H p * (g.ymove (-t)).val p ∂μ L := by
  rw [← (side_mp t).integral_comp' (fun p => H p * (g.ymove (-t)).val p)]
  simp only [TestFamily.Test.ymove_val, side_cancel]

theorem Potential.curl_side {H : Point L → Spin} (hH : Potential H) (t : ℝ)
    (g : Test L) (i j : Fin 3) :
    (∫ p, H (side L t p) i * (g.diff j).val p ∂μ L) =
    ∫ p, H (side L t p) j * (g.diff i).val p ∂μ L := by
  rw [side_test t (fun p => H p i), side_test t (fun p => H p j)]
  simpa only [TestFamily.Test.ymove_diff, TestFamily.Test.ymove_val] using
    hH.curl (g.ymove (-t)) i j

theorem Potential.side_int {H : Point L → Spin} (hH : Potential H) (t : ℝ)
    (g : Test L) (i : Fin 3) :
    Integrable (fun p => H (side L t p) i * g.val p) (μ L) := by
  have hi := hH.test_int (g.ymove (-t)) i
  have he := ((side_mp t).integrable_comp hi.aestronglyMeasurable).mpr hi
  simpa only [Function.comp_def, TestFamily.Test.ymove_val, side_cancel] using he

theorem side_solenoidal {F : Point L → Spin}
    (hs : (TestFamily.exterior L).Solenoidal F) (t : ℝ) (g : Test L) :
    Integrable (fun p => ⟪F (side L t p), g.vector p⟫) (μ L) ∧
    (∫ p, ⟪F (side L t p), g.vector p⟫ ∂μ L) = 0 := by
  let w := g.ymove (-t)
  obtain ⟨hi,he⟩ := hs (w.gradient (transverse L)) ((gen_iff _).mpr ⟨w,rfl⟩)
  have hv : (fun p => ⟪F (side L t p), g.vector p⟫) =ᵐ[μ L]
      (fun p => ⟪F (side L t p), w.gradient (transverse L) (side L t p)⟫) := by
    filter_upwards [(side_mp t).quasiMeasurePreserving.ae
      (w.gradient_ae (ν := transverse L))] with p hp
    rw [hp]
    congr 1
    ext i
    change (g.diff i).val p = ((g.ymove (-t)).diff i).val _
    rw [TestFamily.Test.ymove_diff, side_cancel]
  exact ⟨(((side_mp t).integrable_comp hi.aestronglyMeasurable).mpr hi).congr hv.symm,
    (integral_congr_ae hv).trans (((side_mp t).integral_comp'
      (fun p => ⟪F p,w.gradient (transverse L) p⟫)).trans he)⟩

theorem side_div {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {H : Point L → Spin}
    (hd : (TestFamily.exterior L).Solenoidal
      ((Cylinder.slab L h).induction P.reference.r H M)) (t : ℝ) (g : Test L) :
    (∫ p, ⟪H (side L t p) - H p,g.vector p⟫ ∂μ L) = 0 := by
  let B := Cylinder.slab L h
  let F := B.induction P.reference.r H M
  obtain ⟨hi,he⟩ := side_solenoidal hd t g
  obtain ⟨hj,hf⟩ := side_solenoidal hd 0 g
  have heq (p : Point L) : H (side L t p) - H p = F (side L t p) - F (side L 0 p) := by
    rw [Cylinder.side_zero]
    have hr : B.film.indicator P.reference.r (side L t p) = B.film.indicator P.reference.r p := by
      by_cases hp : p ∈ B.film
      · rw [indicator_of_mem hp, indicator_of_mem (show side L t p ∈ B.film from
          ⟨trivial,trivial,hp.2.2⟩)]
        rfl
      rw [indicator_of_notMem hp, indicator_of_notMem (show side L t p ∉ B.film from
        fun h => hp ⟨trivial,trivial,h.2.2⟩)]
    unfold F Slab.induction
    rw [hr, add_sub_add_right_eq_sub]
  simp_rw [heq, inner_sub_left]
  exact (integral_sub hi hj).trans (by rw [he,hf,sub_zero])

/-- Lateral translates of the same physical source have a harmonic
field difference, component by component. -/
theorem side_harmonic {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {H : Point L → Spin} (hH : Potential H)
    (hd : (TestFamily.exterior L).Solenoidal
      ((Cylinder.slab L h).induction P.reference.r H M)) (t : ℝ) (k : Fin 3) (g : Test L) :
    ∑ i : Fin 3, (∫ p, (H (side L t p) k - H p k) *
      ((g.diff i).diff i).val p ∂μ L) = 0 := by
  let W (p : Point L) := H (side L t p) - H p
  have hi (b : Test L) (j : Fin 3) :
      Integrable (fun p => W p j * b.val p) (μ L) := by
    simp only [W, PiLp.sub_apply, sub_mul]
    exact (hH.side_int t b j).sub (hH.test_int b j)
  have hc (i : Fin 3) :
      (∫ p, (H (side L t p) k - H p k) * ((g.diff i).diff i).val p ∂μ L) =
      ∫ p, W p i * ((g.diff k).diff i).val p ∂μ L := by
    simp only [W, PiLp.sub_apply, sub_mul]
    rw [integral_sub (hH.side_int t _ _) (hH.test_int _ _),
      integral_sub (hH.side_int t _ _) (hH.test_int _ _), hH.curl_side t (g.diff i) k i,
      hH.curl (g.diff i) k i, g.mixed i k]
  simp_rw [hc]
  let b := g.diff k
  rw [Fin.sum_univ_three, ← integral_add (hi _ _) (hi _ _)]
  refine (integral_add ((hi (b.diff 0) 0).add (hi (b.diff 1) 1)) (hi (b.diff 2) 2)).symm.trans ?_
  refine Eq.trans ?_ (side_div hd t b)
  apply integral_congr_ae
  filter_upwards with p
  simp [W, PiLp.inner_apply, TestFamily.Test.vector, b, Fin.sum_univ_three, mul_comm]

theorem side_constant_zero {f : Point L → ℝ} {B t c : ℝ}
    (hb : ∀ᵐ p ∂μ L, |f p| ≤ B)
    (he : ∀ᵐ p ∂μ L, f (side L t p) - f p = c) : c = 0 := by
  have hstep (n : ℕ) : ∀ᵐ p ∂μ L, f (side L (n*t) p) - f p = (n : ℝ) * c := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => by simp
    | succ n ih =>
      filter_upwards [ih, (side_mp (L := L) (n*t)).quasiMeasurePreserving.ae he] with p hp hq
      have hi : side L t (side L (n*t) p) = side L (↑(n+1) * t) p := by
        change (p.1, p.2.1 + ((n*t : ℝ) : AddCircle L) + (t : AddCircle L), p.2.2) =
          (p.1, p.2.1 + ((↑(n+1)*t : ℝ) : AddCircle L), p.2.2)
        simp [add_mul, add_assoc]
      rw [hi, Nat.cast_add, Nat.cast_one] at hq
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * B / |c|)
  have hpos := (div_lt_iff₀ (abs_pos.mpr hn)).mp hn'
  obtain ⟨p,hp,h₁,h₂⟩ := ((hstep n).and (hb.and
    ((side_mp (L := L) (n*t)).quasiMeasurePreserving.ae hb))).exists
  have h := abs_sub (f (side L (n*t) p)) (f p)
  rw [hp,abs_mul,Nat.abs_cast] at h
  linarith

theorem Potential.uniform (hl : CylinderLiouville L) {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {H : Point L → Spin} (hH : Potential H)
    (hd : (TestFamily.exterior L).Solenoidal
      ((Cylinder.slab L h).induction P.reference.r H M)) (t : ℝ) :
    ∀ᵐ p ∂μ L, H (side L t p) = H p := by
  obtain ⟨B,hb⟩ := hH.bounded
  have hcoord (i : Fin 3) : ∀ᵐ p ∂μ L, H (side L t p) i = H p i := by
    have hm := hH.localInt.aestronglyMeasurable.eval_piLp i
    have hv : ∀ᵐ p ∂μ L, |H p i| ≤ B := by
      filter_upwards [hb] with p hp using
        (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ _).trans hp)
    have he : ∀ᵐ p ∂μ L, |H (side L t p) i - H p i| ≤ B + B := by
      filter_upwards [hv, (side_mp t).quasiMeasurePreserving.ae hv] with p hp hq using
        (abs_sub _ _).trans (add_le_add hq hp)
    obtain ⟨c,hc⟩ := hl _ ((hm.comp_measurePreserving (side_mp t)).sub hm) ⟨_,he⟩
      (side_harmonic hH hd t i)
    have hz := side_constant_zero (t := t) (f := fun p => H p i) hv hc
    rw [hz] at hc
    exact hc.mono fun _ h => sub_eq_zero.mp h
  filter_upwards [ae_all_iff.mpr hcoord] with p hp
  ext i; exact hp i

end Periodic

end MicromagneticDynamicsLaw.Fourier
