-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierNormalize

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

open scoped ContDiff

open TestFamily (axis cover partialD)

def mirrorTest (g : Test L) : Test L where
  val := g.val ∘ flipX
  smooth := by
    let R := fun p : TestFamily.Chart => (-p.1,p.2.1,p.2.2)
    have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
    change ContDiff ℝ ∞ ((g.val ∘ TestFamily.cover L) ∘ R)
    exact ContDiff.comp g.smooth hr
  compact := g.compact.comp_homeomorph
    ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl _))
  inside _ _ := trivial

omit [Fact (0 < L)] in
theorem mirror_diff (g : Test L) (i : Fin 3) (p : Point L) :
    ((mirrorTest g).diff i).val p =
      if i = 0 then -(g.diff i).val (flipX p) else (g.diff i).val (flipX p) := by
  have ht (t : ℝ) : flipX (p + cover L (t • axis i)) =
      flipX p + cover L ((if i = 0 then -t else t) • axis i) := by
    fin_cases i <;> ext <;> simp [axis, cover, add_comm]
  change partialD _ (g.val ∘ flipX) p = _
  simp only [partialD, Function.comp_apply, ht]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    simpa [TestFamily.Test.diff] using (g.smooth.negative (axis 0) (flipX p) 0).deriv
  · simp only [hi, ↓reduceIte]; rfl

def mirrorValue (v : Spin) : Spin := !₂[v 0,-v 1,-v 2]

def mirrorField (H : Point L → Spin) (p : Point L) := mirrorValue (H (flipX p))

theorem mirror_norm (v : Spin) : ‖mirrorValue v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [mirrorValue, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]

theorem local_mirror {f : Point L → ℝ} (hf : LocallyIntegrable f (μ L)) :
    LocallyIntegrable (f ∘ flipX) (μ L) := by
  rw [locallyIntegrable_iff] at *
  intro K hK
  have hC : Continuous (flipX : Point L → Point L) :=
    (continuous_fst.neg.prodMk continuous_snd)
  have mp := (flipX_mp (transverse L)).restrict_preimage_emb
    flipX.measurableEmbedding (flipX '' K)
  rw [Set.preimage_image_eq _ flipX.injective] at mp
  exact (mp.integrable_comp_emb flipX.measurableEmbedding).mpr (hf _ (hK.image hC))

theorem Potential.mirror {H : Point L → Spin} (h : Potential H) : Potential (mirrorField H) := by
  obtain ⟨C,hc⟩ := h.bounded
  have hb : ∀ᵐ p ∂μ L, ‖mirrorField H p‖ ≤ C := by
    filter_upwards [(flipX_mp (transverse L)).quasiMeasurePreserving.ae hc] with p hp
    rw [mirrorField, mirror_norm]
    exact hp
  refine ⟨?_, ⟨C,hb⟩, ?_⟩
  · have hm : Continuous mirrorValue := by
      change Continuous ((WithLp.toLp 2 : (Fin 3 → ℝ) → Spin) ∘
        (fun v : Spin => ![v 0,-v 1,-v 2]))
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    refine (continuous_const (y := C)).locallyIntegrable.mono
      (hm.comp_aestronglyMeasurable (h.localInt.aestronglyMeasurable.comp_measurePreserving
        (flipX_mp (transverse L)))) ?_
    exact hb.mono fun _ hp => hp.trans (le_abs_self _)
  obtain ⟨U,hU,he⟩ := h.potential
  refine ⟨-(U ∘ flipX), (local_mirror hU).neg, ?_⟩
  intro g i
  have hx := he (mirrorTest g) i
  rw [← (flipX_mp (transverse L)).integral_comp'
    (fun p => mirrorField H p i * g.val p), ← (flipX_mp (transverse L)).integral_comp'
      (fun p => (-(U ∘ flipX)) p * (g.diff i).val p)]
  simp only [mirror_diff] at hx
  fin_cases i <;>
    simp [mirrorTest, mirrorField, mirrorValue, integral_neg] at hx ⊢ <;>
    linarith

/-- Test pairing with a bounded vector field. -/
def pairs (H : Point L → Spin) (g : Test L) : ℝ :=
  ∫ p, ⟪H p,g.vector p⟫ ∂μ L

theorem pairs_eq {H : Point L → Spin} (h : Potential H) (g : Test L) :
    pairs H g = ∑ i, ∫ p, H p i * (g.diff i).val p ∂μ L := by
  rw [pairs, ← integral_finsetSum _ (fun i _ => h.test_int (g.diff i) i)]
  apply integral_congr_ae
  filter_upwards with p
  simp [PiLp.inner_apply, TestFamily.Test.vector, mul_comm]

theorem pairs_mirror (H : Point L → Spin) (g : Test L) :
    pairs (mirrorField H) g = -pairs H (mirrorTest g) := by
  rw [pairs, pairs, ← (flipX_mp (transverse L)).integral_comp'
    (fun p => ⟪mirrorField H p,g.vector p⟫), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  simp [mirrorField, mirrorValue, PiLp.inner_apply, Fin.sum_univ_three,
    TestFamily.Test.vector, mirror_diff]
  ring

/-- The unscaled perpendicular magnetization in the field equation. -/
def normalCharge (m : Magnet) (h : ℝ) (p : Point L) :=
  (Ioo (-h/2) (h/2)).indicator (fun _ => m.z p.1) p.2.2

/-- Equivalence of the full induction pairing and the normal-source
pairing, allowing for the divergence-free y component. -/
theorem induction_test {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Potential H) (g : Test L) :
    let F := (Cylinder.slab L h).induction (fun p => m.r p.1) H M
    let w := g.gradient (transverse L)
    Integrable (fun p => ⟪F p,w p⟫) (μ L) ∧
    (∫ p, ⟪F p,w p⟫ ∂μ L) = pairs H g +
      M * ∫ p, normalCharge m h p * (g.diff 2).val p ∂μ L := by
  intro F w
  let B := Cylinder.slab L h
  let r := fun p : Point L => m.r p.1
  let a (i : Fin 3) (p : Point L) :=
    (Ioo (-h/2) (h/2)).indicator (fun _ => m.r p.1 i) p.2.2
  have ha (i : Fin 3) (p : Point L) : B.film.indicator r p i = a i p := by
    simp [a, indicator, B, Cylinder.slab, Slab.film, r]
    split <;> simp
  have hi (i : Fin 3) : Integrable (fun p => a i p * (g.diff i).val p) (μ L) := by
    have he : AEStronglyMeasurable (a i) (μ L) := by
      have hv : Measurable (B.film.indicator r) :=
        (m.cont.measurable.comp measurable_fst).indicator B.film_meas
      have he' : a i = fun p => B.film.indicator r p i := (funext (ha i)).symm
      rw [he']
      exact hv.aestronglyMeasurable.eval_piLp i
    apply ((g.diff i).smooth.continuous.integrable_of_hasCompactSupport
      (g.diff i).compact).bdd_mul (c := 1) he
    filter_upwards with p
    unfold a
    by_cases hp : p.2.2 ∈ Ioo (-h/2) (h/2)
    · rw [indicator_of_mem hp]
      exact (PiLp.norm_apply_le _ _).trans_eq (m.unit _)
    · simp [hp]
  have hz := y_pair_zero g (fun x z => (Ioo (-h/2) (h/2)).indicator
    (fun _ => m.r x 1) z) (hi 1)
  change (∫ p, a 1 p * (g.diff 1).val p ∂μ L) = 0 at hz
  let A := fun p => ⟪H p,g.vector p⟫
  have hiA : Integrable A (μ L) := by
    have he : A = fun p => ∑ i, H p i * (g.diff i).val p := by
      ext p; simp [A, TestFamily.Test.vector, PiLp.inner_apply, mul_comm]
    rw [he]
    exact integrable_finsetSum _ fun i _ => D.test_int _ _
  have hv : Integrable (fun p => a 1 p * (g.diff 1).val p + a 2 p * (g.diff 2).val p) (μ L) :=
    (hi 1).add (hi 2)
  have hx : a 0 = 0 := by ext p; simp [a, m.r_x]
  have eq : (fun p => ⟪F p,w p⟫) =ᵐ[μ L]
      (fun p => A p + M * (a 1 p * (g.diff 1).val p + a 2 p * (g.diff 2).val p)) := by
    filter_upwards [g.gradient_ae (ν := transverse L)] with p hp
    symm
    unfold F w
    rw [hp, Slab.induction, inner_add_left, real_inner_smul_left]
    change A p + _ = A p + M * ⟪B.film.indicator r p,g.vector p⟫
    simp only [PiLp.inner_apply, Fin.sum_univ_three, ha, hx, Pi.zero_apply,
      TestFamily.Test.vector, Real.inner_apply]
    ring
  refine ⟨(hiA.add (hv.const_mul M)).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_add hiA (hv.const_mul M), integral_const_mul,
    integral_add (hi 1) (hi 2), hz, zero_add]
  rfl

theorem Maxwell.normal_equation {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) (g : Test L) :
    pairs H g = -M * ∫ p, normalCharge m h p * (g.diff 2).val p ∂μ L := by
  have he := (D.sol (g.gradient _) ((gen_iff _).mpr ⟨g,rfl⟩)).2
  have hz := (induction_test (m := m) (h := h) (M := M) D.potential g).2.symm.trans he
  exact (eq_neg_of_add_eq_zero_left hz).trans (neg_mul _ _).symm

theorem Maxwell.mirror_eq {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) (g : Test L) : pairs (mirrorField H) g = pairs H g := by
  rw [pairs_mirror, D.normal_equation, D.normal_equation]
  have he : (∫ p, normalCharge m h p * ((mirrorTest g).diff 2).val p ∂μ L) =
      -(∫ p, normalCharge m h p * (g.diff 2).val p ∂μ L) := by
    rw [← (flipX_mp (transverse L)).integral_comp'
        (fun p => normalCharge m h p * (g.diff 2).val p), ← integral_neg]
    apply integral_congr_ae
    filter_upwards with p
    have hn : normalCharge m h (flipX p) = -normalCharge m h p := by
      simp [normalCharge, Magnet.z, m.r_z, indicator]
      split <;> simp
    rw [hn, mirror_diff]
    simp
  rw [he]
  ring

theorem potential_constant {F G : Point L → Spin} (hF : Potential F) (hG : Potential G)
    (he : ∀ g : Test L, pairs F g = pairs G g) (k : Fin 3) :
    ∃ c : ℝ, ∀ᵐ p ∂μ L, F p k - G p k = c := by
  have hm := (hF.localInt.aestronglyMeasurable.eval_piLp k).sub
    (hG.localInt.aestronglyMeasurable.eval_piLp k)
  obtain ⟨A,hA⟩ := hF.bounded
  obtain ⟨B,hB⟩ := hG.bounded
  apply cylinder_liouville L _ hm
  · refine ⟨A+B, ?_⟩
    filter_upwards [hA,hB] with p hp hq
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add ((PiLp.norm_apply_le _ _).trans hp)
      ((PiLp.norm_apply_le _ _).trans hq))
  intro g
  have h := he (g.diff k)
  rw [pairs_eq hF, pairs_eq hG] at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (hF.test_int _ _) (hG.test_int _ _), hF.curl (g.diff i) k i,
    hG.curl (g.diff i) k i, g.mixed i k]

theorem ae_constant_limit {f : ℝ → ℝ} {c : ℝ} (ht : Tendsto f atTop (𝓝 0))
    (ha : ∀ᵐ x, f x = c) : c = 0 := by
  by_contra hc
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (eventually_ne_nhds (Ne.symm hc)))
  obtain ⟨x,hx,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioi R) ≠ 0 by simp) (ae_restrict_of_ae ha)
  exact (hR x (mem_Ioi.mp hx).le) h

/-- Equality of bounded weak gradient fields from agreement of divergence
and the positive-end normalization. The negative end is unnecessary here. -/
theorem normalized_unique {F G : Point L → Spin} (hF : Potential F) (hG : Potential G)
    (he : ∀ g : Test L, pairs F g = pairs G g)
    {limit : AddCircle L × ℝ → Spin}
    (hf : ∀ᵐ s ∂transverse L, Tendsto (fun x => F (x,s)) atTop (𝓝 (limit s)))
    (hg : ∀ᵐ s ∂transverse L, Tendsto (fun x => G (x,s)) atTop (𝓝 (limit s))) :
    F =ᵐ[μ L] G := by
  have h (i : Fin 3) : ∀ᵐ p ∂μ L, F p i = G p i := by
    obtain ⟨c,hc⟩ := potential_constant hF hG he i
    have ha : ∀ᵐ s ∂transverse L, ∀ᵐ x : ℝ, F (x,s) i - G (x,s) i = c :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hc)
    obtain ⟨s,hs,ht,hu⟩ := (ha.and (hf.and hg)).exists
    have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (limit s)
    have h₂ : Tendsto (fun x => F (x,s) i - G (x,s) i) atTop (𝓝 0) := by
      simpa using (h₁.comp ht).sub (h₁.comp hu)
    rw [ae_constant_limit h₂ hs] at hc
    exact hc.mono fun _ h => sub_eq_zero.mp h
  filter_upwards [ae_all_iff.mpr h] with p hp
  ext i; exact hp i

theorem Maxwell.unique {m : Magnet} {h M : ℝ} {F G : Point L → Spin}
    (D : Maxwell m h M F) (E : Maxwell m h M G) : F =ᵐ[μ L] G :=
  normalized_unique D.potential E.potential (fun g =>
    (D.normal_equation g).trans (E.normal_equation g).symm) D.right E.right

theorem mirror_end (h M z : ℝ) : mirrorValue (-endField h M z) = endField h M z := by
  by_cases hz : z ∈ Ioo (-h/2) (h/2)
  · ext i; fin_cases i <;> simp [mirrorValue,endField,hz,ez]
  · ext i; fin_cases i <;> simp [mirrorValue,endField,hz]

/-- Reflecting the scalar potential by U ↦ −U(−x,y,z) preserves the
physical normalization. The longitudinal field is even and the other
two components are odd. -/
theorem Maxwell.parity {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) : mirrorField H =ᵐ[μ L] H := by
  refine normalized_unique D.potential.mirror D.potential D.mirror_eq ?_ D.right
  filter_upwards [D.left] with s hs
  have hc : Continuous mirrorValue := by
    change Continuous ((WithLp.toLp 2 : (Fin 3 → ℝ) → Spin) ∘
      (fun v : Spin => ![v 0,-v 1,-v 2]))
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have ht := (hc.tendsto _).comp (hs.comp tendsto_neg_atTop_atBot)
  rw [mirror_end] at ht
  exact ht

theorem Maxwell.odd_z {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) : ∀ᵐ p ∂μ L, H (flipX p) 2 = -H p 2 := by
  filter_upwards [D.parity] with p hp
  have he := congrArg (fun v : Spin => v 2) hp
  change - H (flipX p) 2 = H p 2 at he
  linarith

/-- Construction of the genuine Noether profile. The interior L² and
both parity fields are theorems about the normalized physical solution. -/
def Maxwell.profile {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) (hh : 0 < h) : Profile (sectionMeasure L h) where
  r := m.r
  cont := m.cont
  unit := m.unit
  r_x := m.r_x
  r_z := m.r_z
  L := m.width
  positive := m.positive
  left := m.left
  right := m.right
  H := H
  meas := (Cylinder.slab L h).inside_eq.symm ▸
    D.potential.localInt.aestronglyMeasurable.restrict
  bound := D.potential.bounded.choose
  bdd := (Cylinder.slab L h).restrict_ae D.potential.bounded.choose_spec
  H_x := D.interior_L2 hh
  H_y := (Cylinder.slab L h).restrict_ae D.reference.lateral
  H_z := (Cylinder.slab L h).restrict_ae D.odd_z

/-- Instantiation with the actual TestFamily projection. -/
def Maxwell.model {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) (hh : 0 < h) (hM : 0 < M) : Model L h where
  P := D.profile hh
  X := TestFamily.exterior L
  realizes := rfl
  products := product_mem L
  M := M
  positive := hM
  H := H
  field := D.reference
  inside := Eventually.of_forall fun _ => rfl
  sol := D.sol
  reg := m.reg
  compact := m.deriv_compact

end Periodic

end MicromagneticDynamicsLaw.Fourier
