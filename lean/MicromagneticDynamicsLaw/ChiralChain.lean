-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ChiralChainSobolev
public import MicromagneticDynamicsLaw.DMIDensity

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ChiralChain

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace ContDiff

/-- General weighted scalar Sobolev coarea (Malý–Swanson–Ziemer, scalar
case, localized and weighted). This is the outside analytic input. It ranges
over all open sets and all precise local H¹ functions with their distributional
gradients. Its level variable runs over the whole real line. -/
def SobolevCoarea : Prop :=
  ∀ (U : Set Vec) (f : Vec → ℝ) (D : Vec → Vec), IsOpen U →
    H1Loc U f D → Precise U f → Published.WeightedCoarea U f (fun x => ‖D x‖) univ

variable {Ω : Set Vec} {u : Vec → ℝ} {G : Vec → Vec}

/-- Restrict the level integral to an interval containing the range. The
missing left endpoint has zero one-dimensional Lebesgue measure. -/
theorem restrict_levels {g d : Vec → ℝ} {a b : ℝ}
    (h : Published.WeightedCoarea Ω g d univ) (hr : ∀ x, g x ∈ Icc a b) :
    Published.WeightedCoarea Ω g d (Ioc a b) := by
  intro w hw hn hi
  obtain ⟨hi', he⟩ := h w hw hn hi
  refine ⟨hi'.mono_set (subset_univ _), he.trans ?_⟩
  rw [setIntegral_univ, restrict_Ioc_eq_restrict_Icc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hs : Ω ∩ {x | g x = t} = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun x hx => ht ((show g x = t from hx.2) ▸ hr x)
  rw [hs, setIntegral_empty]

/-- The complete substitution into scalar coarea. The right weight can
be any nonnegative measurable function integrable against the Jacobian. -/
theorem weighted_transform (coarea : SobolevCoarea) (ho : IsOpen Ω)
    (hu : MemLp u ⊤ (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (ha : WeakGradient Ω u G) (hp : Precise Ω u) :
    Published.WeightedCoarea Ω (Chiral.transform ∘ u)
      (fun x => Real.sqrt (1 - u x ^ 2) * ‖G x‖) (Ioc 0 (π/2)) := by
  have hs : H1Loc Ω u G := ⟨localL2_of_bounded hu, localL2_of_memLp hG, ha⟩
  have hprec := hp.comp (hu.locallyIntegrable le_top) transform_lipschitz
  have h := coarea Ω _ _ ho (hs.transform ho) hprec
  simp only [norm_transformedGrad] at h
  exact restrict_levels h (fun x => transform_range (u x))

variable {q : Spin (volume.restrict Ω)}

/-- The measured axial spin. -/
def axial (a : Axis q) (x : Vec) : ℝ := ⟪a.z, q.m x⟫

theorem axial_lipschitz (a : Axis q) : LipschitzWith 1 (fun m : Vec => ⟪a.z, m⟫) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← inner_sub_right, Real.norm_eq_abs, NNReal.coe_one, one_mul, dist_eq_norm]
  exact (abs_real_inner_le_norm a.z (x-y)).trans (by rw [a.unit, one_mul])

theorem axial_bounded (a : Axis q) : MemLp (axial a) ⊤ (volume.restrict Ω) := by
  refine memLp_top_of_bound ((axial_lipschitz a).continuous.comp_aestronglyMeasurable q.meas)
    1 ?_
  filter_upwards [q.unit] with x hx
  rw [axial, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm a.z (q.m x)).trans (by rw [a.unit, hx, one_mul])

theorem axial_precise (a : Axis q) (hp : Precise Ω q.m) : Precise Ω (axial a) := by
  have hm : MemLp q.m ⊤ (volume.restrict Ω) :=
    memLp_top_of_bound q.meas 1 (q.unit.mono fun _ h => h.le)
  exact hp.comp (hm.locallyIntegrable le_top) (axial_lipschitz a)

/-- The transformed gradient is integrable even on an infinite cell,
by the L² transverse mass of the spin and the L² spatial gradient. -/
theorem transformedGrad_integrable (a : Axis q) (grad : Field (volume.restrict Ω)) :
    IntegrableOn (transformedGrad (axial a) grad) Ω := by
  have hG := transformedGrad_memLp (axial_bounded a).aestronglyMeasurable (Lp.memLp grad)
  apply Integrable.mono ((Lp.memLp a.rot).norm.integrable_mul (Lp.memLp grad).norm)
    hG.aestronglyMeasurable
  filter_upwards [a.rot_sq_ae] with x hx
  rw [norm_transformedGrad, axial, ← hx, Real.sqrt_sq (norm_nonneg _)]
  exact le_abs_self _

/-- Orthogonal projection onto the physical x,y-plane. -/
def planar : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.id ℝ Vec -
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight DMI.z

theorem planar_apply (v : Vec) : planar v = !₂[v 0, v 1, 0] := by
  ext i
  fin_cases i <;> simp [planar, DMI.z]

theorem planar_le (v : Vec) : ‖planar v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, DMI.dot, DMI.dot, planar_apply]
  simp
  nlinarith [sq_nonneg (v 2)]

def planarField (grad : Field (volume.restrict Ω)) : Field (volume.restrict Ω) :=
  planar.compLp grad

theorem planarField_ae (grad : Field (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, planarField grad x = planar (grad x) :=
  planar.coeFn_compLp grad

/-- Both Jacobians from the paper, before and after projection. -/
theorem norm_planar_transformedGrad (u : Vec → ℝ) (G : Vec → Vec) (x : Vec) :
    ‖planar (transformedGrad u G x)‖ = Real.sqrt (1 - u x ^ 2) * ‖planar (G x)‖ := by
  rw [transformedGrad, map_smul, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The actual in-plane projection and the integral substitution together
supply both premises of the directional torque estimate. -/
theorem coarea_bound (coarea : SobolevCoarea) (ho : IsOpen Ω) (a : Axis q)
    (grad : Field (volume.restrict Ω)) (Di Db : ℝ)
    (ha : WeakGradient Ω (axial a) grad) (hp : Precise Ω (axial a)) :
    let A := Chiral.levels Ω (Chiral.transform ∘ axial a) (planarField grad) grad
    IntegrableOn A (Ioc 0 (π/2)) ∧
      |a.torque Di Db (planarField grad)| ≤
        2 * Real.sqrt (Di ^ 2 + Db ^ 2) * ∫ t in Ioc 0 (π/2), A t := by
  apply Chiral.coarea_bound a _ grad Di Db
  · filter_upwards [planarField_ae grad] with x hx
    rw [hx]
    exact planar_le _
  · exact weighted_transform coarea ho (axial_bounded a) (Lp.memLp grad) ha hp

/-- The polar expression in Theorem 1.2(d). -/
def polar (s : ℝ) : ℝ := (arccos s - sin (2 * arccos s) / 2) / 2

theorem transform_eq_polar (s : ℝ) : Chiral.transform s = polar s := by
  have hm : Antitone Chiral.transform :=
    antitone_of_hasDerivAt_nonpos Chiral.transform_derivative
      (fun _ => neg_nonpos.mpr (Real.sqrt_nonneg _))
  rcases le_total s (-1) with h₁ | h₁
  · have he : Chiral.transform (-1) = π / 2 := by
      simpa using Chiral.transform_eq π ⟨pi_pos.le, le_rfl⟩
    simp only [polar, arccos_of_le_neg_one h₁, sin_two_mul, sin_pi, mul_zero, zero_mul, zero_div,
      sub_zero]
    exact le_antisymm (transform_range _).2 (he.symm.le.trans (hm h₁))
  rcases le_total 1 s with h₂ | h₂
  · have he : Chiral.transform 1 = 0 := by simp [Chiral.transform]
    simp only [polar, arccos_of_one_le h₂, mul_zero, sin_zero, zero_div, sub_zero]
    exact le_antisymm ((hm h₂).trans he.le) (transform_range _).1
  have h := Chiral.transform_eq (arccos s) ⟨arccos_nonneg _, arccos_le_pi _⟩
  rw [cos_arccos h₁ h₂] at h
  exact h

/-- The open film cell with period L and thickness h. The estimate holds
without any monotonicity, nondegeneracy or regular-level assumptions. -/
theorem cell_bound (coarea : SobolevCoarea) {L h : ℝ}
    {m : Spin (volume.restrict (cell L h))} (a : Axis m)
    (grad : Field (volume.restrict (cell L h))) (Di Db : ℝ)
    (ha : WeakGradient (cell L h) (axial a) grad) (hp : Precise (cell L h) m.m) :
    let A := Chiral.levels (cell L h) (polar ∘ axial a) (planarField grad) grad
    IntegrableOn A (Ioc 0 (π/2)) ∧
      |a.torque Di Db (planarField grad)| ≤
        2 * Real.sqrt (Di ^ 2 + Db ^ 2) * ∫ t in Ioc 0 (π/2), A t := by
  have hc := coarea_bound coarea (cell_open L h) a grad Di Db ha (axial_precise a hp)
  rw [show Chiral.transform = polar from funext transform_eq_polar] at hc
  exact hc

/-- The standard line description for the *spin*, with columns B x i of
its derivative. The representative on lines may be chosen separately from
the one used to describe surfaces. -/
def SpinACL (Ω : Set Vec) (m : Vec → Vec) (B : Vec → DMI.Grad) : Prop :=
  ∃ v : Vec → Vec, v =ᵐ[volume.restrict Ω] m ∧
    ∀ i : Fin 3, ∀ᵐ x ∂(volume : Measure Vec), ∀ a b : ℝ, a ≤ b →
      MapsTo (line i x) (Icc a b) Ω →
      AbsolutelyContinuousOnInterval (v ∘ line i x) a b ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt (v ∘ line i x) (B (line i x t) i) t

/-- The third component of each of the three spatial partials. -/
def zGrad (B : Vec → DMI.Grad) (x : Vec) : Vec := WithLp.toLp 2 (fun i => B x i 2)

variable {B : Vec → DMI.Grad}

theorem zGrad_memLp (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict Ω)) :
    MemLp (zGrad B) 2 (volume.restrict Ω) := by
  apply memLp_piLp_iff.mpr
  intro i
  exact (hB i).eval_piLp 2

def zField (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict Ω)) :
    Field (volume.restrict Ω) :=
  (zGrad_memLp hB).toLp (zGrad B)

theorem zField_ae (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict Ω)) :
    zField hB =ᵐ[volume.restrict Ω] zGrad B :=
  (zGrad_memLp hB).coeFn_toLp

theorem planar_zField_ae (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, planarField (zField hB) x = DMI.planar (B x) := by
  filter_upwards [planarField_ae (zField hB), zField_ae hB] with x hx hz
  rw [hx, hz, planar_apply]
  rfl

theorem SpinACL.axial (a : Axis q) (hz : a.z = DMI.z) (hm : SpinACL Ω q.m B)
    (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict Ω)) :
    HasACL Ω (ChiralChain.axial a) (zField hB) := by
  obtain ⟨v, hv, h⟩ := hm
  let p : Vec →L[ℝ] ℝ := EuclideanSpace.proj 2
  refine ⟨p ∘ v, zGrad B, ?_, (zField_ae hB).symm, ?_⟩
  · filter_upwards [hv] with x hx
    simp [p, ChiralChain.axial, hx, hz, DMI.dot, DMI.z]
  intro i
  filter_upwards [h i] with x hx
  intro l r hlr hs
  obtain ⟨ha, hd⟩ := hx l r hlr hs
  refine ⟨p.lipschitzWith.comp_absolutelyContinuousOnInterval ha, ?_⟩
  filter_upwards [hd] with t ht
  exact p.hasFDerivAt.comp_hasDerivAt t ht

/-- Distributional partials of the spin itself. The columns B x i are
tested on the physical open set, without any exterior derivative. -/
def SpinWeakGradient (Ω : Set Vec) (m : Vec → Vec) (B : Vec → DMI.Grad) : Prop :=
  ∀ (i : Fin 3) (ψ : Vec → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ x in Ω, ψ x • B x i) = -(∫ x in Ω, testPartial ψ i x • m x)

/-- Project the actual vector-valued weak derivative onto the axial
coordinate and identify its L² representative. -/
theorem SpinWeakGradient.axial (a : Axis q) (hz : a.z = DMI.z)
    (hm : SpinWeakGradient Ω q.m B)
    (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict Ω)) :
    WeakGradient Ω (ChiralChain.axial a) (zField hB) := by
  let p : Vec →L[ℝ] ℝ := EuclideanSpace.proj 2
  have eax (x : Vec) : p (q.m x) = ChiralChain.axial a x := by
    simp [p, ChiralChain.axial, hz, DMI.dot, DMI.z]
  have hb : MemLp q.m ⊤ (volume.restrict Ω) :=
    memLp_top_of_bound q.meas 1 (q.unit.mono fun _ h => h.le)
  intro i ψ hd hc hs
  have hi : IntegrableOn (fun x => ψ x • B x i) Ω :=
    memLp_one_iff_integrable.mp
      ((hd.continuous.memLp_of_hasCompactSupport (p := 2) hc).smul (hB i))
  have hd' : ContDiff ℝ 1 ψ := hd.of_le (by simp)
  have hj : IntegrableOn (fun x => testPartial ψ i x • q.m x) Ω :=
    memLp_one_iff_integrable.mp
      (((testPartial_continuous hd' i).memLp_of_hasCompactSupport (p := 1)
        (testPartial_compact hc i)).smul hb)
  have h := congrArg p (hm i ψ hd hc hs)
  rw [← p.integral_comp_comm hi, map_neg, ← p.integral_comp_comm hj] at h
  simp only [map_smul, eax, smul_eq_mul] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [zField_ae hB] with x hx
  rw [hx]
  rfl

/-- Theorem 1.2(d) with the physical axis and the full spin derivatives.
The torque is the sum of the two bulk-density pairings, and the area uses
the in-plane part of the very same gradient. -/
theorem spin_cell_bound (coarea : SobolevCoarea) {L h : ℝ}
    {m : Spin (volume.restrict (cell L h))} (a : Axis m) (hz : a.z = DMI.z)
    (Di Db : ℝ) (hm : SpinWeakGradient (cell L h) m.m B)
    (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict (cell L h)))
    (hp : Precise (cell L h) m.m) :
    let A := Chiral.levels (cell L h) (fun x => polar (m.m x 2))
      (planarField (zField hB)) (zField hB)
    IntegrableOn A (Ioc 0 (π/2)) ∧
      |-2 * (Di * (∫ x in cell L h, DMI.across (m.m x) (B x)) +
        Db * (∫ x in cell L h, DMI.along (m.m x) (B x)))| ≤
        2 * Real.sqrt (Di ^ 2 + Db ^ 2) * ∫ t in Ioc 0 (π/2), A t := by
  have hc := cell_bound coarea a (zField hB) Di Db (hm.axial a hz hB) hp
  have he : polar ∘ axial a = fun x => polar (m.m x 2) := by
    ext x
    simp [axial, hz, DMI.dot, DMI.z]
  simp only [he, Axis.torque, Axis.chiralField, inner_add_left, real_inner_smul_left,
    DMI.pair_across a hz (planar_zField_ae hB), DMI.pair_along a hz (planar_zField_ae hB)] at hc
  exact hc

/-- The surface integral is exactly the volume integral of the projected
weak Jacobian, also in the presence of zero-gradient plateaux. -/
theorem directional_identity (coarea : SobolevCoarea) (ho : IsOpen Ω) (a : Axis q)
    (grad : Field (volume.restrict Ω))
    (ha : WeakGradient Ω (axial a) grad) (hp : Precise Ω (axial a)) :
    (∫ t in Ioc 0 (π/2), Chiral.levels Ω (polar ∘ axial a) (planarField grad) grad t) =
      ∫ x in Ω, ‖planar (transformedGrad (axial a) grad x)‖ := by
  have hc := weighted_transform coarea ho (axial_bounded a) (Lp.memLp grad) ha hp
  rw [show Chiral.transform = polar from funext transform_eq_polar] at hc
  have hw : Measurable (Chiral.weight (planarField grad) grad) := by
    have hw := (Lp.stronglyMeasurable (planarField grad)).measurable
    have hg := (Lp.stronglyMeasurable grad).measurable
    exact Measurable.ite (measurableSet_eq_fun hg.norm measurable_const)
      measurable_const (hw.norm.div hg.norm)
  have hn : ∀ x, 0 ≤ Chiral.weight (planarField grad) grad x := by
    intro x
    unfold Chiral.weight
    split <;> positivity
  have he : (fun x => Chiral.weight (planarField grad) grad x *
        (Real.sqrt (1 - axial a x ^ 2) * ‖grad x‖)) =ᵐ[volume.restrict Ω]
        fun x => ‖planar (transformedGrad (axial a) grad x)‖ := by
    filter_upwards [planarField_ae grad] with x hx
    rw [norm_planar_transformedGrad, Chiral.weight, hx]
    split
    · next h => simp [norm_eq_zero.mp h]
    · next h => field_simp
  have hi : IntegrableOn (fun x => ‖planar (transformedGrad (axial a) grad x)‖) Ω :=
    (planar.integrable_comp (transformedGrad_integrable a grad)).norm
  exact (hc _ hw hn (hi.congr he.symm)).2.symm.trans (integral_congr_ae he)

/-- Directional level area evaluated with the supplied pointwise derivative
columns. The ratio is zero on the zero-gradient set by real division. -/
def directionalAreas (Ω : Set Vec) (m : Vec → Vec) (B : Vec → DMI.Grad) (t : ℝ) : ℝ :=
  ∫ x in Ω ∩ {x | polar (m x 2) = t}, ‖DMI.planar (B x)‖ / ‖zGrad B x‖ ∂Published.area

theorem planar_zGrad (B : Vec → DMI.Grad) (x : Vec) : planar (zGrad B x) = DMI.planar (B x) := by
  rw [planar_apply]
  rfl

/-- The pointwise gradient columns may differ on a volume-null set from
the L² representative. Apply coarea to the Borel ratio itself, so no
pointwise identification of traces on a fixed surface is required. -/
theorem directionalAreas_integral (coarea : SobolevCoarea) (ho : IsOpen Ω)
    (a : Axis q) (hz : a.z = DMI.z)
    (hm : SpinWeakGradient Ω q.m B)
    (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict Ω))
    (hb : Measurable (zGrad B)) (hp : Precise Ω q.m) :
    IntegrableOn (directionalAreas Ω q.m B) (Ioc 0 (π/2)) ∧
    (∫ t in Ioc 0 (π/2), directionalAreas Ω q.m B t) =
      ∫ x in Ω, ‖planar (transformedGrad (axial a) (zField hB) x)‖ := by
  let b (x : Vec) := ‖DMI.planar (B x)‖ / ‖zGrad B x‖
  have hbm : Measurable b := by
    have hp' : Measurable (fun x => DMI.planar (B x)) := by
      simp_rw [← planar_zGrad B]
      exact planar.continuous.measurable.comp hb
    exact hp'.norm.div hb.norm
  have hbn : ∀ x, 0 ≤ b x := fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc := weighted_transform coarea ho (axial_bounded a) (Lp.memLp (zField hB))
    (hm.axial a hz hB) (axial_precise a hp)
  have he : Chiral.transform ∘ axial a = fun x => polar (q.m x 2) := by
    ext x
    simp [transform_eq_polar, axial, hz, DMI.dot, DMI.z]
  rw [he] at hc
  have hi : IntegrableOn (fun x => ‖planar (transformedGrad (axial a) (zField hB) x)‖) Ω :=
    (planar.integrable_comp (transformedGrad_integrable a (zField hB))).norm
  have hvol : (fun x => b x * (Real.sqrt (1 - axial a x ^ 2) * ‖zField hB x‖))
      =ᵐ[volume.restrict Ω] fun x => ‖planar (transformedGrad (axial a) (zField hB) x)‖ := by
    filter_upwards [zField_ae hB] with x hx
    unfold b
    rw [norm_planar_transformedGrad, hx, ← planar_zGrad]
    by_cases h : ‖zGrad B x‖ = 0
    · simp [norm_eq_zero.mp h]
    field_simp
  obtain ⟨h₁, h₂⟩ := hc b hbm hbn (hi.congr hvol.symm)
  exact ⟨h₁, h₂.symm.trans (integral_congr_ae hvol)⟩

/-- Finite transverse mass suffices to construct the physical rotation
generator even though the spin itself has infinite total squared norm. -/
theorem rotation_memLp (hmass : IntegrableOn (fun x => 1 - q.m x 2 ^ 2) Ω) :
    MemLp (fun x => J DMI.z (q.m x)) 2 (volume.restrict Ω) := by
  have hm : AEStronglyMeasurable (fun x => J DMI.z (q.m x)) (volume.restrict Ω) :=
    (J DMI.z).toContinuousLinearMap.continuous.comp_aestronglyMeasurable q.meas
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply hmass.congr
  filter_upwards [q.unit] with x hx
  rw [← real_inner_self_eq_norm_sq, J_inner _ _ _ DMI.z_unit, real_inner_self_eq_norm_sq, hx]
  simp [DMI.dot, DMI.z, sq]

/-- Theorem 1.2(d), directional coarea ceiling on the physical film.
Only the original spin, its weak spatial partials and their ordinary
integrability and representative conditions are supplied as field data. -/
theorem physical_bound (coarea : SobolevCoarea) {L h : ℝ}
    (m : Spin (volume.restrict (cell L h))) (Di Db : ℝ)
    (hmass : IntegrableOn (fun x => 1 - m.m x 2 ^ 2) (cell L h))
    (hm : SpinWeakGradient (cell L h) m.m B)
    (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict (cell L h)))
    (hb : Measurable (zGrad B)) (hp : Precise (cell L h) m.m) :
    IntegrableOn (directionalAreas (cell L h) m.m B) (Ioc 0 (π/2)) ∧
      |-2 * (Di * (∫ x in cell L h, DMI.across (m.m x) (B x)) +
        Db * (∫ x in cell L h, DMI.along (m.m x) (B x)))| ≤
        2 * Real.sqrt (Di ^ 2 + Db ^ 2) *
          ∫ t in Ioc 0 (π/2), directionalAreas (cell L h) m.m B t := by
  have hr := rotation_memLp (q := m) hmass
  let a : Axis m := ⟨DMI.z, DMI.z_unit, hr.toLp _, hr.coeFn_toLp⟩
  have hz : a.z = DMI.z := rfl
  obtain ⟨hi, he⟩ := directionalAreas_integral coarea (cell_open L h) a hz hm hB hb hp
  have hj := directional_identity coarea (cell_open L h) a (zField hB)
    (hm.axial a hz hB) (axial_precise a hp)
  have heq : polar ∘ axial a = fun x => polar (m.m x 2) := by
    ext x
    simp [axial, hz, DMI.dot, DMI.z]
  refine ⟨hi, ?_⟩
  rw [he, ← hj, heq]
  exact (spin_cell_bound coarea a hz Di Db hm hB hp).2

/-- On a film of finite width and thickness, a continuous reference with
constant axial tails has a square-integrable rotation generator. -/
theorem reference_rotation {L h R : ℝ} {ref : ℝ → Vec} (hc : Continuous ref)
    (hl : ∀ s ≤ -R, ref s = DMI.z) (hr : ∀ s ≥ R, ref s = -DMI.z) :
    MemLp (fun x : Vec => J DMI.z (ref (x 0))) 2 (volume.restrict (cell L h)) := by
  let K := Metric.closedBall (0 : Vec) (Real.sqrt (R ^ 2 + L ^ 2 + h ^ 2))
  let v (x : Vec) := J DMI.z (ref (x 0))
  have hk : IsCompact K := isCompact_closedBall _ _
  have hv : Continuous v := (J DMI.z).toContinuousLinearMap.continuous.comp
    (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous)
  have he : K.indicator v =ᵐ[volume.restrict (cell L h)] v := by
    filter_upwards [ae_restrict_mem (cell_open L h).measurableSet] with x hx
    by_cases hm : x ∈ K
    · exact indicator_of_mem hm _
    rw [indicator_of_notMem hm]
    have hzz : J DMI.z DMI.z = 0 := by
      rw [DMI.spinJ]
      ext i
      fin_cases i <;> simp [DMI.z]
    unfold v
    rcases le_total (x 0) (-R) with h₀ | h₀
    · rw [hl _ h₀, hzz]
    rcases le_total R (x 0) with h₁ | h₁
    · rw [hr _ h₁, map_neg, hzz, neg_zero]
    exfalso
    apply hm
    change x 1 ∈ Ioo 0 L ∧ x 2 ∈ Ioo (-(h/2)) (h/2) at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hx₀ : x 0 ^ 2 ≤ R ^ 2 := by nlinarith
    have hx₁ : x 1 ^ 2 ≤ L ^ 2 := by nlinarith [hx.1.1, hx.1.2]
    have hx₂ : x 2 ^ 2 ≤ h ^ 2 := by nlinarith [hx.2.1, hx.2.2]
    linarith
  apply MemLp.ae_eq he
  rw [memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet]
  apply (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr
  exact (hv.norm.pow 2).continuousOn.integrableOn_compact hk

/-- In particular, the transverse mass hypothesis follows from the L²
part of the domain-wall excess condition, without a finite-volume film. -/
theorem transverse_mass_of_excess {L h R : ℝ} {ref : ℝ → Vec}
    (m : Spin (volume.restrict (cell L h))) (hc : Continuous ref)
    (hl : ∀ s ≤ -R, ref s = DMI.z) (hr : ∀ s ≥ R, ref s = -DMI.z)
    (he : MemLp (fun x => m.m x - ref (x 0)) 2 (volume.restrict (cell L h))) :
    IntegrableOn (fun x => 1 - m.m x 2 ^ 2) (cell L h) := by
  have h₁ := (J DMI.z).toContinuousLinearMap.comp_memLp' he
  have h₂ := reference_rotation (L := L) (h := h) hc hl hr
  have hg : MemLp (fun x => J DMI.z (m.m x)) 2 (volume.restrict (cell L h)) := by
    apply (h₁.add h₂).ae_eq
    filter_upwards with x
    change J DMI.z (m.m x - ref (x 0)) + J DMI.z (ref (x 0)) = _
    rw [map_sub, sub_add_cancel]
  apply ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).congr
  filter_upwards [m.unit] with x hx
  rw [← real_inner_self_eq_norm_sq, J_inner _ _ _ DMI.z_unit, real_inner_self_eq_norm_sq, hx]
  simp [DMI.dot, DMI.z, sq]

/-- The physical bound with only the reference and the L² part of the
excess and gradient conditions of the domain-wall class. -/
theorem wall_bound (coarea : SobolevCoarea) {L h R : ℝ} {ref : ℝ → Vec}
    (m : Spin (volume.restrict (cell L h))) (Di Db : ℝ)
    (hc : Continuous ref) (hl : ∀ s ≤ -R, ref s = DMI.z) (hr : ∀ s ≥ R, ref s = -DMI.z)
    (he : MemLp (fun x => m.m x - ref (x 0)) 2 (volume.restrict (cell L h)))
    (hm : SpinWeakGradient (cell L h) m.m B)
    (hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict (cell L h)))
    (hb : Measurable (zGrad B)) (hp : Precise (cell L h) m.m) :
    IntegrableOn (directionalAreas (cell L h) m.m B) (Ioc 0 (π/2)) ∧
      |-2 * (Di * (∫ x in cell L h, DMI.across (m.m x) (B x)) +
        Db * (∫ x in cell L h, DMI.along (m.m x) (B x)))| ≤
        2 * Real.sqrt (Di ^ 2 + Db ^ 2) *
          ∫ t in Ioc 0 (π/2), directionalAreas (cell L h) m.m B t :=
  physical_bound coarea m Di Db (transverse_mass_of_excess m hc hl hr he) hm hB hb hp

/-- The scalar derivative used in the ceiling is uniquely determined by
the original weak identity. Changing the field on a positive-volume set
cannot preserve that identity. -/
theorem weak_unique (ho : IsOpen Ω) (hu : LocalL2 Ω u)
    {g₁ g₂ : Field (volume.restrict Ω)}
    (h₁ : WeakGradient Ω u g₁) (h₂ : WeakGradient Ω u g₂) : g₁ = g₂ := by
  have hG := localL2_of_memLp (Lp.memLp g₁)
  have hH := localL2_of_memLp (Lp.memLp g₂)
  have hi (i : Fin 3) : ∀ᵐ x ∂volume, x ∈ Ω → g₁ x i - g₂ x i = 0 := by
    let p : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    have hl : LocallyIntegrableOn (fun x => g₁ x i - g₂ x i) Ω :=
      (p.locallyIntegrableOn_comp (hG.locallyIntegrableOn ho)).sub
        (p.locallyIntegrableOn_comp (hH.locallyIntegrableOn ho))
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro ψ hd hc hs
    have hd' : ContDiff ℝ 1 ψ := hd.of_le (by simp)
    have hi₁ := (test_integrable hu hG i hd' hc hs).2
    have hi₂ := (test_integrable hu hH i hd' hc hs).2
    have hz : (∫ x in Ω, ψ x * (g₁ x i - g₂ x i)) = 0 := by
      simp_rw [mul_sub]
      rw [integral_sub hi₁.integrableOn hi₂.integrableOn, h₁ i ψ hd hc hs,
        h₂ i ψ hd hc hs, sub_self]
    refine Eq.trans ?_ hz
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
  apply Lp.ext
  change ∀ᵐ x ∂volume.restrict Ω, g₁ x = g₂ x
  rw [ae_restrict_iff' ho.measurableSet]
  filter_upwards [ae_all_iff.mpr hi] with x hx
  intro h
  ext i
  exact sub_eq_zero.mp (hx i h)

end MicromagneticDynamicsLaw.ChiralChain
