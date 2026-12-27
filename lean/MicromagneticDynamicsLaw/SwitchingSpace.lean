-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Points and spins in physical three-space. -/
abbrev Vec := EuclideanSpace ℝ (Fin 3)

/-- The real spatial Hilbert space. Take μ to be volume restricted to the magnet. -/
abbrev Field (μ : Measure Vec) := Lp Vec 2 μ

def cross (a b : Vec) : Vec := WithLp.toLp 2 (crossProduct a b)

def perp (m a : Vec) : Vec := a - ⟪a, m⟫ • m

lemma inner_dot (a b : Vec) : ⟪a, b⟫ = dotProduct a b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma cross_left (a b : Vec) : ⟪a, cross a b⟫ = 0 := by
  rw [inner_dot]
  exact dot_self_cross _ _

lemma cross_right (a b : Vec) : ⟪b, cross a b⟫ = 0 := by
  rw [inner_dot]
  exact dot_cross_self _ _

lemma cross_pair (a b c d : Vec) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_dot]
  exact cross_dot_cross _ _ _ _

lemma cross_bound {a : Vec} (ha : ‖a‖ = 1) (b : Vec) : ‖cross a b‖ ≤ ‖b‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg b)
  rw [← real_inner_self_eq_norm_sq, cross_pair, real_inner_self_eq_norm_sq, ha,
    real_inner_self_eq_norm_sq, real_inner_comm a b]
  nlinarith [sq_nonneg ⟪a, b⟫]

lemma perp_sq {m : Vec} (hm : ‖m‖ = 1) (a : Vec) :
    ‖perp m a‖ ^ 2 = ‖a‖ ^ 2 - ⟪a, m⟫ ^ 2 := by
  rw [perp, norm_sub_sq_real, real_inner_smul_right, norm_smul, hm, Real.norm_eq_abs,
    mul_one, sq_abs]
  ring

lemma perp_bound {m : Vec} (hm : ‖m‖ = 1) (a : Vec) : ‖perp m a‖ ≤ ‖a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg a)
  rw [perp_sq hm]
  exact sub_le_self _ (sq_nonneg _)

lemma continuous_cross : Continuous (fun p : Vec × Vec => cross p.1 p.2) := by
  unfold cross
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (show Continuous (fun p : Vec × Vec => crossProduct p.1 p.2) from ?_)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

variable {μ : Measure Vec}

/-- The sphere constraint on a spatial slice. -/
def UnitField (m : Field μ) : Prop := ∀ᵐ x ∂μ, ‖m x‖ = 1

/-- Tangency is a pointwise condition, stronger than spatial orthogonality. -/
def Tangent (m p : Field μ) : Prop := ∀ᵐ x ∂μ, ⟪p x, m x⟫ = 0

lemma cross_mem {m : Field μ} (hm : UnitField m) (a : Field μ) :
    MemLp (fun x => cross (m x) (a x)) 2 μ := by
  refine (Lp.memLp a).of_le (continuous_cross.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable m).prodMk (Lp.aestronglyMeasurable a))) ?_
  filter_upwards [hm] with x hx
  exact cross_bound hx _

lemma perp_mem {m : Field μ} (hm : UnitField m) (a : Field μ) :
    MemLp (fun x => perp (m x) (a x)) 2 μ := by
  have hc : Continuous (fun p : Vec × Vec => perp p.1 p.2) := by unfold perp; fun_prop
  refine (Lp.memLp a).of_le (hc.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable m).prodMk (Lp.aestronglyMeasurable a))) ?_
  filter_upwards [hm] with x hx
  exact perp_bound hx _

/-- The complex structure on the tangent plane, extended to ambient fields. -/
def J {m : Field μ} (hm : UnitField m) (a : Field μ) : Field μ :=
  (cross_mem hm a).toLp _

/-- Orthogonal projection onto the pointwise tangent planes. -/
def project {m : Field μ} (hm : UnitField m) (a : Field μ) : Field μ :=
  (perp_mem hm a).toLp _

lemma J_ae {m : Field μ} (hm : UnitField m) (a : Field μ) :
    ∀ᵐ x ∂μ, J hm a x = cross (m x) (a x) :=
  (cross_mem hm a).coeFn_toLp

lemma project_ae {m : Field μ} (hm : UnitField m) (a : Field μ) :
    ∀ᵐ x ∂μ, project hm a x = perp (m x) (a x) :=
  (perp_mem hm a).coeFn_toLp

lemma norm_sq_integral (a : Field μ) : ‖a‖ ^ 2 = ∫ x, ‖a x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma project_le {m : Field μ} (hm : UnitField m) (a : Field μ) :
    ‖project hm a‖ ≤ ‖a‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hm, project_ae hm a] with x hx he
  rw [he]
  exact perp_bound hx _

lemma project_inner {m p : Field μ} (hm : UnitField m) (a : Field μ)
    (hp : Tangent m p) : ⟪project hm a, p⟫ = ⟪a, p⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp, project_ae hm a] with x hx he
  simp only [he, perp, inner_sub_left, real_inner_smul_left, real_inner_comm (p x) (m x),
    hx, mul_zero, sub_zero]

lemma J_orthogonal {m : Field μ} (hm : UnitField m) (p : Field μ) :
    ⟪J hm p, p⟫ = 0 := by
  rw [real_inner_comm, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [J_ae hm p] with x hx
  simp only [hx, cross_right, Pi.zero_apply]

variable [IsFiniteMeasure μ]

/-- Magnet volume in real coordinates. -/
def V (μ : Measure Vec) : ℝ := μ.real univ

lemma V_restrict (Ω : Set Vec) : V (volume.restrict Ω) = volume.real Ω := by
  simp [V, Measure.real]

def uniform (μ : Measure Vec) [IsFiniteMeasure μ] (z : Vec) : Field μ := Lp.const 2 μ z

lemma uniform_ae (z : Vec) : ∀ᵐ x ∂μ, uniform μ z x = z :=
  Lp.coeFn_const _ _ _

lemma uniform_unit {z : Vec} (hz : ‖z‖ = 1) : UnitField (uniform μ z) := by
  filter_upwards [uniform_ae (μ := μ) z] with x hx
  rwa [hx]

omit [IsFiniteMeasure μ] in
lemma unit_sq {m : Field μ} (hm : UnitField m) : ‖m‖ ^ 2 = V μ := by
  rw [norm_sq_integral]
  calc
    _ = ∫ _ : Vec, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm] with x hx
      simp [hx]
    _ = _ := by simp [integral_const, V]

/-- The longitudinal spatial mean. The same map applied to the velocity gives its rate. -/
def mean (z : Vec) (m : Field μ) : ℝ := ⟪uniform μ z, m⟫ / V μ

lemma mean_integral (z : Vec) (m : Field μ) :
    mean z m = (∫ x, ⟪z, m x⟫ ∂μ) / V μ := by
  rw [mean, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [uniform_ae (μ := μ) z] with x hx
  simp [hx]

lemma mean_mul (hV : 0 < V μ) (z : Vec) (m : Field μ) :
    ⟪uniform μ z, m⟫ = V μ * mean z m := by
  rw [mean, mul_div_cancel₀ _ hV.ne']

lemma mean_deriv {m : ℝ → Field μ} {p : Field μ} {t : ℝ}
    (hp : HasDerivAt m p t) (z : Vec) :
    HasDerivAt (fun u => mean z (m u)) (mean z p) t := by
  simpa [mean] using ((hasDerivAt_const t (uniform μ z)).inner ℝ hp).div_const (V μ)

/-- The azimuthal generator z × m. -/
def eta {z : Vec} (hz : ‖z‖ = 1) (m : Field μ) : Field μ := J (uniform_unit hz) m

lemma eta_ae {z : Vec} (hz : ‖z‖ = 1) (m : Field μ) :
    ∀ᵐ x ∂μ, eta hz m x = cross z (m x) := by
  filter_upwards [J_ae (uniform_unit hz) m, uniform_ae (μ := μ) z] with x he hx
  exact he.trans (by rw [hx])

variable {m p : Field μ} {z : Vec}

lemma eta_tangent (hz : ‖z‖ = 1) (m : Field μ) : Tangent m (eta hz m) := by
  filter_upwards [eta_ae hz m] with x hx
  rw [hx, real_inner_comm, cross_right]

lemma eta_axis (hz : ‖z‖ = 1) (m : Field μ) : ⟪uniform μ z, eta hz m⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [eta_ae hz m, uniform_ae (μ := μ) z] with x he hx
  simp [hx, he, cross_left]

lemma J_eta (hm : UnitField m) (hp : Tangent m p) (hz : ‖z‖ = 1) :
    ⟪J hm p, eta hz m⟫ = -⟪uniform μ z, p⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hm, hp, J_ae hm p, eta_ae hz m, uniform_ae (μ := μ) z]
    with x hmx hpx hj he hx
  simp only [hj, he, hx, cross_pair, hpx, real_inner_self_eq_norm_sq, hmx,
    real_inner_comm z (p x)]
  ring

lemma eta_project_sq (hm : UnitField m) (hz : ‖z‖ = 1) :
    ‖eta hz m‖ ^ 2 = ‖project hm (uniform μ z)‖ ^ 2 := by
  rw [norm_sq_integral, norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hm, eta_ae hz m, project_ae hm (uniform μ z), uniform_ae (μ := μ) z]
    with x hmx he hp hx
  simp only [he, hp, hx, perp_sq hmx, ← real_inner_self_eq_norm_sq, cross_pair,
    real_inner_comm z (m x)]
  rw [real_inner_self_eq_norm_sq (m x), hmx]
  ring

/-- Spatial Jensen in variance form. Compare with the constant coefficient mean
in place of the best pointwise coefficient in the orthogonal projection. -/
lemma spatial_jensen (hV : 0 < V μ) (hm : UnitField m) (hz : ‖z‖ = 1) :
    ‖project hm (uniform μ z)‖ ^ 2 ≤ V μ * (1 - mean z m ^ 2) := by
  have hle : ‖project hm (uniform μ z)‖ ≤ ‖uniform μ z - mean z m • m‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hm, project_ae hm (uniform μ z), Lp.coeFn_sub (uniform μ z) (mean z m • m),
      Lp.coeFn_smul (mean z m) m] with x hmx hp hs hc
    rw [hp, hs, Pi.sub_apply, hc, Pi.smul_apply]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [perp_sq hmx, norm_sub_sq_real, real_inner_smul_right, norm_smul, hmx,
      Real.norm_eq_abs, mul_one, sq_abs]
    nlinarith [sq_nonneg (⟪uniform μ z x, m x⟫ - mean z m)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq ?_
  rw [norm_sub_sq_real, real_inner_smul_right, mean_mul hV, unit_sq (uniform_unit hz),
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, unit_sq hm]
  ring

lemma weight_nonneg (hV : 0 < V μ) (hm : UnitField m) (hz : ‖z‖ = 1) :
    0 ≤ 1 - mean z m ^ 2 :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (spatial_jensen hV hm hz)) hV

end MicromagneticDynamicsLaw.Switching
