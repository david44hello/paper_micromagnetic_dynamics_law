-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Vectors
public import MicromagneticDynamicsLaw.Residual

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Spin need not be square integrable on a noncompact film. -/
structure Spin (μ : Measure X) where
  m : X → Vec
  meas : AEStronglyMeasurable m μ
  unit : ∀ᵐ r ∂μ, ‖m r‖ = 1

abbrev Field (μ : Measure X) := Lp Vec 2 μ

theorem continuous_J : Continuous (fun t : Vec × Vec => J t.1 t.2) := by
  change Continuous (fun t : Vec × Vec => WithLp.toLp 2 (crossProduct t.1 t.2))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (show Continuous (fun t : Vec × Vec => crossProduct t.1 t.2) from ?_)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cross_apply] <;> fun_prop

namespace Spin
variable (q : Spin μ)

def Tangent (f : Field μ) : Prop := ∀ᵐ r ∂μ, ⟪q.m r, f r⟫ = 0

lemma turn_mem (f : Field μ) : MemLp (fun r => J (q.m r) (f r)) 2 μ := by
  have h := continuous_J.comp_aestronglyMeasurable
    (q.meas.prodMk (Lp.aestronglyMeasurable f))
  change AEStronglyMeasurable (fun r => J (q.m r) (f r)) μ at h
  refine (Lp.memLp f).of_le h ?_
  filter_upwards [q.unit] with r hr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, J_inner _ _ _ hr, real_inner_comm (f r) (q.m r),
      real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ⟪f r, q.m r⟫]

def turn (f : Field μ) : Field μ := (q.turn_mem f).toLp _

lemma turn_ae (f : Field μ) : ∀ᵐ r ∂μ, q.turn f r = J (q.m r) (f r) :=
  (q.turn_mem f).coeFn_toLp

lemma turn_inner (f g : Field μ) :
    ⟪q.turn f, g⟫ = ∫ r, ⟪J (f r) (g r), q.m r⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.turn_ae f] with r hr
  exact hr ▸ J_cycle _ _ _

lemma skew (f g : Field μ) : ⟪q.turn f, g⟫ = -⟪q.turn g, f⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [q.turn_ae f, q.turn_ae g] with r hf hg
  simp only [hf, hg, J_skew (q.m r) (f r) (g r)]

lemma orth (f : Field μ) : ⟪f, q.turn f⟫ = 0 := by
  rw [real_inner_comm]
  linarith [q.skew f f]

lemma isometry (f : Field μ) (hf : q.Tangent f) : ‖q.turn f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.turn_ae f, q.unit, hf] with r hv hm ht
  simp only [hv, J_inner _ _ _ hm, ht, zero_mul, sub_zero]

/-- Lemma 2.2(2), on any measure space, in particular the normalized space-time measure. -/
theorem bessel (f p : Field μ) (hf : q.Tangent f) :
    ⟪f, p⟫ ^ 2 + ⟪q.turn f, p⟫ ^ 2 ≤ ‖f‖ ^ 2 * ‖p‖ ^ 2 :=
  bessel_pair _ _ _ (q.orth f) (q.isometry f hf)

theorem bessel_eq_iff (f p : Field μ) (hf : q.Tangent f) (h0 : f ≠ 0) :
    ⟪f, p⟫ ^ 2 + ⟪q.turn f, p⟫ ^ 2 = ‖f‖ ^ 2 * ‖p‖ ^ 2 ↔
      ∃ a b : ℝ, ∀ᵐ r ∂μ, p r = a • f r + b • J (q.m r) (f r) := by
  rw [bessel_pair_eq _ _ _ (q.orth f) (q.isometry f hf) h0]
  refine exists_congr fun a => exists_congr fun b => ?_
  have he : ∀ᵐ r ∂μ, (a • f + b • q.turn f : Field μ) r =
      a • f r + b • J (q.m r) (f r) := by
    filter_upwards [Lp.coeFn_add (a • f) (b • q.turn f), Lp.coeFn_smul a f,
      Lp.coeFn_smul b (q.turn f), q.turn_ae f] with r hr ha hb hj
    simp only [hr, Pi.add_apply, ha, hb, Pi.smul_apply, hj]
  constructor
  · intro h
    rw [h]
    exact he
  · intro h
    apply Lp.ext
    filter_upwards [h, he] with r hr her
    exact hr.trans her.symm

end Spin

theorem pair_cs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simpa only [sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2

theorem norm_formula (f : Field μ) : ‖f‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

end MicromagneticDynamicsLaw
