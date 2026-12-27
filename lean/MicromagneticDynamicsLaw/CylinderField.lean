-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.CylinderEquation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether Noether.Cylinder Real Set
open scoped ContDiff Matrix
namespace CylinderTest

variable {L : ℝ} [Fact (0 < L)] {m : Magnet} {h : ℝ}

def ex : Noether.Spin := EuclideanSpace.single 0 1

def field (M : ℝ) (v t : ℝ → ℝ → ℝ) (p : Point L) : Noether.Spin :=
  (-M) • (line v p • ex + line t p • ez)

theorem field_gradient {u v t : ℝ → ℝ → ℝ}
    (hu : Local L u) (hv : Local L v) (ht : Local L t)
    (hx : ∀ z x, HasDerivAt (fun a => u a z) (v x z) x)
    (hc : ∀ z, Continuous (fun x => v x z))
    (hz : ∀ x (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, u x z * deriv g z) = -(∫ z, t x z * g z))
    (M : ℝ) (g : Test L) (i : Fin 3) :
    (∫ p, field M v t p i * g.val p ∂μ L) =
      M * ∫ p, line u p * (g.diff i).val p ∂μ L := by
  fin_cases i <;> dsimp only
  · change _ = M * ∫ p, line u p * (g.diff 0).val p ∂μ L
    rw [parts hu hv hx hc g,← integral_neg,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    simp [field,ex,ez,EuclideanSpace.single]; ring
  · have he : (∫ p, line u p * (g.diff 1).val p ∂μ L) = 0 := y_pair_zero g u (paired hu _)
    simpa [field,ex,ez,EuclideanSpace.single] using (congrArg (M * ·) he).symm
  · change _ = M * ∫ p, line u p * (g.diff 2).val p ∂μ L
    rw [depth hu ht hz g,← integral_neg,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    simp [field,ex,ez,EuclideanSpace.single]; ring

/-- Bounded measurable scalar functions of the two noncompact variables. -/
structure Controlled (q : ℝ → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry q)
  bound : ∃ C : ℝ, ∀ x z, |q x z| ≤ C

theorem Controlled.meas {q : ℝ → ℝ → ℝ} (hq : Controlled q) (L : ℝ) :
    Measurable (line (L := L) q) :=
  hq.measurable.comp (measurable_fst.prodMk measurable_snd.snd)

theorem Controlled.localInt {q : ℝ → ℝ → ℝ} (hq : Controlled q) (L : ℝ) [Fact (0 < L)] :
    Local L q := by
  obtain ⟨C,hC⟩ := hq.bound
  refine (continuous_const (y := C)).locallyIntegrable.mono (hq.meas L).aestronglyMeasurable ?_
  exact .of_forall fun p => (hC p.1 p.2.2).trans (le_abs_self _)

theorem field_meas {v t : ℝ → ℝ → ℝ} (hv : Controlled v) (ht : Controlled t)
    (L M : ℝ) : Measurable (field (L := L) M v t) := by
  exact (measurable_const (a := -M)).smul (((hv.meas L).smul (measurable_const (a := ex))).add
    ((ht.meas L).smul (measurable_const (a := ez))))

theorem field_bound {v t : ℝ → ℝ → ℝ} (hv : Controlled v) (ht : Controlled t) (M : ℝ) :
    ∃ B : ℝ, ∀ᵐ p ∂μ L, ‖field M v t p‖ ≤ B := by
  obtain ⟨C,hC⟩ := hv.bound
  obtain ⟨D,hD⟩ := ht.bound
  refine ⟨‖-M‖ * (C+D),?_⟩
  filter_upwards with p
  rw [field,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  simp only [norm_smul,show ‖ex‖ = 1 by simp [ex,EuclideanSpace.single],ez_norm,mul_one,
    Real.norm_eq_abs]
  exact add_le_add (hC _ _) (hD _ _)

omit [Fact (0 < L)] in
theorem field_tendsto {v t : ℝ → ℝ → ℝ} {l : Filter ℝ} {s : AddCircle L × ℝ} {c : ℝ}
    (hv : Tendsto (fun x => v x s.2) l (𝓝 0))
    (ht : Tendsto (fun x => t x s.2) l (𝓝 c)) (M : ℝ) :
    Tendsto (fun x => field M v t (x,s)) l (𝓝 ((-M*c) • ez)) := by
  have hu : Tendsto (fun x => v x s.2 • ex + t x s.2 • ez) l (𝓝 (c • ez)) := by
    simpa only [zero_smul,zero_add] using (hv.smul_const ex).add (ht.smul_const ez)
  rw [← smul_smul]
  exact hu.const_smul (-M)

theorem build {u v t r : ℝ → ℝ → ℝ} (hh : 0 < h)
    (hu : Controlled u) (hv : Controlled v) (ht : Controlled t) (hr : Controlled r)
    (hx : ∀ z x, HasDerivAt (fun a => u a z) (v x z) x)
    (hx₂ : ∀ z x, HasDerivAt (fun a => v a z) (r x z) x)
    (hc : ∀ z, Continuous (fun x => r x z))
    (hz : ∀ x (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, u x z * deriv g z) = -(∫ z, t x z * g z))
    (hz₂ : ∀ x (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, t x z * deriv g z) = (∫ z, r x z * g z) + m.z x * (g (h/2) - g (-(h/2))))
    (M : ℝ)
    (hl : ∀ᵐ s ∂transverse L, Tendsto (fun x => field M v t (x,s)) atBot (𝓝 (-endField h M s.2)))
    (hp : ∀ᵐ s ∂transverse L, Tendsto (fun x => field M v t (x,s)) atTop (𝓝 (endField h M s.2))) :
    NormalizedPoisson m h M (line u) (field (L := L) M v t) where
  integrable := hu.localInt L
  measurable := (field_meas hv ht L M).aestronglyMeasurable
  bounded := field_bound hv ht M
  gradient := field_gradient (hu.localInt L) (hv.localInt L) (ht.localInt L)
    hx (fun z => continuous_iff_continuousAt.mpr fun x => (hx₂ z x).continuousAt) hz M
  equation := equation hh (hu.localInt L) (hv.localInt L) (ht.localInt L) (hr.localInt L)
    hx hx₂ hc hz hz₂
  left := hl
  right := hp

end CylinderTest

end MicromagneticDynamicsLaw.Fourier.Periodic
