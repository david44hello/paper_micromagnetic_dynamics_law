-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriSigma

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Sigma

variable {ν : Measure Plane} {n : Profile} {a A K c v : ℝ}

theorem integrable_scale {f : Plane → ℝ → ℝ}
    (hi : Integrable (Function.uncurry f) (cylinder ν)) (ha : 0 < a) :
    Integrable (Function.uncurry (fun y x => f y (a*x))) (cylinder ν) := by
  have hm : Measurable (fun x : ℝ => a • x) := by fun_prop
  have hm' : Measurable (Prod.map (id : Plane → Plane) (fun x : ℝ => a • x)) :=
    measurable_id.prodMap hm
  have he : Integrable (Function.uncurry f)
      ((cylinder ν).map (Prod.map id (fun x : ℝ => a • x))) := by
    unfold cylinder
    rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id,
      Measure.map_addHaar_smul _ ha.ne', Measure.prod_smul_right]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  exact he.comp_measurable hm'

/-- Positive longitudinal dilation preserves finite spatial energy, unit
length and both a.e. axial limits. -/
theorem FiniteWall.dilate (h : FiniteWall ν n) (ha : 0 < a) :
    FiniteWall ν (Sigma.dilate a n) := by
  constructor
  · exact h.unit.mono fun _ hu x => hu (a*x)
  · exact h.cont.mono fun _ hc => hc.comp (continuous_const.mul continuous_id)
  · exact h.left.mono fun _ hl => hl.comp (tendsto_id.const_mul_atBot ha)
  · exact h.right.mono fun _ hr => hr.comp (tendsto_id.const_mul_atTop ha)
  · have he : long (Sigma.dilate a n) = fun y x => a^2 * long n y (a*x) := by
      funext y x
      unfold long Sigma.dilate
      rw [deriv_comp_mul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [he]
    exact (integrable_scale h.ix ha).const_mul _
  · exact integrable_scale h.iy ha
  · exact integrable_scale h.iz ha

variable [IsFiniteMeasure ν]

/-- Product-domain normalization of the width. S is the transverse area. -/
theorem FiniteWall.width_integral (h : FiniteWall ν n) {S : ℝ} (hS : S = ν.real Set.univ) :
    width ν n = (∫ z, 1 - ⟪axis,n z.1 z.2⟫^2 ∂cylinder ν) / (2*S) := by
  rw [hS]
  exact congrArg (fun z => z / (2*ν.real Set.univ)) (integral_prod _ h.iz).symm

/-- The action written as one spatial integral, with no separate scaling
assumptions on any of its three densities. -/
def spatialAction (ν : Measure Plane) (A K c v : ℝ) (n : Profile) :=
  -(∫ z, A*(1-v^2/c^2)*long n z.1 z.2 + A*trans n z.1 z.2 + K*anis n z.1 z.2 ∂cylinder ν)

theorem FiniteWall.action_eq (h : FiniteWall ν n) (A K c v : ℝ) :
    action ν A K c v n = spatialAction ν A K c v n := by
  have hx := h.ix.const_mul (A*(1-v^2/c^2))
  have hy := h.iy.const_mul A
  have hz := h.iz.const_mul K
  have he := integral_add (hx.add hy) hz
  rw [integral_add' hx hy, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod _ h.ix, integral_prod _ h.iy, integral_prod _ h.iz] at he
  exact congrArg Neg.neg he.symm

theorem FiniteWall.variation (h : FiniteWall ν n)
    (hs : HasDerivAt (fun a => spatialAction ν A K c v (Sigma.dilate a n)) 0 1) :
    HasDerivAt (fun a => action ν A K c v (Sigma.dilate a n)) 0 1 := by
  apply hs.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with a ha
  exact (h.dilate ha).action_eq _ _ _ _

/-- Strict ceiling and exact width relative to the rescaled static profile.
The two widths use the same section and the same factor 1/(2S). -/
theorem FiniteWall.normalized_contraction (h : FiniteWall ν n)
    {S : ℝ} (hS : S = ν.real Set.univ) (hp : 0 < S)
    (hA : 0 < A) (hK : 0 < K) (hc : 0 < c)
    (hs : HasDerivAt (fun a => action ν A K c v (Sigma.dilate a n)) 0 1) :
    let n₀ := Sigma.dilate (factor c v) n
    |v| < c ∧ FiniteWall ν n₀ ∧ 0 < width ν n ∧
      (∫ z, 1 - ⟪axis,n z.1 z.2⟫^2 ∂cylinder ν) / (2*S) =
        (∫ z, 1 - ⟪axis,n₀ z.1 z.2⟫^2 ∂cylinder ν) / (2*S) * Real.sqrt (1-v^2/c^2) := by
  have hν : ν Set.univ ≠ 0 := by
    intro hz
    rw [hS, Measure.real, hz, ENNReal.toReal_zero] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨_,_,hz,hv⟩ := h.ceiling hν hA hK hc hs
  have h₀ := h.dilate (show 0 < factor c v from Real.sqrt_pos.mpr hz)
  refine ⟨hv, h₀, div_pos (h.positive hν) (mul_pos (by norm_num) (hS ▸ hp)), ?_⟩
  rw [← h.width_integral hS, ← h₀.width_integral hS]
  exact contraction ν n hz

end Sigma

end MicromagneticDynamicsLaw.Ferri
