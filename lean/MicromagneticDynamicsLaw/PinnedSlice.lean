-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DMIOrbit
public import MicromagneticDynamicsLaw.WallLaw
public import MicromagneticDynamicsLaw.FerriBridgeEnds

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! Physical fields at one time in Theorem 1.1(a).
The uniform applied field is represented by its scalar amplitude. Only
the pinning variation on this slice and the localized torque are L² inputs.
The internal L² representative will follow from the Gilbert equation. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

abbrev Space (ν : Measure S) := Noether.Field ν

/-- γ = γ₀, H = H_z, and s γ = μ₀ Mₛ. -/
structure Drive (ν : Measure S) where
  α : ℝ
  β : ℝ
  s : ℝ
  γ : ℝ
  u : ℝ
  H : ℝ
  pol : Vec
  d : ℝ × S → ℝ
  localized : MemLp d 2 (Noether.cyl ν)

namespace Drive

variable (D : Drive ν)

def load := 2 * ν.real univ * (D.s * D.γ * D.H)

theorem weighted_mem :
    MemLp (fun y => D.d y • D.pol) 2 (Noether.cyl ν) := by
  have h := D.localized.norm.mul_const ‖D.pol‖
  refine h.of_le (D.localized.aestronglyMeasurable.smul aestronglyMeasurable_const) ?_
  filter_upwards with y
  rw [norm_smul, norm_mul, norm_norm, norm_norm]

def weighted : Space ν := D.weighted_mem.toLp _

variable {q : Spin (Noether.cyl ν)}

def sot (q : Spin (Noether.cyl ν)) : Space ν := (D.s * D.γ) • q.turn D.weighted

theorem sot_ae (q : Spin (Noether.cyl ν)) :
    ∀ᵐ y ∂Noether.cyl ν, D.sot q y = (D.s * (D.γ * D.d y)) • J (q.m y) D.pol := by
  have hw : ∀ᵐ y ∂Noether.cyl ν, D.weighted y = D.d y • D.pol := D.weighted_mem.coeFn_toLp
  filter_upwards [hw, q.turn_ae D.weighted, Lp.coeFn_smul (D.s * D.γ) (q.turn D.weighted)]
    with y h ht hs
  rw [sot, hs, Pi.smul_apply, ht, h, map_smul, smul_smul, mul_assoc]


/-- Pointwise inputs. g and b are the internal and pinning tangent
variations. The effective field itself can have nonzero axial tails. -/
structure Equation (q : Spin (Noether.cyl ν)) (x p b : Space ν)
    (g H_eff : ℝ × S → Vec) : Prop where
  effective : ∀ᵐ y ∂Noether.cyl ν,
    (D.s * D.γ) • tangent (q.m y) (H_eff y) =
      -g y - b y + (D.s * D.γ * D.H) • tangent (q.m y) Ferri.axis
  gilbert : ∀ᵐ y ∂Noether.cyl ν, Gilbert (q.m y) (p y) (D.u • x y)
    (H_eff y) D.pol D.α D.β D.γ (D.d y)

def applied (a : Axis q) := (D.s * D.γ * D.H) • a.axial

/-- The internal variation determined by the equation on this slice. -/
def internal (a : Axis q) (x p b : Space ν) : Space ν :=
  D.applied a - b - D.sot q -
    D.s • (q.turn p + D.α • p + (q.turn (D.u • x) + D.β • (D.u • x)))

theorem force (a : Axis q) (x p b : Space ν) :
    q.Force p (D.u • x) (D.internal a x p b) b (D.applied a) (D.sot q) D.α D.β D.s := by
  unfold Spin.Force internal
  abel

theorem internal_ae (a : Axis q) (hz : a.z = Ferri.axis)
    {x p b : Space ν} {g H_eff : ℝ × S → Vec}
    (hx : q.Tangent x) (hp : q.Tangent p) (he : D.Equation q x p b g H_eff) :
    ⇑(D.internal a x p b) =ᵐ[Noether.cyl ν] g := by
  let w := D.u • x
  let A := q.turn p + D.α • p
  let B := q.turn w + D.β • w
  let i := D.internal a x p b
  have hf : D.s • (A + B) = -i - b + D.applied a - D.sot q := D.force a x p b
  filter_upwards [q.unit, hx, hp, he.gilbert, he.effective, q.turn_ae p, q.turn_ae w,
    Lp.coeFn_smul D.u x, Lp.coeFn_smul D.α p, Lp.coeFn_smul D.β w,
    Lp.coeFn_add (q.turn p) (D.α • p), Lp.coeFn_add (q.turn w) (D.β • w),
    Lp.coeFn_add A B, Lp.coeFn_smul D.s (A+B), Lp.coeFn_neg i, Lp.coeFn_sub (-i) b,
    Lp.coeFn_add (-i-b) (D.applied a), Lp.coeFn_sub (-i-b+D.applied a) (D.sot q),
    D.sot_ae q, Lp.coeFn_smul (D.s * D.γ * D.H) a.axial, a.axial_ae]
    with y hm ht hv hllg hh hjp hjw hw hα hβ hA hB hadd hs hi hb ha hsub hso hz' hax
  have hw' : w y = D.u • x y := hw
  have htz : ⟪q.m y, D.u • x y⟫ = 0 := by rw [real_inner_smul_right, ht, mul_zero]
  have hpoint := force_form _ _ _ _ _ _ _ _ _ hm hv htz hllg
  have hf' := congrArg (fun z : Space ν => z y) hf
  change A y = _ at hA
  change B y = _ at hB
  change D.applied a y = _ at hz'
  simp only [hs,hadd,hA,hB,hjp,hjw,hα,hβ,hw',hsub,ha,hb,hi,hso,hz',hax,hz,
    Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply] at hf'
  rw [hpoint, smul_sub, ← mul_smul, ← mul_smul, hh] at hf'
  have hn := sub_left_inj.mp hf'
  have hn' := add_right_cancel hn
  exact neg_injective (sub_left_inj.mp hn').symm

/-- The literal signed torque and pinning contributions of Theorem 1.1. -/
def sotForce (m : ℝ × S → Vec) (x : Space ν) :=
  -(D.s * D.γ) * ∫ y, D.d y * ⟪D.pol, J (m y) (x y)⟫ ∂Noether.cyl ν

def sotPower (m : ℝ × S → Vec) (p : Space ν) :=
  -(D.s * D.γ) * ∫ y, D.d y * ⟪J (m y) D.pol, p y⟫ ∂Noether.cyl ν

def net (m : ℝ × S → Vec) (x b : Space ν) :=
  D.load + D.β * D.s * D.u * ‖x‖^2 + D.sotForce m x - (-⟪b,x⟫)

theorem integrable_sot (q : Spin (Noether.cyl ν)) (v : Space ν) :
    Integrable (fun y => D.d y * ⟪J (q.m y) D.pol, v y⟫) (Noether.cyl ν) ∧
    Integrable (fun y => D.d y * ⟪D.pol, J (q.m y) (v y)⟫) (Noether.cyl ν) := by
  have hw : ∀ᵐ y ∂Noether.cyl ν, D.weighted y = D.d y • D.pol := D.weighted_mem.coeFn_toLp
  constructor
  · apply (L2.integrable_inner (𝕜 := ℝ) (q.turn D.weighted) v).congr
    filter_upwards [hw, q.turn_ae D.weighted] with y h he
    rw [he, h, map_smul, real_inner_smul_left]
  · apply (L2.integrable_inner (𝕜 := ℝ) D.weighted (q.turn v)).congr
    filter_upwards [hw, q.turn_ae v] with y h he
    rw [he, h, real_inner_smul_left]

theorem sot_force (q : Spin (Noether.cyl ν)) (x : Space ν) :
    ⟪D.sot q,x⟫ = D.sotForce q.m x := by
  rw [sotForce, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.sot_ae q] with y hy
  rw [hy, real_inner_smul_left, J_skew, real_inner_comm D.pol]
  ring

theorem sot_power (q : Spin (Noether.cyl ν)) (p : Space ν) :
    -⟪D.sot q,p⟫ = D.sotPower q.m p := by
  rw [sotPower, L2.inner_def, ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.sot_ae q] with y hy
  rw [hy, real_inner_smul_left]
  ring

end Drive

end MicromagneticDynamicsLaw.Pinned
