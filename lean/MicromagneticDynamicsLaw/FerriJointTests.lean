-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriJointChain
public import MicromagneticDynamicsLaw.FerriBridgeGraph

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriJoint

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace

open Ferri Ferri.Bridge

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {C : Coupled ν K}

/-- The energy on the affine H¹ chart, with the extra joint term. -/
def total (F : Density S) (C : Coupled ν K) (a b : Bridge.Path ν) (t : ℝ) :=
  internal C a b t + F.energy C.R (a.u t) (b.u t)

/-- The entire simultaneous rotation orbit, with the gradients rotated too. -/
def orbit (F : Density S) (C : Coupled ν K) (a b : Bridge.Path ν) (t θ : ℝ) :=
  energyAngle C a b t θ +
    F.energy C.R (rotated C.T (a.u t) θ) (rotated C.T (b.u t) θ)

def flow (F : Density S) (P : Parameters C) (a b : Bridge.Path ν) : Flow (Space ν) :=
  { P.flow a b with E := total F C a b }

/-- Joint Gilbert equation with both physical forces inserted into the
weak variational pairing. The test fields have arbitrary boundary traces. -/
def WeakLLG (F : Density S) (P : Parameters C) (J : TestSpace ν)
    (a b : Bridge.Path ν) (t : ℝ) : Prop :=
  ∀ v z k l, H1 J.jets v k → H1 J.jets z l →
    Tangent C.R (a.u t) v → Tangent C.R (b.u t) z →
    C.variation (a.u t) (b.u t) (a.g t) (b.g t) v z k l +
        F.variation C.R (a.u t) (b.u t) v z =
      (∫ y, ⟪force P.A P.field (C.R.wall (a.u t) y) (a.p t y), v y⟫ ∂cyl ν) +
      (∫ y, ⟪force P.B P.field (-C.R.wall (b.u t) y) (-b.p t y), -z y⟫ ∂cyl ν)

variable {F : Density S} {P : Parameters C} {J : TestSpace ν} {a b : Bridge.Path ν}
    {t T : ℝ}

theorem total_ac (F : Density S) (C : Coupled ν K) (ha : a.AC T) (hb : b.AC T)
    (hs : a.spherical C.R T) (hr : b.spherical C.R T) :
    AbsolutelyContinuousOnInterval (total F C a b) 0 T :=
  (coupled_ac C ha hb hs hr).add (F.ac C.T ha.value hb.value hs hr)

/-- Subtract a fixed pair of physical gradients from the Gilbert forces.
Only the slice at the test time is used. -/
def subtract (f : Flow (Space ν)) (g : Space ν × Space ν) : Flow (Space ν) :=
  { f with q := fun t => { f.q t with g := (f.q t).g - g.1 }
           l := fun t => { f.l t with g := (f.l t).g - g.2 } }

/-- The original Robin relation at reduced forces, together with the work
of the subtracted fields on arbitrary pairs of L² variations. -/
structure Reduction (F : Density S) (P : Parameters C) (J : TestSpace ν)
    (a b : Bridge.Path ν) (t : ℝ) (g : Space ν × Space ν) : Prop where
  atTime : AtTime C J a b ((subtract (P.flow a b) g).q t) ((subtract (P.flow a b) g).l t) t
  work : ∀ v z, F.variation C.R (a.u t) (b.u t) v z = ⟪g.1,v⟫ + ⟪g.2,-z⟫

/-- The weak equation supplies the original test hypotheses after subtracting
the joint variation. In particular no separate equation for the two layers
or stationarity of either individual anisotropy is imposed. -/
theorem WeakLLG.reduce (he : WeakLLG F P J a b t) (ha : Layer J C.R a t)
    (hb : Layer J C.R b t) : ∃ g, Reduction F P J a b t g := by
  let g := F.gradient C.T ha.sphere.self_of_nhds hb.sphere.self_of_nhds
  let f := P.flow a b
  have hw : ∀ v z, F.variation C.R (a.u t) (b.u t) v z = ⟪g.1,v⟫ + ⟪g.2,-z⟫ :=
    F.pairing C.T ha.sphere.self_of_nhds hb.sphere.self_of_nhds
  have hq := first_rep C.T P.A P.field a t ha.sphere.self_of_nhds
  have hl := second_rep C.T P.B P.field b t hb.sphere.self_of_nhds
  have h₁ : ∀ᵐ y ∂cyl ν, (f.q t).g y = force P.A P.field (C.R.wall (a.u t) y) (a.p t y) :=
    prescribed_force hq (frame_llg P.A P.field _ _ _ _ _ _)
  have h₂ : ∀ᵐ y ∂cyl ν, (f.l t).g y = force P.B P.field (-C.R.wall (b.u t) y) (-b.p t y) := by
    filter_upwards [prescribed_force hl (frame_llg P.B P.field _ _ _ _ _ _),
        Lp.coeFn_neg (b.p t)] with y hy hn
    simp only [hn, Pi.neg_apply] at hy
    exact hy
  refine ⟨g, ⟨ha,hb,⟨hq.dx,hq.dt,hq.jx,hq.jp,hq.z,hq.r⟩,
    ⟨hl.dx,hl.dt,hl.jx,hl.jp,hl.z,hl.r⟩,?_⟩,hw⟩
  intro v z k l hv hz ht ht'
  have h := he v z k l hv hz ht ht'
  have e₁ : (∫ y, ⟪force P.A P.field (C.R.wall (a.u t) y) (a.p t y),v y⟫ ∂cyl ν) =
      ⟪(f.q t).g,v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₁] with y hy
    rw [hy]
  have e₂ : (∫ y, ⟪force P.B P.field (-C.R.wall (b.u t) y) (-b.p t y),-z y⟫ ∂cyl ν) =
      ⟪(f.l t).g,-z⟫ := by
    rw [← second_inner]
    apply integral_congr_ae
    filter_upwards [h₂] with y hy
    rw [hy]
  rw [hw, e₁, e₂] at h
  refine ⟨L2.integrable_inner _ _, ?_, ?_⟩
  · simp only [inner_neg_right]
    exact (L2.integrable_inner (𝕜 := ℝ) ((f.l t).g-g.2) z).neg
  · rw [second_inner, ← L2.inner_def]
    change _ = ⟪(f.q t).g-g.1,v⟫ + ⟪(f.l t).g-g.2,-z⟫
    rw [inner_sub_left, inner_sub_left]
    linarith only [h]

namespace Reduction

variable {g : Space ν × Space ν} (r : Reduction F P J a b t g)
include r

/-- The two physical power pairings differentiate the full coupled energy. -/
theorem power :
    HasDerivAt (total F C a b) ((flow F P a b).rate t) t := by
  obtain ⟨_,hd⟩ := r.atTime.first.time
  obtain ⟨_,he⟩ := r.atTime.second.time
  have h := F.deriv C.T hd.value he.value r.atTime.first.sphere r.atTime.second.sphere
  refine (r.atTime.power.add h).congr_deriv ?_
  let f := P.flow a b
  change ⟪(f.q t).g-g.1,a.p t⟫ + ⟪(f.l t).g-g.2,-b.p t⟫ +
    F.variation C.R (a.u t) (b.u t) (a.p t) (b.p t) =
    ⟪(f.q t).g,a.p t⟫ + ⟪(f.l t).g,-b.p t⟫
  rw [r.work, inner_sub_left, inner_sub_left]
  ring

/-- Azimuthal work for the full energy at the simultaneous rotation. -/
theorem angle :
    HasDerivAt (orbit F C a b t) ((flow F P a b).τ t) 0 := by
  have h := F.rotation C.T r.atTime.first.sphere.self_of_nhds r.atTime.second.sphere.self_of_nhds
  refine (r.atTime.angle.add h).congr_deriv ?_
  let f := P.flow a b
  let u := az C.T (a.u t)
  let w := az C.T (b.u t)
  change ⟪(f.q t).g-g.1,u⟫ + ⟪(f.l t).g-g.2,-w⟫ +
    F.variation C.R (a.u t) (b.u t) u w =
    ⟪(f.q t).g,u⟫ + ⟪(f.l t).g,-w⟫
  rw [r.work, inner_sub_left, inner_sub_left]
  ring

variable [CompleteSpace K]

theorem translation (hc : Background C) :
    let f := flow F P a b
    ⟪(f.q t).g, (f.q t).x⟫ + ⟪(f.l t).g, (f.l t).x⟫ = 0 := by
  obtain ⟨k,hk⟩ := r.atTime.first.space
  obtain ⟨l,hl⟩ := r.atTime.second.space
  have h := F.translation C.T J hc.continuity r.atTime.first.sphere.self_of_nhds
    r.atTime.second.sphere.self_of_nhds r.atTime.first.weak.self_of_nhds
    r.atTime.second.weak.self_of_nhds hk hl
  rw [r.work] at h
  have hr := r.atTime.translation hc.poisson hc.continuity
  intro f
  change ⟪(f.q t).g-g.1,a.g t 0⟫ + ⟪(f.l t).g-g.2,-b.g t 0⟫ = 0 at hr
  change ⟪(f.q t).g,a.g t 0⟫ + ⟪(f.l t).g,-b.g t 0⟫ = 0
  rw [inner_sub_left, inner_sub_left] at hr
  linarith only [h,hr]

omit r [CompleteSpace K] [IsFiniteMeasure ν] in
theorem geometry {q : Slice (Space ν)} {v : Space ν}
    (h : ({q with g := v} : Slice (Space ν)).Geometry) : q.Geometry :=
  ⟨h.orth,h.iso,h.skew,h.power,h.axial,h.perp⟩

theorem solves (hc : Background C) : (flow F P a b).Solves t := by
  obtain ⟨h₁,h₂⟩ := r.atTime.ends hc.orientation hc.continuity
  exact ⟨geometry (q := (P.flow a b).q t) (v := ((P.flow a b).q t).g - g.1)
      (r.atTime.first_rep hc.continuity).geometry,
    geometry (q := (P.flow a b).l t) (v := ((P.flow a b).l t).g - g.2)
      (r.atTime.second_rep hc.continuity).geometry,
    frame_llg P.A P.field _ _ _ _ _ _, frame_llg P.B P.field _ _ _ _ _ _,
    r.translation hc, h₁, h₂⟩

omit r in
theorem model (hc : Background C) :
    Model C (subtract (P.flow a b) g) a b :=
  ⟨rfl, ⟨P.match₁, P.match₂⟩, rfl, hc.orientation, hc.poisson, hc.continuity⟩

end Reduction

omit [IsFiniteMeasure ν] in
/-- The joint work is a continuous linear functional of the two L²
increments. Restriction to tangent H¹ tests requires no extra trace data. -/
theorem Density.continuous_variation (F : Density S) {R : Reference ν} (U : Tails R)
    {u w : Space ν} (hu : OnSphere R u) (hw : OnSphere R w) :
    ∃ L : (Space ν × Space ν) →L[ℝ] ℝ,
      ∀ v z, F.variation R u w v z = L (v,z) := by
  let g := F.gradient U hu hw
  refine ⟨((innerSL ℝ g.1).comp (ContinuousLinearMap.fst ℝ _ _)) -
    ((innerSL ℝ g.2).comp (ContinuousLinearMap.snd ℝ _ _)), ?_⟩
  intro v z
  rw [F.pairing U hu hw, inner_neg_right, ← sub_eq_add_neg]
  rfl

/-- Translation invariance of the augmented coupled energy with simultaneous
displacement of the magnetizations and both weak gradients. -/
theorem invariant [CompleteSpace K] (F : Density S) (hc : Background C)
    {u w : Space ν} (g h : Gradient ν) (hu : Integrable u (cyl ν)) (hw : Integrable w (cyl ν))
    (a : ℝ) :
    C.energy (C.R.move a u) (C.R.move a w) (moveGrad a g) (moveGrad a h) +
      F.energy C.R (C.R.move a u) (C.R.move a w) =
      C.energy u w g h + F.energy C.R u w := by
  rw [C.invariant hc.poisson g h hu hw, F.invariant]

/-- The Gilbert forces, velocities and spatial readings are the physical
ones. Subtracting the extra gradients leaves all kinematic readings unchanged. -/
theorem Reduction.read [CompleteSpace K] {g : Space ν × Space ν}
    (r : Reduction F P J a b t g) (hc : Background C) :
    let f := flow F P a b
    f.v₁ t = speed a t ∧ f.v₂ t = speed b t ∧
    f.x t = dx a t ∧ f.y t = dx b t ∧
    f.p₁ t = phase C.R a t ∧ f.p₂ t = -phase C.R b t ∧
    f.W t = Dα P.A P.B (dt a t) (dt b t) ∧
    f.drag t = drag C.R P.A P.B a b t :=
  r.atTime.read (Reduction.model (P := P) (a := a) (b := b) (g := g) hc)

/-- Combined physical density, including the entire two-spin excess. -/
def localEnergy (F : Density S) (C : Coupled ν K) (u w : Space ν)
    (g h : Gradient ν) (p : ℝ × S) :=
  jointDensity C u w g h p + F.Φ (Density.state C.R u w p)

def literal (F : Density S) (C : Coupled ν K) (u w : Space ν) (g h : Gradient ν) :=
  (∫ p, localEnergy F C u w g h p ∂cyl ν) + C.D.jointStray C.R C.M C.N C.μ₀ u w

/-- Direct change of variables in the joint local integral, together
with the covariance identity for the stray field of the combined source. -/
theorem literal_invariant [CompleteSpace K] (F : Density S) (hc : Background C)
    {u w : Space ν} (g h : Gradient ν) (hu : Integrable u (cyl ν)) (hw : Integrable w (cyl ν))
    (a : ℝ) :
    literal F C (C.R.move a u) (C.R.move a w) (moveGrad a g) (moveGrad a h) =
      literal F C u w g h := by
  rw [literal, literal, C.D.joint_invariant C.R hc.poisson _ _ _ _ _ _ hu hw,
    ← integral_shift ν a (localEnergy F C u w g h)]
  congr 1
  apply integral_congr_ae
  filter_upwards [C.R.move_ae a u, C.R.move_ae a w,
    ae_all_iff.mpr (fun i => translate_ae a (g i)), ae_all_iff.mpr (fun i => translate_ae a (h i))]
    with p h₁ h₂ h₃ h₄
  simp only [localEnergy, jointDensity, localDensity, mixedDensity, afDensity, Density.state,
    Anisotropy.density, dmiDensity, term, moveGrad, h₁, h₂, h₃, h₄]
  rfl

theorem literal_eq (F : Density S) {Y : Motion ν} (d : DensityData C Y a b t) :
    Integrable (localEnergy F C (a.u t) (b.u t) (a.g t) (b.g t)) (cyl ν) ∧
    literal F C (a.u t) (b.u t) (a.g t) (b.g t) =
      spatialEnergy C (a.u t) (b.u t) (a.g t) (b.g t) + F.energy C.R (a.u t) (b.u t) := by
  have hj := (spatial_eq C d.sphere₁ d.sphere₂ d.first d.second d.rule₁ d.rule₂).1
  have hi := F.integrable C.T d.sphere₁ d.sphere₂
  refine ⟨hj.add hi, ?_⟩
  unfold literal localEnergy spatialEnergy Density.energy
  rw [integral_add hj hi, add_right_comm]

end MicromagneticDynamicsLaw.FerriJoint
