-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIDensity
public import MicromagneticDynamicsLaw.NoetherDMI

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}
  {u : Noether.Field ν} (T : Tails R) (hs : OnSphere R u)

/-- Infinitesimal spin rotation about z acting in L². -/
def generator : Noether.Field ν →L[ℝ] Noether.Field ν :=
  (J z).toContinuousLinearMap.compLpL 2 (cyl ν)

theorem generator_ae (v : Noether.Field ν) :
    ∀ᵐ p ∂cyl ν, generator v p = J z (v p) :=
  (J z).toContinuousLinearMap.coeFn_compLp v

def spin : MicromagneticDynamicsLaw.Spin (cyl ν) :=
  ⟨R.wall u, T.meas.add (Lp.aestronglyMeasurable u), hs⟩

/-- Canonical axis for the affine wall, constructed using just the
localized difference from its axial tails. -/
def axis : Axis (spin T hs) where
  z := z
  unit := z_unit
  rot := generator (T.core + u)
  generator := by
    filter_upwards [generator_ae (T.core + u), Anisotropy.offset_ae T u] with p h h'
    change _ = J z (R.wall u p)
    rw [h, ← h', spinJ, spinJ]
    simp [T.axis_x, T.axis_y]

def gradAt (G : Gradient ν) (p : ℝ × S) : Grad := fun i => G i p

/-- The actual planar gradient (∂x m_z, ∂y m_z, 0) in L². -/
def w (G : Gradient ν) : Noether.Field ν :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight (!₂[1,0,0] : Vec)).compLpL
    2 (cyl ν) (G 0) +
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight (!₂[0,1,0] : Vec)).compLpL
    2 (cyl ν) (G 1)

theorem w_ae (G : Gradient ν) : ∀ᵐ p ∂cyl ν, w G p = planar (gradAt G p) := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight (!₂[1,0,0] : Vec)
  let K := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight (!₂[0,1,0] : Vec)
  unfold w
  filter_upwards [Lp.coeFn_add (L.compLpL 2 (cyl ν) (G 0)) (K.compLpL 2 (cyl ν) (G 1)),
      L.coeFn_compLp (G 0), K.coeFn_compLp (G 1)] with p h hL hK
  rw [h, Pi.add_apply]
  change L.compLp (G 0) p + K.compLp (G 1) p = _
  rw [hL, hK]
  ext i
  fin_cases i <;> simp [L, K, planar, gradAt]

/-- Rotation in the same affine chart, so the reference stays fixed. -/
def orbit (t : ℝ) : Noether.Field ν :=
  u + (Real.cos t - 1) • (axis T hs).transverse + Real.sin t • (axis T hs).rot

@[simp] theorem orbit_zero : orbit T hs 0 = u := by simp [orbit]

theorem orbit_deriv : HasDerivAt (orbit T hs) (axis T hs).rot 0 := by
  unfold orbit
  refine ((((Real.hasDerivAt_cos 0).sub_const 1).smul_const
    (axis T hs).transverse).const_add u |>.add
    ((Real.hasDerivAt_sin 0).smul_const (axis T hs).rot)).congr_deriv ?_
  simp

theorem orbit_ae (t : ℝ) :
    ∀ᵐ p ∂cyl ν, R.wall (orbit T hs t) p = rotate t (R.wall u p) := by
  let a := axis T hs
  filter_upwards [a.transverse_ae, a.generator,
    Lp.coeFn_add (u + (Real.cos t - 1) • a.transverse) (Real.sin t • a.rot),
    Lp.coeFn_add u ((Real.cos t - 1) • a.transverse),
    Lp.coeFn_smul (Real.cos t - 1) a.transverse,
    Lp.coeFn_smul (Real.sin t) a.rot] with p ht hr h1 h2 h3 h4
  change a.transverse p = R.wall u p - ⟪z, R.wall u p⟫ • z at ht
  change a.rot p = J z (R.wall u p) at hr
  change R.r p + (u + (Real.cos t - 1) • a.transverse + Real.sin t • a.rot) p = _
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
    ht, hr, spinJ, dot]
  ext i
  fin_cases i <;> simp [rotate, Reference.wall, z] <;> ring

theorem orbit_unit (t : ℝ) : OnSphere R (orbit T hs t) := by
  filter_upwards [orbit_ae T hs t, hs] with p h h'
  rw [h, rotate_norm, h']


def orbitGrad (G : Gradient ν) (t : ℝ) : Gradient ν :=
  fun i => G i + (1 - Real.cos t) • generator (generator (G i)) +
    Real.sin t • generator (G i)

@[simp] theorem orbitGrad_zero (G : Gradient ν) : orbitGrad G 0 = G := by
  ext i : 1
  simp [orbitGrad]

theorem orbitGrad_deriv (G : Gradient ν) (i : Fin 3) :
    HasDerivAt (fun t => orbitGrad G t i) (generator (G i)) 0 := by
  refine ((((Real.hasDerivAt_cos 0).const_sub 1).smul_const
    (generator (generator (G i)))).const_add (G i) |>.add
    ((Real.hasDerivAt_sin 0).smul_const (generator (G i)))).congr_deriv ?_
  simp

theorem orbitGrad_ae (G : Gradient ν) (t : ℝ) :
    ∀ᵐ p ∂cyl ν, ∀ i, orbitGrad G t i p = rotate t (G i p) := by
  apply ae_all_iff.mpr
  intro i
  let v := generator (generator (G i))
  filter_upwards [generator_ae (G i), generator_ae (generator (G i)),
    Lp.coeFn_add (G i + (1 - Real.cos t) • v) (Real.sin t • generator (G i)),
    Lp.coeFn_add (G i) ((1 - Real.cos t) • v), Lp.coeFn_smul (1 - Real.cos t) v,
    Lp.coeFn_smul (Real.sin t) (generator (G i))] with p h k h1 h2 h3 h4
  change v p = _ at k
  unfold orbitGrad
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, k, h,
    spinJ, spinJ]
  ext j
  fin_cases j <;> simp [rotate] <;> ring

theorem energy_noether (G : Gradient ν) (Di Db t : ℝ) :
    energy (cyl ν) Di Db (R.wall u) (gradAt G) t =
      ∫ p, dmiDensity Di Db R (orbit T hs t) (orbitGrad G t) p ∂cyl ν := by
  apply integral_congr_ae
  filter_upwards [orbit_ae T hs t, orbitGrad_ae G t] with p h k
  simp only [dmiDensity, term, h, k, rotated, density, gradAt, bulk, inter]
  ring

/-- For the original two densities, only the unrotated planar product
rule is required. The proof retains the vertical twist on both faces. -/
theorem torque_of_products [SigmaFinite ν] {G : Gradient ν}
    (hg : ∀ i, Integrable (G i) (cyl ν)) {Y : Motion ν} (hd : PlanarProducts Y R u G)
    (Di Db : ℝ) :
    HasDerivAt (fun t => ∫ p, dmiDensity Di Db R (orbit T hs t) (orbitGrad G t) p ∂cyl ν)
      ((axis T hs).torque Di Db (w G)) 0 := by
  have hp : Products (cyl ν) (R.wall u) (gradAt G) := term_int T hs hg
  have h := energy_axis (axis T hs) rfl hp (w_ae G) Di Db
  have e (i j : Fin 3) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
      face (cyl ν) (spin T hs).m (gradAt G) i j = 0 :=
    (hd i j hi hj).integral_zero
  rw [e 1 0 (.inr rfl) (.inl rfl), e 0 1 (.inl rfl) (.inr rfl),
    e 0 0 (.inl rfl) (.inl rfl), e 1 1 (.inr rfl) (.inr rfl)] at h
  simp only [sub_zero, add_zero, mul_zero] at h
  simp_rw [← energy_noether T hs]
  exact h

end MicromagneticDynamicsLaw.DMI
