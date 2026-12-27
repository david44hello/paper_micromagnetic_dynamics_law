-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.Chiral

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-- Rotation acts on the spin and on each spatial derivative, with the
spatial frame fixed. -/
def rotate (t : ℝ) (m : Vec) : Vec :=
  !₂[Real.cos t * m 0 - Real.sin t * m 1, Real.sin t * m 0 + Real.cos t * m 1, m 2]

def z : Vec := !₂[0, 0, 1]

theorem dot (v w : Vec) :
    ⟪v,w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  rw [dot_eq, dotProduct, Fin.sum_univ_three]

theorem z_unit : ‖z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, dot]
  norm_num [z]

theorem spinJ (m : Vec) : J z m = !₂[-m 1, m 0, 0] := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  change WithLp.ofLp (J z m) = _
  rw [J_apply]
  ext i
  fin_cases i <;> simp [cross_apply, z]

theorem rotate_norm (t : ℝ) (m : Vec) : ‖rotate t m‖ = ‖m‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, dot, dot]
  simp [rotate]
  linear_combination (m 0 ^ 2 + m 1 ^ 2) * Real.sin_sq_add_cos_sq t

abbrev Grad := Fin 3 → Vec

/-- Interfacial density with the identical vertical terms cancelled. -/
def inter (m : Vec) (g : Grad) : ℝ :=
  m 2 * (g 0 0 + g 1 1) - (m 0 * g 0 2 + m 1 * g 1 2)

/-- Full three-dimensional bulk density, including both vertical terms. -/
def bulk (m : Vec) (g : Grad) : ℝ :=
  m 0 * (g 1 2 - g 2 1) + m 1 * (g 2 0 - g 0 2) + m 2 * (g 0 1 - g 1 0)

def density (Di Db : ℝ) (m : Vec) (g : Grad) : ℝ :=
  Di * inter m g + Db * bulk m g

def rotated (Di Db t : ℝ) (m : Vec) (g : Grad) : ℝ :=
  density Di Db (rotate t m) (fun i => rotate t (g i))

def along (m : Vec) (g : Grad) := m 0 * g 0 2 + m 1 * g 1 2
def across (m : Vec) (g : Grad) := -m 1 * g 0 2 + m 0 * g 1 2
def twist (m : Vec) (g : Grad) := m 1 * g 2 0 - m 0 * g 2 1

/-- Product rule for the derivative in direction i of m_z m_j. -/
def flux (i j : Fin 3) (m : Vec) (g : Grad) := m 2 * g i j + m j * g i 2

def divM (m : Vec) (g : Grad) := flux 0 0 m g + flux 1 1 m g
def divJ (m : Vec) (g : Grad) := flux 1 0 m g - flux 0 1 m g

theorem twist_rotate (t : ℝ) (m : Vec) (g : Grad) :
    twist (rotate t m) (fun i => rotate t (g i)) = twist m g := by
  simp [twist, rotate]
  linear_combination (m 1 * g 2 0 - m 0 * g 2 1) * Real.sin_sq_add_cos_sq t

/-- Exact finite rotation. In particular the vertical twist contributes
only a constant to the energy along the orbit. -/
theorem rotated_eq (Di Db t : ℝ) (m : Vec) (g : Grad) :
    rotated Di Db t m g =
      Real.cos t * (Di * (divM m g - 2 * along m g) - Db * (divJ m g - 2 * across m g)) +
      Real.sin t * (Di * (divJ m g - 2 * across m g) + Db * (divM m g - 2 * along m g)) +
      Db * twist m g := by
  rw [← twist_rotate t]
  simp [rotated, density, inter, bulk, divM, divJ, flux, twist, along, across, rotate]
  ring

theorem harmonic (a b c : ℝ) :
    HasDerivAt (fun t => Real.cos t * a + Real.sin t * b + c) b 0 := by
  simpa using (((Real.hasDerivAt_cos 0).mul_const a).add
    ((Real.hasDerivAt_sin 0).mul_const b)).add_const c

/-- The two pointwise divergence terms in Theorem 1.2(d). -/
theorem density_deriv (Di Db : ℝ) (m : Vec) (g : Grad) :
    HasDerivAt (fun t => rotated Di Db t m g)
      (Di * (divJ m g - 2 * across m g) + Db * (divM m g - 2 * along m g)) 0 := by
  simp_rw [rotated_eq]
  exact harmonic _ _ _

section Integrals

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {m : X → Vec} {g : X → Grad}

/-- Physical products occurring in the expanded div, curl and twist.
For a unit spin, integrability of the spatial derivatives suffices. -/
def Products (μ : Measure X) (m : X → Vec) (g : X → Grad) : Prop :=
  ∀ i j k : Fin 3, Integrable (fun p => m p j * g p i k) μ

theorem Products.flux_int (h : Products μ m g) (i j : Fin 3) :
    Integrable (fun p => flux i j (m p) (g p)) μ :=
  (h i 2 j).add (h i j 2)

theorem Products.along_int (h : Products μ m g) :
    Integrable (fun p => along (m p) (g p)) μ :=
  (h 0 0 2).add (h 1 1 2)

theorem Products.across_int (h : Products μ m g) :
    Integrable (fun p => across (m p) (g p)) μ := by
  simpa only [across, neg_mul, Pi.neg_apply] using (h 0 1 2).neg.fun_add (h 1 0 2)

def energy (μ : Measure X) (Di Db : ℝ) (m : X → Vec) (g : X → Grad) (t : ℝ) :=
  ∫ p, rotated Di Db t (m p) (g p) ∂μ

theorem integral_harmonic {a b c : X → ℝ} (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) :
    HasDerivAt (fun t => ∫ p, Real.cos t * a p + Real.sin t * b p + c p ∂μ)
      (∫ p, b p ∂μ) 0 := by
  refine (harmonic (∫ p, a p ∂μ) (∫ p, b p ∂μ) (∫ p, c p ∂μ)).congr_of_eventuallyEq ?_
  filter_upwards with t
  rw [integral_add ((ha.const_mul _).fun_add (hb.const_mul _)) hc,
    integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]


/-- Directional product integrals, before imposing any boundary condition. -/
def face (μ : Measure X) (m : X → Vec) (g : X → Grad) (i j : Fin 3) :=
  ∫ p, flux i j (m p) (g p) ∂μ

/-- Rotation of the original integral is differentiated by a finite
harmonic expansion, even on an unbounded domain. -/
theorem energy_deriv (h : Products μ m g) (Di Db : ℝ) :
    HasDerivAt (energy μ Di Db m g)
      (Di * (face μ m g 1 0 - face μ m g 0 1 -
        2 * ∫ p, across (m p) (g p) ∂μ) +
       Db * (face μ m g 0 0 + face μ m g 1 1 -
        2 * ∫ p, along (m p) (g p) ∂μ)) 0 := by
  have hm : Integrable (fun p => divM (m p) (g p)) μ :=
    (h.flux_int 0 0).add (h.flux_int 1 1)
  have hj : Integrable (fun p => divJ (m p) (g p)) μ :=
    (h.flux_int 1 0).sub (h.flux_int 0 1)
  have hu := hm.sub' (h.along_int.const_mul 2)
  have hv := hj.sub' (h.across_int.const_mul 2)
  have hk : Integrable (fun p => twist (m p) (g p)) μ := (h 2 1 0).sub (h 2 0 1)
  unfold energy
  simp_rw [rotated_eq]
  refine (integral_harmonic ((hu.const_mul Di).sub' (hv.const_mul Db))
    ((hv.const_mul Di).fun_add (hu.const_mul Db)) (hk.const_mul Db)).congr_deriv ?_
  rw [integral_add (hv.const_mul Di) (hu.const_mul Db), integral_const_mul, integral_const_mul,
    integral_sub hj (h.across_int.const_mul 2), integral_sub hm (h.along_int.const_mul 2),
    integral_const_mul, integral_const_mul]
  unfold divM divJ face
  rw [integral_sub (h.flux_int _ _) (h.flux_int _ _),
    integral_add (h.flux_int _ _) (h.flux_int _ _)]

end Integrals


section Axis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {q : Spin μ} (a : Axis q) (ha : a.z = z)
  {g : X → Grad} {w : Field μ}

def planar (g : Grad) : Vec := !₂[g 0 2, g 1 2, 0]

include ha

theorem pair_along (hw : ∀ᵐ p ∂μ, w p = planar (g p)) :
    ⟪a.transverse, w⟫ = ∫ p, along (q.m p) (g p) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.transverse_ae, hw] with p ht hg
  rw [ht, hg, ha, dot]
  simp [z, planar, along]

theorem pair_across (hw : ∀ᵐ p ∂μ, w p = planar (g p)) :
    ⟪a.rot, w⟫ = ∫ p, across (q.m p) (g p) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.generator, hw] with p ht hg
  rw [ht, hg, ha, spinJ, dot]
  simp [planar, across]

/-- Full derivative including outward fluxes. The two x fluxes may be
discarded only after accounting for the ends. -/
theorem energy_axis (h : Products μ q.m g) (hw : ∀ᵐ p ∂μ, w p = planar (g p)) (Di Db : ℝ) :
    HasDerivAt (energy μ Di Db q.m g)
      (a.torque Di Db w + Di * (face μ q.m g 1 0 - face μ q.m g 0 1) +
        Db * (face μ q.m g 0 0 + face μ q.m g 1 1)) 0 := by
  refine (energy_deriv h Di Db).congr_deriv ?_
  rw [Axis.torque, Axis.chiralField, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    pair_across a ha hw, pair_along a ha hw]
  ring

end Axis

end MicromagneticDynamicsLaw.DMI
