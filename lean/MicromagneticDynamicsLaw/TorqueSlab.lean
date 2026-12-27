-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorquePoisson
public import MicromagneticDynamicsLaw.TorqueNormalized

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether Noether.Cylinder Fourier.Periodic

variable {L h : ℝ} [Fact (0 < L)]
  (D : Model L h) (A : Exchange (sectionMeasure L h))
  (Φ : Anisotropy (AddCircle L × ℝ)) {μ₀ γe Hz α T : ℝ}
  {m : Path (sectionMeasure L h) T}

theorem material (Di Db : ℝ) (hμ : 0 < μ₀) (hγ : 0 < γe) :
    Material (medium D A Φ Di Db μ₀) (D.M / γe) (μ₀ * γe) := by
  refine ⟨hμ,D.positive,div_pos D.positive hγ,?_,(slab L h).Z,rfl⟩
  change D.M / γe * (μ₀ * γe) = μ₀ * D.M
  field_simp

theorem area_eq (hh : 0 < h) (m : Path (sectionMeasure L h) T) :
    m.Sarea = L*h := by
  rw [Path.Sarea, Measure.real, Cylinder.area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Fact.out : 0 < L).le, ENNReal.toReal_ofReal hh.le]

/-- Physical spin torque defined using the unreduced internal energy. -/
def literal (F : Film (sectionMeasure L h) (Ext L)) (m : Path (sectionMeasure L h) T)
    (t : ℝ) :=
  deriv (fun θ => DMI.internal F (Ferri.Bridge.rotated F.T (m.u t) θ)
    (Ferri.Bridge.rotatedGrad (m.G t) θ)) 0

/-- In the absence of DMI the unreduced and reduced functionals coincide
on the full sphere constraint. This requires only square-integrable gradients. -/
theorem nonchiral_energy (F : Film (sectionMeasure L h) (Ext L))
    {u : Noether.Field (sectionMeasure L h)} (hs : OnSphere F.R u)
    (G : Gradient (sectionMeasure L h)) (hi : F.Di = 0) (hb : F.Db = 0) :
    Integrable (DMI.localDensity F u G) (cyl (sectionMeasure L h)) ∧
    DMI.internal F u G = F.energy u G := by
  apply DMI.internal_eq F hs
  · have hz : dmiDensity 0 0 F.R u G = 0 := by ext p; simp [dmiDensity]
    simp [hi,hb,hz]
  · simp [hi,hb,dmiDensity,Tails.chiral,dmi]

theorem literal_eq (F : Film (sectionMeasure L h) (Ext L)) {t : ℝ}
    (hs : OnSphere F.R (m.u t)) (hi : F.Di = 0) (hb : F.Db = 0) :
    literal F m t = m.spinTorque F t := by
  unfold literal Path.spinTorque Path.orbit
  congr 1
  funext θ
  exact (nonchiral_energy F (Ferri.Bridge.rotated_sphere F.T hs θ) _ hi hb).2

/-- The measured change in the density integral plus the excess stray energy. -/
def energyChange (F : Film (sectionMeasure L h) (Ext L)) (m : Path (sectionMeasure L h) T) :=
  DMI.internal F (m.u T) (m.G T) - DMI.internal F (m.u 0) (m.G 0)

theorem change_eq {F : Film (sectionMeasure L h) (Ext L)}
    {J : TestSpace (sectionMeasure L h)}
    (he : Limits.Evolution m F.R J) (hi : F.Di = 0) (hb : F.Db = 0) :
    energyChange F m = m.change F := by
  rw [energyChange, (nonchiral_energy F (he.sphere T (right_mem_Icc.mpr he.positive.le))
    _ hi hb).2, (nonchiral_energy F (he.sphere 0 (left_mem_Icc.mpr he.positive.le)) _ hi hb).2]
  rfl

theorem mean_literal {F : Film (sectionMeasure L h) (Ext L)}
    {J : TestSpace (sectionMeasure L h)}
    (he : Limits.Evolution m F.R J) (hi : F.Di = 0) (hb : F.Db = 0) :
    meanTorque m F = (∫ t in Ioc 0 T, literal F m t) / T := by
  unfold meanTorque
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact (literal_eq F (m := m) (t := t) (he.sphere t ⟨ht.1.le,ht.2⟩) hi hb).symm

/-- On the actual film, Term I uses the spatial zero extension and the
Helmholtz projection supplied by the exterior test family. -/
theorem slab_termI (Di Db : ℝ) (hμ : 0 < μ₀) (hγ : 0 < γe) (hh : 0 < h)
    {J : TestSpace (sectionMeasure L h)}
    (he : Limits.Evolution m D.P.reference J) (hz : m.axis.z = DMI.z) :
    let F := medium D A Φ Di Db μ₀
    let τ := fun t => μ₀ * D.M^2 * ⟪(slab L h).Z (rot D.P.tails (m.u t)),
      (gradients L).starProjection ((slab L h).Z (plane D.P.tails (m.u t)))⟫
    IntegrableOn τ (Ioc 0 T) ∧
      |((∫ t in Ioc 0 T, τ t) / T) / (2 * (L*h) * (D.M / γe))| ≤
        (μ₀ * γe) * D.M * m.width / 4 ∧
      (∀ t, termI F (m.u t) = τ t) := by
  intro F τ
  have ht (t : ℝ) : termI F (m.u t) = τ t := by
    change μ₀ * D.M^2 * ⟪(slab L h).Z (rot D.P.tails (m.u t)),
      (D.X.exterior (slab L h)).P (plane D.P.tails (m.u t))⟫ = _
    rw [realizes_P D.realizes]
    rfl
  have hb := termI_average (m := m) (material D A Φ Di Db hμ hγ) he hz
  rw [rate,area_eq hh,show (fun t => termI F (m.u t)) = τ from funext ht] at hb
  exact ⟨hb.1,hb.2,ht⟩

/-- Vanishing at almost every time, as in Theorem 1.2(c)(iii). -/
def Vanishes (F : Film (sectionMeasure L h) (Ext L)) (m : Path (sectionMeasure L h) T) :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), termII F (m.u t) = 0

theorem even_vanishes {J : TestSpace (sectionMeasure L h)}
    (hh : 0 < h) (he : Limits.Evolution m D.P.reference J)
    (heven : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ p ∂cyl (sectionMeasure L h),
      D.P.reference.wall (m.u t) (flipZ L p) = D.P.reference.wall (m.u t) p)
    (Di Db μ₀ : ℝ) : Vanishes (medium D A Φ Di Db μ₀) m := by
  filter_upwards [heven,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hi
  exact even_zero D A Φ Di Db μ₀ hh (he.sphere t ⟨hi.1.le,hi.2⟩) ht

/-- A physical zero-cross-term assumption in terms of the axial potential.
With the standard exterior tests the identification is a conclusion. -/
theorem poisson_vanishes {J : TestSpace (sectionMeasure L h)}
    (hX : D.X = TestFamily.exterior L) (he : Limits.Evolution m D.P.reference J)
    (d : ℝ → Ext L)
    (hp : ∀ᵐ t ∂volume.restrict (Ioc 0 T), d t ∈ D.X.gradientSpace ∧
      DMI.Poisson D.X (fun p => refGradient D p + d t p)
        ((slab L h).film.indicator (fun p => D.P.reference.wall (m.u t) p 2 • DMI.z)) ∧
      (∫ p, ⟪rot D.P.tails (m.u t) p, tangent DMI.z (refGradient D p + d t p)⟫
        ∂cyl (sectionMeasure L h)) = 0)
    (Di Db μ₀ : ℝ) : Vanishes (medium D A Φ Di Db μ₀) m := by
  filter_upwards [hp,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hi
  rw [(termII_poisson D A Φ Di Db μ₀ hX (he.sphere t ⟨hi.1.le,hi.2⟩)
    (d t) ht.1 ht.2.1).2, ht.2.2, mul_zero]

end MicromagneticDynamicsLaw.Torque
