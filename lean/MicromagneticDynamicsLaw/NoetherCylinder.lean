-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherSlab
public import MicromagneticDynamicsLaw.NoetherDMI
public import MicromagneticDynamicsLaw.NoetherProfile

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! The physical periodic cross section and its exterior. -/

namespace Cylinder

open Set
open scoped ENNReal

variable (L : ℝ) [Fact (0 < L)] (h : ℝ)

/-- The exterior transverse measure is length on the circle of period
L times Lebesgue measure in z. -/
abbrev transverse : Measure (AddCircle L × ℝ) :=
  (volume : Measure (AddCircle L)).prod volume

def slab : Slab (transverse L) where
  region := univ ×ˢ Ioo (-h/2) (h/2)
  measurable := MeasurableSet.univ.prod measurableSet_Ioo

abbrev sectionMeasure : Measure (AddCircle L × ℝ) := (slab L h).inside

theorem inside_eq : sectionMeasure L h =
    (volume : Measure (AddCircle L)).prod (volume.restrict (Ioo (-h/2) (h/2))) := by
  simpa only [Measure.restrict_univ, sectionMeasure, Slab.inside, slab, transverse] using
    (Measure.prod_restrict (μ := (volume : Measure (AddCircle L)))
      (ν := (volume : Measure ℝ)) univ (Ioo (-h/2) (h/2))).symm

theorem area : sectionMeasure L h univ = ENNReal.ofReal L * ENNReal.ofReal h := by
  unfold sectionMeasure Slab.inside slab transverse
  rw [Measure.restrict_apply_univ, Measure.prod_prod, AddCircle.measure_univ, Real.volume_Ioo]
  congr 2
  ring

instance : IsFiniteMeasure (sectionMeasure L h) where
  measure_univ_lt_top := by
    rw [area]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

def side (a : ℝ) :
    (ℝ × AddCircle L × ℝ) ≃ᵐ (ℝ × AddCircle L × ℝ) :=
  (MeasurableEquiv.refl _).prodCongr
    ((MeasurableEquiv.addRight (a : AddCircle L)).prodCongr (MeasurableEquiv.refl _))

/-- The second planar motion wraps y by the physical period. -/
def lateral : Motion (sectionMeasure L h) where
  map := side L
  mp a := by
    rw [inside_eq]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((measurePreserving_add_right (volume : Measure (AddCircle L)) (a : AddCircle L)).prod
        (MeasurePreserving.id (volume.restrict (Ioo (-h/2) (h/2)))))

theorem shift_continuous (w : Field (sectionMeasure L h)) :
    Continuous (fun a => translate (sectionMeasure L h) a w) :=
  continuous_translate w

/-- Assemble the material and reference data with the actual exterior
Helmholtz projection and zero extension. -/
def film (P : Profile (sectionMeasure L h)) (X : TestSpace (transverse L))
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
    (Di Db M μ₀ : ℝ) : Film (sectionMeasure L h) (Field (transverse L)) where
  R := P.reference
  T := P.tails
  D := X.exterior (slab L h)
  A := A
  Φ := Φ
  Di := Di
  Db := Db
  M := M
  μ₀ := μ₀

end Cylinder

end MicromagneticDynamicsLaw.Noether
