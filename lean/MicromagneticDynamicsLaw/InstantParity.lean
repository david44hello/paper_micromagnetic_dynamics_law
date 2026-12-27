-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.TorqueField

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Torque

open Noether Noether.Cylinder _root_.MicromagneticDynamicsLaw.Fourier Fourier.Periodic Wall

variable {L h : ℝ} [Fact (0 < L)] (D : Model L h)

/-- Axial-source field in gradient units, without projection onto a
particular spin's tangent plane. -/
def normalSource (u : Noether.Field (sectionMeasure L h)) (p : Point L) :=
  -D.M⁻¹ • D.P.H p + (D.X.exterior (slab L h)).interior (verticalPart u) p

/-- Under depth reflection of the normal spin component at a single time,
both in-plane components of the axial-source field change sign. -/
theorem instantaneous_odd (hh : 0 < h) (u : Noether.Field (sectionMeasure L h))
    (he : ∀ᵐ p ∂cyl (sectionMeasure L h),
      D.P.reference.wall u (flipZ L p) 2 = D.P.reference.wall u p 2) :
    ∀ᵐ p ∂cyl (sectionMeasure L h), ∀ i : Fin 3, i ≠ 2 →
      normalSource D u (flipZ L p) i = -normalSource D u p i := by
  let B := Cylinder.slab L h
  let A := D.X.exterior B
  let v := verticalPart u
  have hm := (flip_inside L h).quasiMeasurePreserving
  have hneg : ∀ᵐ p ∂cyl B.inside, spinFlip (v (flipZ L p)) = (-v) p := by
    filter_upwards [he, verticalPart_ae u, hm.ae (verticalPart_ae u), Lp.coeFn_neg v]
      with p hp hu hv hn
    change (D.P.r p.1 + u (flipZ L p)) 2 = (D.P.r p.1 + u p) 2 at hp
    rw [PiLp.add_apply, PiLp.add_apply] at hp
    rw [hn, Pi.neg_apply]
    dsimp only [v]
    rw [hu,hv,add_left_cancel hp]
    ext i
    fin_cases i <;> simp [spinFlip,DMI.z]
  have href := D.reference_x_eq hh
  have hv := interior_reflection D.realizes v (-v) hneg
  change ∀ᵐ p ∂cyl B.inside, spinFlip (A.interior v (flipZ L p)) = A.interior (-v) p at hv
  rw [map_neg] at hv
  filter_upwards [hv, Lp.coeFn_neg (A.interior v), href, hm.ae href,
    D.P.H_y, hm.ae D.P.H_y] with p hfield hn hx hx' hy hy' i hi
  rw [hn, Pi.neg_apply] at hfield
  have hv' := congrArg spinFlip hfield
  rw [spinFlip_invol, map_neg] at hv'
  unfold normalSource
  change (-D.M⁻¹ • D.P.H (flipZ L p) + A.interior v (flipZ L p)) i =
      -(-D.M⁻¹ • D.P.H p + A.interior v p) i
  rw [hv']
  fin_cases i
  · simp [-flipZ_apply, PiLp.add_apply, PiLp.smul_apply, hx', hx, spinFlip]
    simp [sheetField_odd]
    ring
  · simp [-flipZ_apply, PiLp.add_apply, PiLp.smul_apply, hy, hy', spinFlip]
  · contradiction

end MicromagneticDynamicsLaw.Torque
