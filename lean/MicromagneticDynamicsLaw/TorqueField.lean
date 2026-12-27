-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueSlice
public import MicromagneticDynamicsLaw.Fourier

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether Noether.Cylinder Fourier.Periodic

variable {L h : ℝ} [Fact (0 < L)] (D : Model L h)
  {u : Noether.Field (sectionMeasure L h)}
  (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
  (Di Db μ₀ : ℝ)

/-- Periodic film with the prescribed reference Maxwell field, actual zero
extension, and exterior gradient projection. -/
abbrev medium :=
  film L h D.P D.X A Φ Di Db D.M μ₀

/-- The affine increment for the axial wall differs from its pure z
component by the negative y component of the reference. -/
def verticalPart (u : Noether.Field (sectionMeasure L h)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight DMI.z).compLpL
    2 (cyl (sectionMeasure L h)) u

theorem verticalPart_ae (u : Noether.Field (sectionMeasure L h)) :
    ∀ᵐ p ∂cyl (sectionMeasure L h), verticalPart u p = u p 2 • DMI.z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight DMI.z).coeFn_compLp u

theorem axial_correction (hs : OnSphere D.P.reference u) :
    (D.X.exterior (slab L h)).interior (DMI.axialIncrement D.P.tails hs) =
      (D.X.exterior (slab L h)).interior (verticalPart u) := by
  let v := DMI.axialIncrement D.P.tails hs
  let w := verticalPart u
  have he : ∀ᵐ p ∂cyl (sectionMeasure L h), (v-w) p = !₂[0,-D.P.r p.1 1,0] := by
    filter_upwards [Lp.coeFn_sub v w, DMI.axial_wall D.P.tails hs, verticalPart_ae u]
      with p hsub hv hw
    change D.P.r p.1 + v p = (D.P.r p.1 + u p) 2 • DMI.z at hv
    change w p = _ at hw
    rw [hsub, Pi.sub_apply, hw, eq_sub_of_add_eq' hv]
    ext i
    fin_cases i <;> simp [DMI.z, D.P.r_x]
  have hp := easy_axis_P (v-w) (fun x _ => -D.P.r x 1) he
  rw [map_sub, sub_eq_zero] at hp
  rw [realizes_interior D.realizes, realizes_interior D.realizes]
  change (cylinder L h).Z.adjoint ((cylinder L h).P v) =
    (cylinder L h).Z.adjoint ((cylinder L h).P w)
  rw [hp]

/-- The pairing of the infinite axial background is taken only in the film.
The correction is obtained from the scalar contrast m_z minus reference z. -/
theorem termII_formula (hs : OnSphere D.P.reference u) :
    termII (medium D A Φ Di Db μ₀) u =
    μ₀ * D.M^2 * (∫ p, ⟪-D.M⁻¹ • D.P.H p +
      (D.X.exterior (slab L h)).interior (verticalPart u) p, rot D.P.tails u p⟫
        ∂cyl (sectionMeasure L h)) := by
  let E := D.X.exterior (slab L h)
  let v := DMI.axialIncrement D.P.tails hs
  let r := rot D.P.tails u
  rw [termII, axialField_eq (medium D A Φ Di Db μ₀) hs, real_inner_comm, L2.inner_def, ← axial_correction D hs]
  apply congrArg (fun a : ℝ => μ₀ * D.M^2 * a)
  apply integral_congr_ae
  filter_upwards [DMI.gradZ_ae D.P.tails hs E D.positive.ne',
    (DMI.axis D.P.tails hs).generator] with p hp hr
  change r p = J DMI.z (D.P.reference.wall u p) at hr
  have hz : ⟪DMI.z, r p⟫ = 0 := by rw [hr, real_inner_comm, J_orth_left]
  change ⟪DMI.gradZ D.P.tails hs E D.M p, r p⟫ =
    ⟪-D.M⁻¹ • D.P.H p + E.interior v p, r p⟫
  rw [hp, real_inner_smul_left, tangent_pair _ _ _ hz]
  change -D.M⁻¹ * ⟪D.P.H p - D.M • E.interior v p, r p⟫ = _
  rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  have hm := D.positive
  field_simp
  ring

/-- Evenness of the spin at this instant suffices for cancellation.
Neither an even exterior field nor persistence of the symmetry is assumed. -/
theorem even_zero (hh : 0 < h) (hs : OnSphere D.P.reference u)
    (he : ∀ᵐ p ∂cyl (sectionMeasure L h),
      D.P.reference.wall u (flipZ L p) = D.P.reference.wall u p) :
    termII (medium D A Φ Di Db μ₀) u = 0 := by
  rw [termII_formula D A Φ Di Db μ₀ hs]
  have hf := (flip_inside L h).quasiMeasurePreserving
  apply D.even_torque hh
  · filter_upwards [he, verticalPart_ae u, hf.ae (verticalPart_ae u)] with p hp hu hv
    change D.P.r p.1 + u (flipZ L p) = D.P.r p.1 + u p at hp
    have hw := add_left_cancel hp
    rw [hu, hv, hw]
    simp [DMI.z]
  · have hr : ∀ᵐ p ∂cyl (sectionMeasure L h),
        rot D.P.tails u p = J DMI.z (D.P.reference.wall u p) :=
      (DMI.axis D.P.tails hs).generator
    filter_upwards [he, hr, hf.ae hr] with p hp h₀ h₁
    rw [h₀, h₁, hp, DMI.spinJ]
    simp

/-- The explicit decomposition for the derivative of the original
density integral, before any use of Gilbert or a torque balance. -/
theorem literal_derivative {G : Gradient (sectionMeasure L h)}
    (hu : Integrable u (cyl (sectionMeasure L h))) (hs : OnSphere D.P.reference u)
    (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
    (hw : (TestFamily.interior L h).WeakGradient (D.P.reference.wall u) G) :
    let F := medium D A Φ Di Db μ₀
    HasDerivAt (fun t => DMI.internal F (DMI.orbit D.P.tails hs t) (DMI.orbitGrad G t))
      (Φ.variation D.P.reference u (rot D.P.tails u) +
        (DMI.axis D.P.tails hs).torque Di Db (DMI.w G) +
        (termI F u + termII F u)) 0 := by
  exact (DMI.internal_deriv D.P D.X _ A Φ Di Db D.M μ₀ hu hs hg
    (TestFamily.periodic L h) hw).2.congr_deriv (total_split (medium D A Φ Di Db μ₀) hs G)

end MicromagneticDynamicsLaw.Torque
