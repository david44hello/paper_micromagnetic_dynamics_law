-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Fourier
public import MicromagneticDynamicsLaw.FilmSharp

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether.Cylinder Real
open scoped Matrix

/-- At a Bloch wall with nonzero transverse amplitude the x component of
the effective field is determined by the instantaneous Gilbert velocity. -/
theorem normal_response {m u H K : Vec} {α γ : ℝ} (hγ : γ ≠ 0) (hx : m 0 = 0)
    (hy : m 1 ≠ 0) (h : Gilbert m u 0 H 0 α 0 γ 0)
    (k : Gilbert m u 0 K 0 α 0 γ 0) : H 0 = K 0 := by
  have he : (-γ) • J m H = (-γ) • J m K := by
    unfold Gilbert at h k
    exact add_right_cancel (add_right_cancel (add_right_cancel (h.symm.trans k)))
  have heq : J m H = J m K := smul_right_injective _ (neg_ne_zero.mpr hγ) he
  have hz := congrArg (fun v : Vec => v 2) heq
  change WithLp.ofLp (J m H) 2 = WithLp.ofLp (J m K) 2 at hz
  rw [J_apply,J_apply,cross_apply,cross_apply] at hz
  simp [hx] at hz
  exact hz.resolve_right hy

def rate (m H : Vec) (α γ : ℝ) :=
  (1 + α^2)⁻¹ • ((-γ) • J m H + (α*γ) • tangent m H)

theorem rate_eq (m H : Vec) (hm : ‖m‖ = 1) (α γ : ℝ) :
    Gilbert m (rate m H α γ) 0 H 0 α 0 γ 0 := by
  have hj : J m (tangent m H) = J m H := by
    rw [← neg_eq_iff_eq_neg.mpr (J_sq m H hm), map_neg, J_sq_tangent _ _ hm
      (by rw [real_inner_comm,J_orth_left]),neg_neg]
  have h0 : (1 + α^2) ≠ 0 := by positivity
  unfold Gilbert rate
  simp only [map_smul, map_add, add_zero, zero_smul, mul_zero, J_sq m H hm, hj]
  apply smul_right_injective _ h0
  dsimp only
  rw [smul_inv_smul₀ h0, smul_add, smul_comm (1 + α^2) α, smul_inv_smul₀ h0]
  module

def bloch (d x : ℝ) := FilmSharp.wall .pma (π/2) d x

theorem bloch_xy {d : ℝ} (x : ℝ) : bloch d x 0 = 0 ∧ bloch d x 1 ≠ 0 := by
  simp [bloch, FilmSharp.wall, FilmSharp.meridian, FilmSharp.easy, envelope, (sech_pos _).ne']

variable {L : ℝ} [Fact (0 < L)]

/-- The thin twist limit detects a nonzero odd component of the field
of a z-independent normal source. -/
theorem odd_witness {h d δ : ℝ} (D : Model L h) (hh : 0 < h) (hd : 0 < d)
    (hr : 1 / 2 < D.ratio 1 hd δ) :
    ¬ (∀ᵐ p ∂Noether.cyl (sectionMeasure L h),
      (D.planar hd (flipZ L p)).re = (D.planar hd p).re) := by
  intro hs
  have hz : ∀ᵐ p ∂Noether.cyl (sectionMeasure L h), D.planar hd p = 0 := by
    have he := D.twisted_field hh hd
    filter_upwards [hs,he,(flip_inside L h).quasiMeasurePreserving.ae he] with p hp hv hf
    rw [hv,hf,flipZ_apply,sheetField_odd,Complex.neg_re] at hp
    rw [hv,← sheetField_real]
    exact_mod_cast (show (sheetField (h/2) (deriv (normal d)) p.2.2 p.1).re = 0 by linarith)
  have hn : (∫ p, ⟪Complex.I * twist d δ p.2.2 p.1,D.planar hd p⟫
      ∂Noether.cyl (sectionMeasure L h)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with p hp
    rw [hp,inner_zero_right]
    rfl
  unfold Model.ratio at hr
  rw [hn, mul_zero,zero_div] at hr
  norm_num at hr

/-- For every sufficiently thick film and any even remaining x field,
the Gilbert velocity of a z-independent Bloch wall fails to be even.
The y and z components of the field are unrestricted. This is an
instantaneous test of the equation, with no existence assertion. -/
theorem breaks_evenness {d α γ : ℝ} (hd : 0 < d) (hγ : γ ≠ 0) (L : ℝ) [Fact (0 < L)] :
    ∀ᶠ h in atTop, ∀ D : Model L h, ∀ H : Point L → Vec,
      (∀ᵐ p ∂Noether.cyl (sectionMeasure L h),
        H (flipZ L p) 0 + D.M * (D.planar hd (flipZ L p)).re =
          H p 0 + D.M * (D.planar hd p).re) →
      let m := fun p : Point L => bloch d p.1
      let u := fun p => rate (m p) (H p) α γ
      (∀ p, ‖m p‖ = 1 ∧ m (flipZ L p) = m p ∧ Gilbert (m p) (u p) 0 (H p) 0 α 0 γ 0) ∧
      ¬ (∀ᵐ p ∂Noether.cyl (sectionMeasure L h), u (flipZ L p) = u p) := by
  filter_upwards [eventually_above_half (volume : Measure (AddCircle L)) one_pos hd] with h hr
  obtain ⟨hh,hs⟩ := hr
  obtain ⟨δ,_,hδ⟩ := hs.exists
  intro D H he m u
  have hur (p : Point L) : Gilbert (m p) (u p) 0 (H p) 0 α 0 γ 0 :=
    rate_eq _ _ (FilmSharp.wall_unit _ _ _ _) _ _
  refine ⟨fun p => ⟨FilmSharp.wall_unit _ _ _ _,rfl,hur p⟩,?_⟩
  intro hpar
  rw [← D.ratio_eq (liouville L) hh _ hd δ] at hδ
  apply odd_witness D hh hd hδ
  filter_upwards [he,hpar] with p hp hu
  have hf := hur (flipZ L p)
  rw [hu] at hf
  have hx := bloch_xy (d := d) p.1
  have heq := normal_response hγ hx.1 hx.2 hf (hur p)
  rw [heq] at hp
  exact mul_left_cancel₀ D.positive.ne' (add_left_cancel hp)

end MicromagneticDynamicsLaw.Fourier.Periodic
