-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressDemag
public import MicromagneticDynamicsLaw.StressMaterial

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-! ## Exchange, uniaxial anisotropy, interfacial and bulk DMI -/

namespace Physical

abbrev Form := Jet →L[ℝ] Jet →L[ℝ] ℝ

/-- The excess density of a height-dependent quadratic form on spin jets. -/
def normalized (A : ℝ → Form) (ref : Vec) : Density :=
  fun z j => A z j j - A z (base ref) (base ref)

theorem first (A : ℝ → Form) (ref : Vec) (z : ℝ) (j : Jet) :
    HasFDerivAt (normalized A ref z) (A z j + (A z).flip j) j := by
  have hd := (A z).hasFDerivAt.clm_apply (hasFDerivAt_id j)
  exact hd.sub_const _

theorem coefficient_bound {E : Type*} [NormedAddCommGroup E] {h : ℝ}
    (a : ℝ → E) (ha : ContinuousOn a (layer h)) :
    ∃ M : ℝ, ∀ z ∈ layer h, ‖a z‖ ≤ M :=
  (show IsCompact (layer h) from isCompact_Icc).exists_bound_of_continuousOn ha

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
theorem material {h : ℝ} {A : ℝ → Form} (ha : ContinuousOn A (layer h)) (ref : Vec) :
    Material h (normalized A ref) ref := by
  have hc : ContinuousOn (fun q : ℝ × Jet => A q.1) (layer h ×ˢ univ) :=
    ha.comp continuousOn_fst (fun _ hq => hq.1)
  refine ⟨?_,?_,fun z _ j => (first A ref z j).differentiableAt,
    fun z _ => sub_self _,?_⟩
  · exact ((hc.clm_apply continuousOn_snd).clm_apply continuousOn_snd).sub
      ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)
  · simp_rw [(first A ref _ _).fderiv]
    exact (hc.clm_apply continuousOn_snd).add
      (((ContinuousLinearMap.flipₗᵢ ℝ Jet Jet ℝ).continuous.comp_continuousOn hc).clm_apply
        continuousOn_snd)
  obtain ⟨M,hM⟩ := coefficient_bound A ha
  refine ⟨2 * max M 0 * (1 + ‖base ref‖),by positivity,?_⟩
  intro z hz j
  have hj : ‖j‖ ≤ (1 + ‖base ref‖) * (1 + ‖j - base ref‖) := by
    nlinarith [norm_sub_norm_le j (base ref),norm_nonneg (j - base ref),norm_nonneg (base ref)]
  rw [(first A ref z j).fderiv]
  calc
    _ ≤ ‖A z j‖ + ‖(A z).flip j‖ := norm_add_le _ _
    _ ≤ ‖A z‖ * ‖j‖ + ‖(A z).flip‖ * ‖j‖ :=
      add_le_add ((A z).le_opNorm j) ((A z).flip.le_opNorm j)
    _ = 2 * ‖A z‖ * ‖j‖ := by rw [ContinuousLinearMap.opNorm_flip]; ring
    _ ≤ 2 * max M 0 * ((1 + ‖base ref‖) * (1 + ‖j - base ref‖)) := by
      have hm := (hM z hz).trans (le_max_left M 0)
      gcongr
    _ = _ := by ring

/-- The spin and its three partial derivatives as linear coordinates. -/
def spin : Jet →L[ℝ] Vec := ContinuousLinearMap.fst _ _ _
def dz : Jet →L[ℝ] Vec :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)
def dx : Jet →L[ℝ] Vec :=
  (ContinuousLinearMap.fst _ _ _).comp
    ((ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _))
def dy : Jet →L[ℝ] Vec :=
  (ContinuousLinearMap.snd _ _ _).comp
    ((ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _))

def coord (u : Jet →L[ℝ] Vec) (i : Fin 3) : Jet →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp u
def term (u w : Jet →L[ℝ] ℝ) : Form := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp u w
def squareForm (u : Jet →L[ℝ] Vec) : Form := (innerSL ℝ).bilinearComp u u

def exchange : Form := squareForm dx + squareForm dy + squareForm dz
def easyAxis : Form := term (coord spin 2) (coord spin 2)
def interfacial : Form :=
  term (coord spin 2) (coord dx 0 + coord dy 1) -
    term (coord spin 0) (coord dx 2) - term (coord spin 1) (coord dy 2)
def bulk : Form :=
  term (coord spin 0) (coord dy 2 - coord dz 1) +
    term (coord spin 1) (coord dz 0 - coord dx 2) +
    term (coord spin 2) (coord dx 1 - coord dy 0)

def coefficients (A K Di Db : ℝ → ℝ) (z : ℝ) : Form :=
  A z • exchange - K z • easyAxis + Di z • interfacial + Db z • bulk

def localEnergy (A K Di Db : ℝ → ℝ) (ref : Vec) :=
  normalized (coefficients A K Di Db) ref

theorem explicit (A K Di Db : ℝ → ℝ) (ref : Vec) (z : ℝ) (m Z X Y : Vec) :
    localEnergy A K Di Db ref z (m,Z,X,Y) =
      A z * (‖X‖^2 + ‖Y‖^2 + ‖Z‖^2) + K z * ((ref 2)^2 - (m 2)^2) +
      Di z * (m 2 * (X 0 + Y 1) - m 0 * X 2 - m 1 * Y 2) +
      Db z * (m 0 * (Y 2 - Z 1) + m 1 * (Z 0 - X 2) + m 2 * (X 1 - Y 0)) := by
  change A z * (⟪X,X⟫ + ⟪Y,Y⟫ + ⟪Z,Z⟫) - K z * (m 2 * m 2) +
      Di z * (m 2 * (X 0 + Y 1) - m 0 * X 2 - m 1 * Y 2) +
      Db z * (m 0 * (Y 2 - Z 1) + m 1 * (Z 0 - X 2) + m 2 * (X 1 - Y 0)) -
      (A z * (⟪(0:Vec),0⟫ + ⟪(0:Vec),0⟫ + ⟪(0:Vec),0⟫) - K z * (ref 2 * ref 2) +
      Di z * (ref 2 * (0 + 0) - ref 0 * 0 - ref 1 * 0) +
      Db z * (ref 0 * (0 - 0) + ref 1 * (0 - 0) + ref 2 * (0 - 0))) = _
  simp only [real_inner_self_eq_norm_sq,norm_zero]
  ring

theorem continuous_forms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y v w : E) {h : ℝ} {A K Di Db : ℝ → ℝ}
    (ha : ContinuousOn A (layer h)) (hk : ContinuousOn K (layer h))
    (hi : ContinuousOn Di (layer h)) (hb : ContinuousOn Db (layer h)) :
    ContinuousOn (fun z => A z • x - K z • y + Di z • v + Db z • w) (layer h) :=
  (((ha.smul (continuousOn_const (c := x))).sub (hk.smul (continuousOn_const (c := y)))).add
    (hi.smul (continuousOn_const (c := v)))).add (hb.smul (continuousOn_const (c := w)))

set_option synthInstance.maxHeartbeats 120000 in
theorem local_material {h : ℝ} {A K Di Db : ℝ → ℝ}
    (ha : ContinuousOn A (layer h)) (hk : ContinuousOn K (layer h))
    (hi : ContinuousOn Di (layer h)) (hb : ContinuousOn Db (layer h)) (ref : Vec) :
    Material h (localEnergy A K Di Db ref) ref := by
  exact material (A := coefficients A K Di Db)
    (continuous_forms exchange easyAxis interfacial bulk ha hk hi hb) ref

end Physical

end MicromagneticDynamicsLaw.Stress
