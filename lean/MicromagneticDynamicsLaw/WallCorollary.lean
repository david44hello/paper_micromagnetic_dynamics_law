-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ChiralChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.ChiralChain

open Set Real

def combined (L h Di Db : ℝ) (m : Spin (volume.restrict (cell L h)))
    (B : Vec → DMI.Grad) :=
  -2 * (Di * (∫ x in cell L h, DMI.across (m.m x) (B x)) +
    Db * (∫ x in cell L h, DMI.along (m.m x) (B x)))

/-- A wall in a periodic fundamental cell with the reference excess, weak
gradient and precise spin required for the level formula. -/
structure WallSlice (L h : ℝ) where
  m : Spin (volume.restrict (cell L h))
  B : Vec → DMI.Grad
  ref : ℝ → Vec
  R : ℝ
  hc : Continuous ref
  hl : ∀ s ≤ -R, ref s = DMI.z
  hr : ∀ s ≥ R, ref s = -DMI.z
  he : MemLp (fun x => m.m x - ref (x 0)) 2 (volume.restrict (cell L h))
  hm : SpinWeakGradient (cell L h) m.m B
  hB : ∀ i, MemLp (fun x => B x i) 2 (volume.restrict (cell L h))
  hb : Measurable (zGrad B)
  hp : Precise (cell L h) m.m

variable {L h : ℝ}

def WallSlice.fullArea (q : WallSlice L h) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioc 0 (π/2)), directionalAreas (cell L h) q.m.m q.B r = L * h

theorem WallSlice.bound (q : WallSlice L h) (coarea : SobolevCoarea)
    (ha : q.fullArea) (Di Db : ℝ) :
    |combined L h Di Db q.m q.B| ≤ π * √(Di^2 + Db^2) * (L * h) := by
  have e := (wall_bound coarea q.m Di Db q.hc q.hl q.hr q.he q.hm q.hB q.hb q.hp).2
  rw [Chiral.constant_area _ _ ha] at e
  exact e.trans_eq (by ring)

/-- The velocity bound for a normalized average, assuming the specified
directional area at almost every level and time. -/
theorem area_speed (coarea : SobolevCoarea) {T γ M : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hT : 0 < T) (hγ : 0 < γ) (hM : 0 < M)
    (q : ℝ → WallSlice L h) (ha : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (q t).fullArea)
    (Di Db : ℝ)
    (hm : AEStronglyMeasurable (fun t => combined L h Di Db (q t).m (q t).B)
      (volume.restrict (Ioc 0 T))) :
    let τ := fun t => combined L h Di Db (q t).m (q t).B
    let s := M / γ
    IntegrableOn τ (Ioc 0 T) ∧
    |((∫ t in Ioc 0 T, τ t) / T) / (2 * (L * h) * s)| ≤ π * √(Di^2 + Db^2) / (2*s) ∧
    π * √(Di^2 + Db^2) / (2*s) = π * γ * √(Di^2 + Db^2) / (2*M) := by
  intro τ s
  have hs : 0 < s := div_pos hM hγ
  let c := π * √(Di^2 + Db^2) * (L*h)
  have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), |τ t| ≤ c :=
    ha.mono fun t ht => (q t).bound coarea ht Di Db
  have hi : IntegrableOn τ (Ioc 0 T) :=
    (integrableOn_const (s := Ioc 0 T) (C := c) measure_Ioc_lt_top.ne).mono' hm
      (by simpa only [Real.norm_eq_abs] using hb)
  have he : |∫ t in Ioc 0 T, τ t| ≤ T * c := by
    have he := abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs
      (integrableOn_const (s := Ioc 0 T) (C := c) measure_Ioc_lt_top.ne) hb)
    simpa [setIntegral_const, Real.volume_real_Ioc_of_le hT.le] using he
  refine ⟨hi, ?_, by dsimp [s]; field_simp⟩
  rw [abs_div, abs_div, abs_of_pos hT, abs_of_pos (by positivity : 0 < 2*(L*h)*s)]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he hT.le) (by positivity)).trans_eq ?_
  unfold c
  field_simp

theorem pure_area {s : ℝ} (D : ℝ) :
    π * √(D^2 + (0:ℝ)^2) / (2*s) = π * |D| / (2*s) ∧
    π * √((0:ℝ)^2 + D^2) / (2*s) = π * |D| / (2*s) := by
  simp [Real.sqrt_sq_eq_abs]

end MicromagneticDynamicsLaw.ChiralChain
