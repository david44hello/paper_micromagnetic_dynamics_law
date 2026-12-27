-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionMatrix
public import MicromagneticDynamicsLaw.SkyrmionNeutral
public import MicromagneticDynamicsLaw.SkyrmionWindows
public import MicromagneticDynamicsLaw.SkyrmionExamples

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

/-! Theorem 1.3(b)–(d). The spatial and temporal derivatives are elements of a
real inner product space. Frame.gram fixes the signs of C and P. Spin.data
specializes the record to integrals on a measured domain. Frame.velocity_law
takes time-dependent tangent data, a local translation identity, integrated
power and the stated limits to the charged velocity law. -/

open Matrix Filter Topology MeasureTheory
open scoped ComplexOrder

namespace Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {α s Q h f₁ f₂ : ℝ} {u v w : Plane}

/-- Theorem 1.3(b) on the tangent vectors. Any choice of inverse satisfying
G B G = G gives the same sharp bound. Equality means real linear dependence of
the negative time derivative on the four displayed spatial vectors. -/
theorem gram_schur (F : Frame H) (T : H) (hh : 0 < h) (hq : F.g = gyro Q h) :
    let A := F.gram T
    A.matrix.PosSemidef ∧ A.G.PosSemidef ∧
    4 * Real.pi * |Q| * h ≤ Real.sqrt A.D.det ∧ A.w ∈ LinearMap.range A.G.mulVecLin ∧
    ∀ B : Matrix (Fin 2) (Fin 2) ℂ, A.G * B * A.G = A.G →
      star A.w ⬝ᵥ (B *ᵥ A.w) ≤ (A.Dt : ℂ) ∧
      ((star A.w ⬝ᵥ (B *ᵥ A.w)).re = A.Dt ↔ ∃ x y, F.combination x y = -T) := by
  have hp := F.psd T
  refine ⟨hp.matrix_pos, hp.spatial_pos, hp.bp_charge hh hq, hp.w_mem_range, ?_⟩
  intro B hB
  refine ⟨hp.matrix_schur hB, ?_⟩
  rw [Gram.real_value]
  exact F.equality_iff_span T (Gram.solves_of_mulVec (hp.preimage hB))

/-- A rigid velocity satisfies both balances exactly when it solves the rigid
Thiele equation. No inverse of the complex Gram block is used. -/
theorem rigid_adiabatic_iff (F : Frame H) (hα : 0 < α) :
    (F.gram (F.rigid v)).Adiabatic α u ↔ Thiele F.D (F.g / α) u v := by
  rw [F.gram_rigid]
  constructor
  · intro ha
    exact ha.correlation hα (v := v) rfl
  · intro ht
    constructor
    · change -F.g • eps v + F.g • eps u + α • F.D.act v = 0
      rw [show F.D.act v = _ from ht]
      ext <;> simp [eps, smul_eq_mul] <;> field_simp <;> ring
    · change α * F.D.quad v + dot u (-F.g • eps v) = 0
      rw [ht.work]
      simp [dot, eps, cross, smul_eq_mul]
      field_simp
      ring

/-- Realization of the boundary velocity by rigid tangent motion. -/
theorem rigid_boundary_motion (F : Frame H) (hα : 0 < α) (hg : F.g ≠ 0) (u : Plane) :
    let v := thieleVelocity F.D (F.g / α) u
    let A := F.gram (F.rigid v)
    A.velocity = v ∧ A.Adiabatic α u ∧ A.C = F.D.act v ∧ A.Dt = F.D.quad v ∧
    v ∈ frontier (region F.D F.g (F.g / α) u) := by
  have hd : F.D.Pos := (F.psd 0).pos hg
  refine ⟨F.rigid_velocity _ hg, (F.rigid_adiabatic_iff hα).mpr
    ((thiele_iff hd).mpr rfl), ?_, ?_, rigid_boundary hd hg _ _⟩ <;>
    rw [F.gram_rigid]

/-- A genuine time derivative at singular rank must itself be rigid when
both pure adiabatic balances and the flux relation hold. -/
theorem rigid_at_rank_drop (F : Frame H) (T : H) (hα : 0 < α) (hg : F.g ≠ 0)
    (hd : F.D.det = F.g^2) (ha : (F.gram T).Adiabatic α u) :
    T = F.rigid (thieleVelocity F.D (F.g / α) u) := by
  let v := (F.gram T).velocity
  have hf : (F.gram T).Flux v := Gram.flux_velocity hg
  have hc : (F.gram T).C = F.D.act v := F.rank_drop T hg hd
  have ht : Thiele F.D (F.g / α) u v := hc.symm.trans (ha.correlation hα hf)
  have hv : v = thieleVelocity F.D (F.g / α) u := (thiele_iff ((F.psd T).pos hg)).mp ht
  rw [← hv, F.rigid_iff]
  exact ⟨hc, (ha.dt hα hf).trans ht.work.symm⟩

theorem rigid_force_iff (F : Frame H) (v f : Plane) :
    (F.gram (F.rigid v)).P + α • (F.gram (F.rigid v)).C = f ↔
      Force F.D α F.g v f := by
  rw [F.gram_rigid]
  simp [Force, sub_eq_add_neg, add_comm]

/-- Theorem 1.3(d) from two actual rigid tangent motions in principal-axis
coordinates. The frames may differ, with common tensor and charge. -/
theorem rigid_hall (F₁ F₂ : Frame H) (hα : 0 < α) (hh : 0 < h) (hQ : Q ≠ 0)
    (hq₁ : F₁.g = gyro Q h) (hq₂ : F₂.g = gyro Q h)
    (hd : F₁.D.xy = 0) (hc : F₂.D = F₁.D) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hv : (F₁.gram (F₁.rigid v)).P + α • (F₁.gram (F₁.rigid v)).C = (f₁, 0))
    (hw : (F₂.gram (F₂.rigid w)).P + α • (F₂.gram (F₂.rigid w)).C = (0, f₂)) :
    hallMean v w = 4 * Real.pi * |Q| * h / (α * Real.sqrt F₁.D.det) ∧
    hallMean v w ≤ 1 / α ∧ (hallMean v w = 1 / α ↔ F₁.D.det = (gyro Q h)^2) := by
  rw [rigid_force_iff] at hv hw
  rw [hc, hq₂, ← hq₁] at hw
  exact (F₁.psd (F₁.rigid v)).hall hα hh hQ hq₁ hd hf₁ hf₂ hv hw

/-- Bounded dipole on the plane forces both time-averaged flux and dissipation
to vanish. Only the first-moment and energy controls are needed for the limit. -/
theorem neutral_law {F : ℝ → Frame H} {T : ℝ → H} {M : ℝ → Plane} {E : ℝ → ℝ}
    (hs : 0 < s) (hα : 0 < α)
    (hi : ∀ r, 0 < r → Square (volume.restrict (Set.Ioc 0 r)) F T)
    (hw : Gram.PureDrive (fun t ↦ (F t).gram (T t)) E α s u)
    (hm : Gram.MomentLaw (averages F T) M) (hb : ∃ B : ℝ, ∀ r, 0 ≤ r → ‖M r‖ ≤ B)
    (he : Tendsto (fun r ↦ (E r - E 0) / r) atTop (𝓝 0)) :
    Tendsto (fun r ↦ (averages F T r).P) atTop (𝓝 (0 : Plane)) ∧
    Tendsto (fun r ↦ (averages F T r).Dt) atTop (𝓝 0) :=
  (hw.windows fun r hr ↦ (hi r hr).window).neutral hs hα hm hb he

end Frame


namespace Frame

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrated translation residual at any fixed trial velocity. -/
theorem Square.residual {F : Ω → Frame H} {T : Ω → H}
    (h : Square μ F T) (v : Plane) :
    let A := Gram.integrated μ (fun x ↦ (F x).gram (T x))
    (∫ x, ‖(F x).rigid v - T x‖^2 ∂μ) = A.Dt - 2 * dot v A.C + A.D.quad v := by
  dsimp only
  rw [h.integrated]
  refine Eq.trans ?_ (h.lift.residual_eq (h.time.toLp _) v).symm
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (h.lift.rigid v) (h.time.toLp _),
    h.rigid_ae v, h.time.coeFn_toLp] with x hx hv ht
  rw [hx, Pi.sub_apply, hv, ht, real_inner_self_eq_norm_sq]

variable {F : ℝ → Frame H} {T : ℝ → H} {A : Gram} {α Q : ℝ} {u : Plane}

/-- Cesàro mean of the squared translation residual, computed using the same
constant trial velocity throughout each window. -/
theorem residual_limit
    (hi : ∀ r, 0 < r → Square (volume.restrict (Set.Ioc 0 r)) F T)
    (hc : Gram.Converges (averages F T) A) (v : Plane) :
    Tendsto (fun r ↦ (∫ t in Set.Ioc 0 r, ‖(F t).rigid v - T t‖^2) / r) atTop
      (𝓝 (A.Dt - 2 * dot v A.C + A.D.quad v)) := by
  have hv := (hc.corr.fst_nhds.const_mul v.1).add (hc.corr.snd_nhds.const_mul v.2)
  have ht := (hc.dt.sub (hv.const_mul 2)).add (hc.quad v)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have h' := (hi r hr).normalized
  rw [← time_average _ hr]
  exact (h'.residual v).symm

/-- Rank drop of the limiting matrix forces convergence to the unique rigid
motion in mean square, without asserting instantaneous rigidity. -/
theorem rank_drop_limit
    (hi : ∀ r, 0 < r → Square (volume.restrict (Set.Ioc 0 r)) F T)
    (hc : Gram.Converges (averages F T) A) (hl : A.VelocityLaw α Q u A.velocity)
    (hd : A.D.det = A.g^2) :
    Tendsto (fun r ↦ (∫ t in Set.Ioc 0 r,
      ‖(F t).rigid (thieleVelocity A.D (A.g / α) u) - T t‖^2) / r) atTop (𝓝 0) := by
  obtain ⟨_, hv, hx, ht⟩ := hl.collapse hd
  have hz : A.Dt - 2 * dot A.velocity A.C + A.D.quad A.velocity = 0 := by
    rw [hx, ht, ← Tensor.quad]
    ring
  rw [← hv]
  simpa only [hz] using residual_limit hi hc A.velocity

end Frame

end MicromagneticDynamicsLaw.Skyrmion
