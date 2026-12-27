-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionAverage
public import MicromagneticDynamicsLaw.SkyrmionLimit

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Gram

/-- The pairings needed in the two balances, before division by window length. -/
structure WindowIntegrable (A : ℝ → Gram) (r : ℝ) : Prop where
  g : IntegrableOn (fun t ↦ (A t).g) (Set.Ioc 0 r)
  cx : IntegrableOn (fun t ↦ (A t).C.1) (Set.Ioc 0 r)
  cy : IntegrableOn (fun t ↦ (A t).C.2) (Set.Ioc 0 r)
  px : IntegrableOn (fun t ↦ (A t).P.1) (Set.Ioc 0 r)
  py : IntegrableOn (fun t ↦ (A t).P.2) (Set.Ioc 0 r)
  dt : IntegrableOn (fun t ↦ (A t).Dt) (Set.Ioc 0 r)

/-- Local planar translation and integrated total-energy identities for the
static-field, unpinned, pure adiabatic problem. -/
structure PureDrive (A : ℝ → Gram) (E : ℝ → ℝ) (α s : ℝ) (u : Plane) : Prop where
  translation : ∀ t, 0 < t → (A t).P + (A t).g • eps u + α • (A t).C = 0
  energy : ∀ r, 0 < r → E r - E 0 +
    s * (∫ t in Set.Ioc 0 r, α * (A t).Dt + dot u (A t).P) = 0

variable {A : ℝ → Gram} {E : ℝ → ℝ} {α s : ℝ} {u : Plane}

private theorem integrate_component {r c : ℝ} {p g a : ℝ → ℝ} (hr : 0 < r)
    (hp : IntegrableOn p (Set.Ioc 0 r)) (hg : IntegrableOn g (Set.Ioc 0 r))
    (ha : IntegrableOn a (Set.Ioc 0 r)) (he : ∀ t, 0 < t → p t + g t * c + α * a t = 0) :
    (∫ t, p t ∂timeMeasure r) + (∫ t, g t ∂timeMeasure r) * c +
      α * (∫ t, a t ∂timeMeasure r) = 0 := by
  have hi : (∫ t in Set.Ioc 0 r, p t + g t * c + α * a t) = 0 := by
    calc
      _ = ∫ _t in Set.Ioc 0 r, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ he t ht.1)
      _ = 0 := by simp
  unfold IntegrableOn at hp hg ha
  rw [integral_add (f := fun t ↦ p t + g t * c) (hp.add (hg.mul_const c)) (ha.const_mul α),
    integral_add hp (hg.mul_const c), integral_mul_const, integral_const_mul] at hi
  rw [time_average p hr, time_average g hr, time_average a hr]
  field_simp
  linarith

theorem PureDrive.windows (hw : PureDrive A E α s u)
    (hi : ∀ r, 0 < r → WindowIntegrable A r) : Windows (cesaro A) E α s u := by
  constructor
  · intro r hr
    obtain ⟨hg, hx, hy, hp, hq, _⟩ := hi r hr
    ext
    · exact integrate_component (α := α) (c := (eps u).1) hr hp hg hx
        fun t ht ↦ congrArg Prod.fst (hw.translation t ht)
    · exact integrate_component (α := α) (c := (eps u).2) hr hq hg hy
        fun t ht ↦ congrArg Prod.snd (hw.translation t ht)
  · intro r hr
    obtain ⟨_, _, _, hp, hq, hd⟩ := hi r hr
    unfold IntegrableOn at hp hq hd
    have he := hw.energy r hr
    unfold dot at he
    rw [integral_add (g := fun t ↦ u.1 * (A t).P.1 + u.2 * (A t).P.2)
        (hd.const_mul α) ((hp.const_mul u.1).add (hq.const_mul u.2)),
      integral_add (hp.const_mul u.1) (hq.const_mul u.2), integral_const_mul,
      integral_const_mul, integral_const_mul] at he
    simp only [cesaro, integrated, dot, time_average _ hr]
    field_simp
    linarith

theorem cesaro_charge {g r : ℝ} (hr : 0 < r) (hg : ∀ t, 0 < t → (A t).g = g) :
    (cesaro A r).g = g := by
  change (∫ t, (A t).g ∂timeMeasure r) = g
  rw [time_average _ hr, setIntegral_congr_fun measurableSet_Ioc
      (show Set.EqOn (fun t ↦ (A t).g) (fun _ ↦ g) (Set.Ioc 0 r) from fun t ht ↦ hg t ht.1)]
  simp [Real.volume_real_Ioc, hr.le, smul_eq_mul]
  field_simp

end Gram

namespace Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {F : ℝ → Frame H} {T : ℝ → H}

private theorem pairing {μ : Measure ℝ} {X Y : ℝ → H}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) : Integrable (fun t ↦ ⟪X t, Y t⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hx.toLp _) (hy.toLp _)).congr
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with t h k
  rw [h, k]

theorem Square.window {r : ℝ} (h : Square (volume.restrict (Set.Ioc 0 r)) F T) :
    Gram.WindowIntegrable (fun t ↦ (F t).gram (T t)) r :=
  ⟨pairing h.JX h.Y, (pairing h.X h.time).neg, (pairing h.Y h.time).neg,
    pairing h.JX h.time, pairing h.JY h.time, pairing h.time h.time⟩

/-- Cesàro Gram entries of the actual tangent data over (0,r]. -/
def averages (F : ℝ → Frame H) (T : ℝ → H) : ℝ → Gram :=
  Gram.cesaro (fun t ↦ (F t).gram (T t))

/-- Charged velocity law from time-dependent Hilbert data. Only the conserved
charge, physical balances, integrability and stated limits are input. -/
theorem velocity_law {E : ℝ → ℝ} {A : Gram} {α s Q h : ℝ} {u : Plane}
    (hs : 0 < s) (hα : 0 < α) (hh : 0 < h) (hQ : Q ≠ 0) (hu : u ≠ 0)
    (hi : ∀ r, 0 < r → Square (volume.restrict (Set.Ioc 0 r)) F T)
    (hq : ∀ t, 0 < t → (F t).g = gyro Q h)
    (hw : Gram.PureDrive (fun t ↦ (F t).gram (T t)) E α s u)
    (hc : Gram.Converges (averages F T) A)
    (he : Tendsto (fun r ↦ (E r - E 0) / r) atTop (𝓝 0)) :
    A.PSD ∧ A.g = gyro Q h ∧ A.VelocityLaw α Q u A.velocity ∧
    Tendsto (fun r ↦ (averages F T r).velocity) atTop (𝓝 A.velocity) := by
  have hp : ∀ r, 0 < r → (averages F T r).PSD := fun r hr ↦ (hi r hr).cesaro_psd
  have hg : ∀ r, 0 < r → (averages F T r).g = gyro Q h :=
    fun _ hr ↦ Gram.cesaro_charge hr hq
  have hwin := hw.windows fun r hr ↦ (hi r hr).window
  exact ⟨hc.psd ((eventually_gt_atTop 0).mono hp), hc.charge hg,
    hwin.velocity_law hs hα hh hQ hu hp hg hc he⟩

end Frame

end MicromagneticDynamicsLaw.Skyrmion
