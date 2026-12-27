-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionDrive

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open Filter Topology MeasureTheory

namespace Gram

/-- Entrywise convergence. No inverse, eigenvector or rank convergence is postulated. -/
structure Converges (W : ℝ → Gram) (A : Gram) : Prop where
  xx : Tendsto (fun r ↦ (W r).D.xx) atTop (𝓝 A.D.xx)
  xy : Tendsto (fun r ↦ (W r).D.xy) atTop (𝓝 A.D.xy)
  yy : Tendsto (fun r ↦ (W r).D.yy) atTop (𝓝 A.D.yy)
  gyroLimit : Tendsto (fun r ↦ (W r).g) atTop (𝓝 A.g)
  corr : Tendsto (fun r ↦ (W r).C) atTop (𝓝 A.C)
  flux : Tendsto (fun r ↦ (W r).P) atTop (𝓝 A.P)
  dt : Tendsto (fun r ↦ (W r).Dt) atTop (𝓝 A.Dt)

variable {W : ℝ → Gram} {A : Gram}

theorem Converges.quad (h : Converges W A) (v : Plane) :
    Tendsto (fun r ↦ (W r).D.quad v) atTop (𝓝 (A.D.quad v)) :=
  (((h.xx.mul_const v.1).add (h.xy.mul_const v.2)).const_mul v.1).add
    (((h.xy.mul_const v.1).add (h.yy.mul_const v.2)).const_mul v.2)

private theorem tendsto_dot {p : ℝ → Plane} {z : Plane} (h : Tendsto p atTop (𝓝 z)) (v : Plane) :
    Tendsto (fun r ↦ dot v (p r)) atTop (𝓝 (dot v z)) :=
  (h.fst_nhds.const_mul v.1).add (h.snd_nhds.const_mul v.2)

theorem Converges.form (h : Converges W A) (a b : Plane) (t s : ℝ) :
    Tendsto (fun r ↦ (W r).form a b t s) atTop (𝓝 (A.form a b t s)) := by
  have hs := ((h.quad a).add (h.quad b)).sub ((h.gyroLimit.const_mul 2).mul_const (cross a b))
  have ht := ((tendsto_dot h.corr a).sub (tendsto_dot h.flux b)).const_mul t
  have hi := ((tendsto_dot h.flux a).add (tendsto_dot h.corr b)).const_mul s
  exact (hs.add ((ht.add hi).const_mul 2)).add (h.dt.const_mul (t^2 + s^2))

/-- Take the limit separately in every fixed real quadratic test. -/
theorem Converges.psd (h : Converges W A) (hp : ∀ᶠ r in atTop, (W r).PSD) : A.PSD := by
  intro a b t s
  exact ge_of_tendsto (h.form a b t s) (hp.mono fun _ e ↦ e a b t s)

theorem Converges.velocity (h : Converges W A) (hg : A.g ≠ 0) :
    Tendsto (fun r ↦ (W r).velocity) atTop (𝓝 A.velocity) :=
  (h.flux.snd_nhds.div h.gyroLimit hg).prodMk_nhds (h.flux.fst_nhds.neg.div h.gyroLimit hg)

/-- Finite-window equations for the unpinned pure adiabatic drive.
E is total excess energy including the static Zeeman term, s the spin density. -/
structure Windows (W : ℝ → Gram) (E : ℝ → ℝ) (α s : ℝ) (u : Plane) : Prop where
  translation : ∀ r, 0 < r → (W r).P + (W r).g • eps u + α • (W r).C = 0
  power : ∀ r, 0 < r →
    (E r - E 0) / r + s * (α * (W r).Dt + dot u (W r).P) = 0

variable {E : ℝ → ℝ} {α s Q h : ℝ} {u : Plane}

theorem Windows.adiabatic (hw : Windows W E α s u) (hs : 0 < s)
    (hc : Converges W A) (he : Tendsto (fun r ↦ (E r - E 0) / r) atTop (𝓝 0)) :
    A.Adiabatic α u := by
  constructor
  · have ht := (hc.flux.add (hc.gyroLimit.smul (tendsto_const_nhds (x := eps u)))).add
      ((tendsto_const_nhds (x := α)).smul hc.corr)
    exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      ((eventually_gt_atTop 0).mono hw.translation)
  · have ht := he.add (((hc.dt.const_mul α).add (tendsto_dot hc.flux u)).const_mul s)
    have hp : 0 + s * (α * A.Dt + dot u A.P) = 0 :=
      tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
        ((eventually_gt_atTop 0).mono hw.power)
    rw [zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_left hs.ne'

theorem Converges.charge (hc : Converges W A) (hq : ∀ r, 0 < r → (W r).g = gyro Q h) :
    A.g = gyro Q h :=
  tendsto_nhds_unique_of_eventuallyEq hc.gyroLimit tendsto_const_nhds
    ((eventually_gt_atTop 0).mono hq)

/-- Charged law directly for limiting Gram coefficients of any positive windows. -/
theorem Windows.velocity_law (hw : Windows W E α s u) (hs : 0 < s)
    (hα : 0 < α) (hh : 0 < h) (hQ : Q ≠ 0) (hu : u ≠ 0)
    (hp : ∀ r, 0 < r → (W r).PSD) (hq : ∀ r, 0 < r → (W r).g = gyro Q h)
    (hc : Converges W A) (he : Tendsto (fun r ↦ (E r - E 0) / r) atTop (𝓝 0)) :
    A.VelocityLaw α Q u A.velocity ∧
    Tendsto (fun r ↦ (W r).velocity) atTop (𝓝 A.velocity) := by
  have hg := hc.charge hq
  have hg' : A.g ≠ 0 := hg.symm ▸ gyro_ne hQ hh
  exact ⟨(hw.adiabatic hs hc he).law (hc.psd ((eventually_gt_atTop 0).mono hp)) hα hh
    hQ hg hu (flux_velocity hg'), hc.velocity hg'⟩

end Gram

end MicromagneticDynamicsLaw.Skyrmion
