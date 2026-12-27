-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsTorus

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-! ## Area calculations in spherical coordinates -/

section

namespace Wave
open Real WithLp Matrix

def vec (a b c : ℝ) : Spin := toLp 2 ![a,b,c]
def polar (a b : ℝ) : Spin := vec (sin a * cos b) (sin a * sin b) (cos a)

theorem polar_unit (a b : ℝ) : ‖polar a b‖ = 1 := by
  have h : ‖polar a b‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, spin_dot]
    simp [polar, vec]
    linear_combination (sin a)^2 * (sin_sq_add_cos_sq b) + sin_sq_add_cos_sq a
  nlinarith [norm_nonneg (polar a b)]

theorem vec_deriv {a b c : ℝ → ℝ} {t u v w : ℝ}
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) (hc : HasDerivAt c w t) :
    HasDerivAt (fun s => vec (a s) (b s) (c s)) (vec u v w) t := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have h : HasDerivAt (fun s => ![a s,b s,c s]) ![u,v,w] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact L.hasFDerivAt.comp_hasDerivAt t h

def V (a b k : ℝ) : Spin :=
  vec (sin a * (-sin b * k)) (sin a * (cos b * k)) 0

def W (a b d : ℝ) : Spin :=
  vec (cos a * d * cos b) (cos a * d * sin b) (-sin a * d)

theorem polar_angle {g : ℝ → ℝ} {t k : ℝ} (a : ℝ) (hg : HasDerivAt g k t) :
    HasDerivAt (fun s => polar a (g s)) (V a (g t) k) t :=
  vec_deriv (hg.cos.const_mul _) (hg.sin.const_mul _) (hasDerivAt_const _ _)

theorem polar_latitude {g : ℝ → ℝ} {t d : ℝ} (b : ℝ) (hg : HasDerivAt g d t) :
    HasDerivAt (fun s => polar (g s) b) (W (g t) b d) t :=
  vec_deriv (hg.sin.mul_const _) (hg.sin.mul_const _) hg.cos

theorem polar_area (a b k d : ℝ) :
    triple (polar a b) (V a b k) (W a b d) = k * (-sin a * d) := by
  simp [triple, spin_dot, spinCross_apply, polar, V, W, vec, cross_apply]
  linear_combination -k*d*sin a*(sin a ^ 2 + cos a ^ 2) * (sin_sq_add_cos_sq b)
    - k*d*sin a * (sin_sq_add_cos_sq a)

/-- A meridional profile that is constant near both poles. -/
def angle (y : ℝ) : ℝ := π * smoothTransition (1/2 - cos y)

theorem angle_C2 : ContDiff ℝ 2 angle := by
  unfold angle
  exact contDiff_const.mul ((smoothTransition.contDiff (n := 2)).comp (by fun_prop))

def chart (k : ℝ) (p : Event) := polar (angle p.2.2.2) (k * (p.2.2.1 - p.1))

theorem smooth_chart (k : ℝ) : ContDiff ℝ 2 (chart k) := by
  have ha := angle_C2
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> simp [chart, polar, vec] <;> fun_prop

theorem chart_x (t z x y k : ℝ) :
    D X (chart k) (t,z,x,y) = V (angle y) (k*(x-t)) k := by
  have h : HasDerivAt (fun s => chart k (t,z,s,y)) (D X (chart k) (t,z,x,y)) x :=
    ((smooth_chart k).differentiable (by norm_num) (t,z,x,y)).hasFDerivAt.comp_hasDerivAt x
      (l := chart k) (l' := fderiv ℝ (chart k) (t,z,x,y))
      ((hasDerivAt_const x t).prodMk ((hasDerivAt_const x z).prodMk
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))))
  have h' : HasDerivAt (fun s => k*(s-t)) k x := by
    simpa using (((hasDerivAt_id' x).sub_const t).const_mul k)
  exact h.unique (polar_angle (angle y) h')

theorem chart_t (t z x y k : ℝ) :
    D T (chart k) (t,z,x,y) = V (angle y) (k*(x-t)) (-k) := by
  have h : HasDerivAt (fun s => chart k (s,z,x,y)) (D T (chart k) (t,z,x,y)) t :=
    ((smooth_chart k).differentiable (by norm_num) (t,z,x,y)).hasFDerivAt.comp_hasDerivAt t
      (l := chart k) (l' := fderiv ℝ (chart k) (t,z,x,y))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (z,x,y)))
  have h' : HasDerivAt (fun s => k*(x-s)) (-k) t := by
    simpa using (((hasDerivAt_id' t).const_sub x).const_mul k)
  exact h.unique (polar_angle (angle y) h')

theorem chart_y (t z x y k : ℝ) :
    D Y (chart k) (t,z,x,y) = W (angle y) (k*(x-t)) (deriv angle y) := by
  have h : HasDerivAt (fun s => chart k (t,z,x,s)) (D Y (chart k) (t,z,x,y)) y :=
    ((smooth_chart k).differentiable (by norm_num) (t,z,x,y)).hasFDerivAt.comp_hasDerivAt y
      (l := chart k) (l' := fderiv ℝ (chart k) (t,z,x,y))
      ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y z).prodMk
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))))
  exact h.unique (polar_latitude (k*(x-t)) ((angle_C2.differentiable (by norm_num)) y).hasDerivAt)

def height (y : ℝ) := cos (angle y)

theorem chart_q (t z x y k : ℝ) :
    area (chart k) X Y (t,z,x,y) = (4*π)⁻¹ * (k * deriv height y) := by
  have h : deriv height y = -sin (angle y) * deriv angle y :=
    ((angle_C2.differentiable (by norm_num) y).hasDerivAt.cos).deriv
  rw [area, chart_x, chart_y, h]
  exact congrArg ((4*π)⁻¹ * ·) (polar_area _ _ _ _)

theorem chart_jx (t z x y k : ℝ) :
    area (chart k) Y T (t,z,x,y) = area (chart k) X Y (t,z,x,y) := by
  rw [area, area, chart_t, chart_y, chart_x, triple_swap]
  simp only [chart, polar_area]
  ring

theorem chart_jy (t z x y k : ℝ) : area (chart k) T X (t,z,x,y) = 0 := by
  rw [area, chart_t, chart_x]
  simp [triple, spin_dot, spinCross_apply, chart, polar, V, vec, cross_apply]
  ring_nf
  simp

end Wave

end

/-! ## A translating periodic texture of charge minus one -/

section

namespace Wave
open Real

/-- Rotate the upper half of the torus with phase x-t, and return on a fixed meridian.
The profile is flat around the two joins. -/
def wave (p : Event) := if 0 ≤ sin p.2.2.2 then chart 1 p else chart 0 p

theorem at_join (p : Event) (hp : sin p.2.2.2 = 0) (k : ℝ) :
    wave =ᶠ[𝓝 p] chart k := by
  have hc : Continuous (fun p : Event => cos p.2.2.2) := by fun_prop
  rcases sin_eq_zero_iff_cos_eq.mp hp with h | h
  · have hn : {q : Event | 1/2 < cos q.2.2.2} ∈ 𝓝 p :=
      (isOpen_lt continuous_const hc).mem_nhds (by change 1/2 < cos p.2.2.2; rw [h]; norm_num)
    filter_upwards [hn] with q hq
    have hq' : angle q.2.2.2 = 0 := by
      rw [angle, smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hq)), mul_zero]
    unfold wave
    split <;> simp [chart, hq', polar]
  · have hn : {q : Event | cos q.2.2.2 < -1/2} ∈ 𝓝 p :=
      (isOpen_lt hc continuous_const).mem_nhds (by change cos p.2.2.2 < -1/2; rw [h]; norm_num)
    filter_upwards [hn] with q hq
    change cos q.2.2.2 < -1/2 at hq
    have hq' : angle q.2.2.2 = π := by
      rw [angle, smoothTransition.one_of_one_le (by linarith), mul_one]
    unfold wave
    split <;> simp [chart, hq', polar]

theorem wave_pos (p : Event) (hp : 0 ≤ sin p.2.2.2) :
    wave =ᶠ[𝓝 p] chart 1 := by
  rcases hp.eq_or_lt with h|h
  · exact at_join p h.symm _
  have hc : Continuous (fun p : Event => sin p.2.2.2) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with q hq
  exact ite_eq_left (le_of_lt hq)

theorem wave_neg (p : Event) (hp : sin p.2.2.2 ≤ 0) :
    wave =ᶠ[𝓝 p] chart 0 := by
  rcases hp.eq_or_lt with h|h
  · exact at_join p h _
  have hc : Continuous (fun p : Event => sin p.2.2.2) := by fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q hq
  exact ite_eq_right (not_le.mpr hq)

theorem local_chart (p : Event) : ∃ k, wave =ᶠ[𝓝 p] chart k := by
  rcases le_total 0 (sin p.2.2.2) with h|h
  · exact ⟨1,wave_pos p h⟩
  · exact ⟨0,wave_neg p h⟩

def traveling : Texture where
  m := wave
  smooth := contDiff_iff_contDiffAt.mpr fun p => by
    obtain ⟨k,h⟩ := local_chart p
    exact (smooth_chart k).contDiffAt.congr_of_eventuallyEq h
  unit p := by
    obtain ⟨k,h⟩ := local_chart p
    rw [h.eq_of_nhds]
    exact polar_unit _ _

theorem area_local {p : Event} {k : ℝ} (h : wave =ᶠ[𝓝 p] chart k) (v w : Event) :
    area wave v w p = area (chart k) v w p := by
  unfold area D
  rw [h.eq_of_nhds, h.fderiv_eq]

theorem jx : traveling.current.jx = traveling.current.q := by
  funext p
  obtain ⟨k,h⟩ := local_chart p
  exact (area_local h Y T).trans ((chart_jx _ _ _ _ k).trans (area_local h X Y).symm)

theorem jy : traveling.current.jy = 0 := by
  funext p
  obtain ⟨k,h⟩ := local_chart p
  exact (area_local h T X).trans (chart_jy _ _ _ _ k)

def cell : Box := ⟨0,2*π,0,2*π,by positivity,by positivity⟩

theorem periodic_x : Function.Periodic traveling.m (0,0,cell.b-cell.a,0) := by
  rintro ⟨t,z,x,y⟩
  simp only [traveling, wave, Prod.mk_add_mk, cell, sub_zero, add_zero]
  split <;> simp [chart,polar,show x+2*π-t = (x-t)+2*π by ring]

theorem periodic_y : Function.Periodic traveling.m (0,0,0,cell.d-cell.c) := by
  rintro ⟨t,z,x,y⟩
  simp [traveling, wave, Prod.mk_add_mk, cell, chart, angle]

theorem matched : Matching traveling.current cell := traveling.matches cell periodic_x periodic_y

theorem wave_q_first (t z x y : ℝ) (hy : y ∈ Icc 0 π) :
    traveling.current.q (t,z,x,y) = (4*π)⁻¹ * deriv height y := by
  have h := wave_pos (t,z,x,y) (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  change area wave X Y _ = _
  rw [area_local h, chart_q, one_mul]

theorem wave_q_last (t z x y : ℝ) (hy : y ∈ Icc π (2*π)) :
    traveling.current.q (t,z,x,y) = 0 := by
  have hn : sin y ≤ 0 := by
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hy.2]) (by linarith [hy.1])
  have h := wave_neg (t,z,x,y) hn
  change area wave X Y _ = _
  rw [area_local h, chart_q, zero_mul, mul_zero]

theorem wave_slice (t z x : ℝ) :
    (∫ y in Icc 0 (2*π), traveling.current.q (t,z,x,y)) = -(2*π)⁻¹ := by
  have hc := traveling.current.cq.continuous
  have hq : Continuous (fun y => traveling.current.q (t,z,x,y)) := by fun_prop
  have hh : ContDiff ℝ 1 height := (angle_C2.of_le (by norm_num)).cos
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 π)
      (hq.intervalIntegrable π (2*π))]
  have h1 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := π)
    (f := fun y => traveling.current.q (t,z,x,y)) (g := fun y => (4*π)⁻¹ * deriv height y)
    (by rw [uIcc_of_le pi_pos.le]; exact fun y hy => wave_q_first t z x y hy)
  have h2 := intervalIntegral.integral_congr (μ := volume) (a := π) (b := 2*π)
    (f := fun y => traveling.current.q (t,z,x,y)) (g := fun _ => (0 : ℝ))
    (by rw [uIcc_of_le (by linarith [pi_pos])]; exact fun y hy => wave_q_last t z x y hy)
  rw [h1, h2, intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun y _ => hh.differentiable (by simp) y)
      ((hh.continuous_deriv (by simp)).intervalIntegrable _ _)]
  have he : angle 0 = 0 := by
    rw [angle, cos_zero, smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  have he' : angle π = π := by
    rw [angle, cos_pi, smoothTransition.one_of_one_le (by norm_num), mul_one]
  rw [height, height, he, he', cos_zero, cos_pi]
  field_simp
  ring

abbrev cellVolume := volume.restrict (cell.cell 1)

theorem integrated_q (t : ℝ) :
    (∫ p, traveling.current.q (t,p) ∂cellVolume) = -1 := by
  have hc := traveling.current.cq.continuous
  have hp : Continuous (fun p : Space => traveling.current.q (t,p)) := by fun_prop
  have hi (z : ℝ) : (∫ p in cell.base, traveling.current.q (t,z,p)) = -1 := by
    rw [cell.planar_slice (f := fun p => traveling.current.q (t,z,p)) (by fun_prop)]
    change (∫ x in Icc 0 (2*π), ∫ y in Icc 0 (2*π), traveling.current.q (t,z,x,y)) = _
    simp_rw [wave_slice]
    rw [setIntegral_const, volume_real_Icc_of_le (by positivity), smul_eq_mul, sub_zero]
    field_simp
  rw [cellVolume, cell.slice 1 hp]
  simp_rw [hi]
  rw [setIntegral_const, layer, volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  norm_num

theorem charge (t : ℝ) : traveling.current.charge cellVolume 1 t = -1 := by
  rw [Current.charge, integrated_q, div_one]

theorem flux (t : ℝ) : traveling.current.flux cellVolume t = (-1,0) := by
  simp only [Current.flux, jx, jy, integrated_q, Pi.zero_apply, integral_zero]

theorem seam (t : ℝ) : cell.seam 1 traveling.current t = (-1,0) := by
  have he : cell.faceX 1 traveling.current t = -(2*π)⁻¹ := by
    rw [Box.faceX, jx]
    change (∫ z in layer 1, ∫ y in Icc 0 (2*π), traveling.current.q (t,z,2*π,y)) = _
    simp_rw [wave_slice]
    rw [setIntegral_const, layer, volume_real_Icc_of_le (by norm_num), smul_eq_mul]
    norm_num
  rw [Box.seam, he]
  simp only [Box.faceY, jy, Pi.zero_apply, integral_zero, mul_zero, cell, sub_zero, Prod.mk.injEq,
    and_true]
  field_simp

/-- The cell moment is stationary while the unfolded center moves at unit speed. -/
theorem motion (t : ℝ) :
    traveling.current.charge cellVolume 1 t = -1 ∧
    traveling.current.guiding cellVolume 1 (-1) t = (1,0) ∧
    HasDerivAt (traveling.current.dipole cellVolume) 0 t ∧
    HasDerivAt (fun r => (-1 : ℝ) • cell.unfolded 1 traveling.current 0 r) (1,0) t := by
  have hv : traveling.current.guiding cellVolume 1 (-1) t = (1,0) := by
    rw [Current.guiding, flux]
    ext <;> simp
  refine ⟨charge t, hv, ?_, ?_⟩
  · have h := matched.dipole_derivative 1 t
    change HasDerivAt _ (traveling.current.flux cellVolume t - cell.seam 1 traveling.current t) _ at h
    rw [flux, seam, sub_self] at h
    exact h
  · have h := (matched.center_derivative (h := 1) (Q := -1) (by norm_num) (by norm_num) 0 t).1
    rw [← hv]
    simpa only [one_mul, inv_neg, inv_one] using h

end Wave

end

end MicromagneticDynamicsLaw.Dynamics
