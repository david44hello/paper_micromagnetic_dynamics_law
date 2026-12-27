-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBessel

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Time integration uses Lebesgue measure, so the endpoint convention
in the averaging interval has no effect. -/
def window (T : ℝ) : Measure ℝ := volume.restrict (Set.Ioc 0 T)

def avg (T : ℝ) (f : ℝ → ℝ) : ℝ := (∫ t, f t ∂window T) / T

variable {T : ℝ} {f g : ℝ → ℝ}

theorem avg_congr (h : f =ᵐ[window T] g) : avg T f = avg T g := by
  unfold avg
  rw [integral_congr_ae h]

theorem avg_add (hf : Integrable f (window T)) (hg : Integrable g (window T)) :
    avg T (fun t => f t + g t) = avg T f + avg T g := by
  unfold avg
  rw [integral_add hf hg, add_div]

theorem avg_sub (hf : Integrable f (window T)) (hg : Integrable g (window T)) :
    avg T (fun t => f t - g t) = avg T f - avg T g := by
  unfold avg
  rw [integral_sub hf hg, sub_div]

theorem avg_mul (k : ℝ) (f : ℝ → ℝ) :
    avg T (fun t => k * f t) = k * avg T f := by
  unfold avg
  rw [integral_const_mul, mul_div_assoc]

theorem avg_const (hT : 0 < T) (k : ℝ) : avg T (fun _ => k) = k := by
  unfold avg window
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le,
    smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hT.ne']

theorem avg_nonneg (hT : 0 < T) (h : ∀ t, 0 ≤ f t) : 0 ≤ avg T f :=
  div_nonneg (integral_nonneg h) hT.le

theorem avg_mono (hT : 0 < T) (hf : Integrable f (window T))
    (hg : Integrable g (window T)) (h : f ≤ᵐ[window T] g) : avg T f ≤ avg T g :=
  div_le_div_of_nonneg_right (integral_mono_ae hf hg h) hT.le

/-- A derivative version of the integrated energy chain rule. -/
theorem integral_chain {E rate : ℝ → ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (rate t) t)
    (hi : Integrable rate (window T)) :
    (∫ t, rate t ∂window T) = E T - E 0 := by
  rw [show (∫ t, rate t ∂window T) = ∫ t in (0 : ℝ)..T, rate t from
    (intervalIntegral.integral_of_le hT.le).symm]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [Set.uIcc_of_le hT.le]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hi

/-- Integration of the weighted product inequality with common real
projection coefficients throughout the window. -/
theorem avg_quadratic {D I C P W : ℝ → ℝ} (hT : 0 < T)
    (hd : Integrable D (window T)) (hi : Integrable I (window T))
    (hc : Integrable C (window T)) (hp : Integrable P (window T))
    (hw : Integrable W (window T))
    (h : ∀ᵐ t ∂window T, Quadratic (D t) (I t) (C t) (P t) (W t)) :
    Quadratic (avg T D) (avg T I) (avg T C) (avg T P) (avg T W) := by
  intro r t
  have h₁ : Integrable (fun z => 2*r*C z + 2*t*P z) (window T) := (hc.const_mul (2*r)).add (hp.const_mul (2*t))
  have h₂ : Integrable (fun z => 2*r*C z + 2*t*P z - r^2*D z) (window T) := h₁.sub (hd.const_mul (r^2))
  have hm : avg T (fun z => 2*r*C z + 2*t*P z - r^2*D z - t^2*I z) ≤ avg T W :=
    avg_mono hT (h₂.sub (hi.const_mul (t^2))) hw
      (h.mono (fun _ hz => hz r t))
  rw [avg_sub h₂ (hi.const_mul _), avg_sub h₁ (hd.const_mul _),
    avg_add (hc.const_mul _) (hp.const_mul _), avg_mul, avg_mul, avg_mul, avg_mul] at hm
  exact hm

/-- Passage to the limit before dividing by either spatial cost. -/
theorem lim_quadratic {D I C P W : ℝ → ℝ} {d i c p w : ℝ}
    (h : ∀ T, 0 < T → Quadratic (D T) (I T) (C T) (P T) (W T))
    (hd : Tendsto D atTop (𝓝 d)) (hi : Tendsto I atTop (𝓝 i))
    (hc : Tendsto C atTop (𝓝 c)) (hp : Tendsto P atTop (𝓝 p))
    (hw : Tendsto W atTop (𝓝 w)) : Quadratic d i c p w := by
  intro r t
  exact le_of_tendsto_of_tendsto
    ((((hc.const_mul (2*r)).add (hp.const_mul (2*t))).sub (hd.const_mul (r^2))).sub
      (hi.const_mul (t^2))) hw ((eventually_gt_atTop (0 : ℝ)).mono fun T hT => h T hT r t)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Force form of the Gilbert equation. B denotes μ₀ H_z. -/
def Slice.LLG (q : Slice H) (a : Material) (B : ℝ) : Prop :=
  a.s • (q.jp + a.α • q.p) = -q.g + (B*a.M) • q.z

/-- Testing one equation on −∂ₓm, ∂ₜm and the rotation generator. -/
theorem Slice.tests {q : Slice H} {a : Material} {B : ℝ}
    (h : q.Geometry) (e : q.LLG a B) :
    a.s*q.P + a.w*q.C = ⟪q.g,q.x⟫ - B*a.M*⟪q.z,q.x⟫ ∧
    a.w*q.Dt = B*a.M*q.flux - ⟪q.g,q.p⟫ ∧
    a.s*q.flux = q.torque + a.w*q.az := by
  have test (v : H) := congrArg (fun u : H => ⟪u,v⟫) e
  simp only [real_inner_smul_left, inner_add_left, inner_neg_left] at test
  have hx := test q.x
  have hp := test q.p
  have hr := test q.r
  rw [h.skew, real_inner_comm q.x q.p] at hx
  rw [h.power] at hp
  rw [h.axial, h.perp, real_inner_comm q.r q.p] at hr
  unfold C Dt torque az Material.w
  exact ⟨by linarith only [hx], by unfold flux; linarith only [hp], by linarith only [hr]⟩

end MicromagneticDynamicsLaw.Ferri
