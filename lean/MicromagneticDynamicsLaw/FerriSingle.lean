-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FerriBessel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ferri

/-- The single-layer limit with the physical Zeeman drive and the
first layer, section and applied field held fixed. -/
theorem single_zeeman (a : Material) {ι : Type*} {L : Filter ι}
    (b : ι → Material) {area μ H x P : ℝ} {y Q : ι → ℝ}
    (hF : 0 < 2 * area * μ * a.M * H) (hx : 0 < x)
    (hm : Tendsto (fun n => (b n).M) L (𝓝 0))
    (hd : Tendsto (fun n => (b n).w * y n) L (𝓝 0))
    (hi : Tendsto (fun n => (b n).u * y n) L (𝓝 0))
    (hg : Tendsto (fun n => (b n).s * Q n) L (𝓝 0)) :
    let F := 2 * area * μ * a.M * H
    Tendsto (fun n => floorValue (2 * area * μ * (a.M - (b n).M) * H)
      (a.w*x + (b n).w*y n) (a.u*x + (b n).u*y n) (a.s*P + (b n).s*Q n)) L
      (𝓝 (a.α/(1+a.α^2)*(F/(a.s*x)) +
        (1+a.α^2)/(a.α*a.s*F*x) * (a.s*P-F/(1+a.α^2))^2)) := by
  have hf : Tendsto (fun n => 2 * area * μ * (a.M - (b n).M) * H) L
      (𝓝 (2 * area * μ * a.M * H)) := by
    simpa only [sub_zero] using ((hm.const_sub a.M).const_mul (2 * area * μ)).mul_const H
  exact single_limit a hF hx hf hd hi hg

end MicromagneticDynamicsLaw.Ferri
