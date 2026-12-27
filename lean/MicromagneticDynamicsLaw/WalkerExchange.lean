-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.WalkerSaturation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Walker

open Real MicromagneticDynamicsLaw.Fourier

def dm (y a : ℝ) :=
  ((sech y ^ 2 - tanh y ^ 2) * sech y) • radial a -
    (2 * tanh y * sech y ^ 2) • ez

lemma meridian_derivative (y a : ℝ) :
    HasDerivAt (fun u => meridian u a) (dm y a) y := by
  have hc := Fourier.sech_deriv y
  have ht := tanh_deriv y
  have hp := ((ht.mul hc).smul_const (radial a)).add ((hc.pow 2).smul_const ez)
  apply hp.congr_deriv
  simp only [dm, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  module

lemma second_derivative {Δ : ℝ} (α ω x t : ℝ) :
    HasDerivAt (fun z => deriv (fun r => family Δ α ω r t) z)
      ((-(1/Δ^2)) • dm (x/Δ-α*ω*t) (ω*t)) x := by
  have he : (fun z => deriv (fun r => family Δ α ω r t) z) =
      (fun z => (-(1/Δ)) • meridian (z/Δ - α*ω*t) (ω*t)) :=
    funext fun z => (family_dx Δ α ω z t).deriv
  rw [he]
  have hc := ((hasDerivAt_id' x).div_const Δ).sub_const (α*ω*t)
  have hd := ((meridian_derivative _ (ω*t)).scomp x hc).const_smul (-(1/Δ))
  apply hd.congr_deriv
  module

/-- In the uniaxial model the exchange and anisotropy fields together
are parallel to the exact wall of width Δ. -/
theorem exchange_parallel (y a : ℝ) :
    -dm y a + (wall y a 2) • ez = (2*tanh y^2-1) • wall y a := by
  have hz : wall y a 2 = -tanh y := by
    simp [wall, radial, ex, ey, ez, EuclideanSpace.single]
  rw [hz]
  simp only [dm, wall, sech_sq]
  module

def effective (Δ α ω H K t x : ℝ) :=
  let m := fun z => family Δ α ω z t
  H • ez + K • (Δ^2 • deriv (deriv m) x + (m x 2) • ez)

/-- The local uniaxial PDE for the explicit solution, with the exchange
coefficient equal to K times the squared width. -/
theorem local_gilbert (Δ α ω γ H K x t : ℝ) (hd : 0 < Δ) (hw : (1+α^2)*ω = γ*H) :
    Gilbert (family Δ α ω x t) (deriv (family Δ α ω x) t) 0
      (effective Δ α ω H K t x) 0 α 0 γ 0 := by
  rw [(family_dt Δ α ω x t).deriv]
  have hdd : deriv (deriv (fun z => family Δ α ω z t)) x =
      (-(1/Δ^2)) • dm (x/Δ-α*ω*t) (ω*t) := (second_derivative α ω x t).deriv
  simp only [effective, hdd, smul_smul, show Δ^2 * (-(1 / Δ^2)) = -1 by field_simp,
    neg_one_smul]
  unfold family
  rw [exchange_parallel, smul_smul]
  exact precessing _ _ _ _ _ _ _ hw

end MicromagneticDynamicsLaw.Walker
