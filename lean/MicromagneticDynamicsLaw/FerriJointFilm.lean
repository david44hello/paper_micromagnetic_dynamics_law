-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriJointTests
public import MicromagneticDynamicsLaw.FerriBridge

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriJoint

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace

open Ferri Ferri.Bridge Ferri.Bridge.Periodic Noether.Cylinder

variable {L : ℝ} [Fact (0 < L)] {h : ℝ} {D : Periodic.Film L h}
    {F : Density (AddCircle L × ℝ)} {a b : Film.WallPath L h} {T t : ℝ}

/-- Suppress both separate anisotropies when the entire local potential
is supplied through a joint density. All other physical data are unchanged. -/
def zeroLayers (D : Periodic.Film L h) : Periodic.Film L h :=
  { D with first := { D.first with Φ := zeroLayer _ }
           second := { D.second with Φ := zeroLayer _ } }

/-- The literal periodic film functional with a joint anisotropy, evaluated
on the two physical fields. The original terms may use zeroLayer. -/
def energy (F : Density (AddCircle L × ℝ)) (D : Periodic.Film L h)
    (a b : Film.WallPath L h) (t : ℝ) :=
  D.energy a b t + F.energy D.profile.reference (a.u t) (b.u t)

/-- The same functional on the simultaneous rotation orbit. The extra
density is evaluated on the two explicitly rotated physical spins. -/
def rotatedEnergy (F : Density (AddCircle L × ℝ)) (D : Periodic.Film L h)
    (a b : Film.WallPath L h) (t θ : ℝ) :=
  spinEnergy D.medium a b t θ +
    ∫ p, F.Φ (p.2, rotateZ (D.profile.reference.wall (a.u t) p) θ,
      rotateZ (-D.profile.reference.wall (b.u t) p) θ) ∂cyl (sectionMeasure L h)

def axialTorque (F : Density (AddCircle L × ℝ)) (D : Periodic.Film L h)
    (a b : Film.WallPath L h) (t : ℝ) :=
  deriv (rotatedEnergy F D a b t) 0

def filmFlow (F : Density (AddCircle L × ℝ)) (D : Periodic.Film L h)
    (a b : Film.WallPath L h) :=
  { D.params.flow a b with E := energy F D a b }

theorem drive_eq (F : Density (AddCircle L × ℝ)) (D : Periodic.Film L h)
    (a b : Film.WallPath L h) : (filmFlow F D a b).F = D.drive :=
  (D.params.force_eq a b).trans D.drive_eq

/-- The same graph data as for the original periodic film. The sole
dynamical assumption is the weak equation for the augmented variation. -/
structure Window (F : Density (AddCircle L × ℝ)) (D : Periodic.Film L h)
    (a b : Film.WallPath L h) (T : ℝ) : Prop where
  pos : 0 < T
  one : Graph D.interior D.profile.reference a T
  two : Graph D.interior D.profile.reference b T
  llg : ∀ᵐ t ∂window T, WeakLLG F D.params D.interior a b t

theorem rotate_neg (m : V) (θ : ℝ) : rotateZ (-m) θ = -rotateZ m θ := by
  ext i
  fin_cases i <;> simp [rotateZ] <;> ring

namespace Window

variable (w : Window F D a b T)
include w

theorem reduction : ∀ᵐ t ∂window T, ∃ g, Reduction F D.params D.interior a b t g := by
  filter_upwards [w.one.layer D.profile.tails w.pos, w.two.layer D.profile.tails w.pos,
    w.llg] with t ha hb he
  exact he.reduce ha hb

theorem density (ht : t ∈ Set.Icc 0 T) :
    DensityData D.medium (lateral L h) a b t := by
  have hs := w.one.sphere_everywhere D.profile.tails w.pos t ht
  have hr := w.two.sphere_everywhere D.profile.tails w.pos t ht
  have hu := weak_all w.pos w.one.ac w.one.weak t ht
  have hv := weak_all w.pos w.two.ac w.two.weak t ht
  have hx := w.one.grad_int t ht
  have hy := w.two.grad_int t ht
  exact ⟨hs,hr,hx,hy,
    planar_products D.profile D.interior D.periodic (w.one.tail t ht) hs hx hu,
    planar_products D.profile D.interior D.periodic (w.two.tail t ht) hr hy hv⟩

theorem energy_eq (ht : t ∈ Set.Icc 0 T) :
    energy F D a b t = total F D.medium a b t :=
  congrArg (· + F.energy D.profile.reference (a.u t) (b.u t)) (w.density ht).energy

/-- The entire local density is integrable at each time, including both
endpoints. Its integral plus the joint stray energy is translation invariant. -/
theorem literal_energy (ht : t ∈ Set.Icc 0 T) :
    Integrable (localEnergy F D.medium (a.u t) (b.u t) (a.g t) (b.g t))
      (cyl (sectionMeasure L h)) ∧
    ∀ x : ℝ, literal F D.medium (D.profile.reference.move x (a.u t))
      (D.profile.reference.move x (b.u t)) (moveGrad x (a.g t)) (moveGrad x (b.g t)) =
        energy F D a b t := by
  obtain ⟨hi,he⟩ := literal_eq F (w.density ht)
  exact ⟨hi, fun x => (literal_invariant F D.background (a.g t) (b.g t)
    (w.one.tail t ht) (w.two.tail t ht) x).trans he⟩

theorem orbit_eq (ht : t ∈ Set.Icc 0 T) :
    rotatedEnergy F D a b t = orbit F D.medium a b t := by
  funext θ
  rw [rotatedEnergy, (w.density ht).orbit, orbit, Density.energy]
  congr 1
  apply integral_congr_ae
  filter_upwards [rotated_ae D.medium.T (a.u t) θ, rotated_ae D.medium.T (b.u t) θ]
    with p hp hq
  rw [Density.state, hp, hq, rotate_neg]
  rfl

theorem rotated_fields (ht : t ∈ Set.Icc 0 T) (θ : ℝ) :
    let R := D.profile.reference
    let U := D.profile.tails
    D.interior.WeakGradient (R.wall (rotated U (a.u t) θ)) (rotatedGrad (a.g t) θ) ∧
    D.interior.WeakGradient (R.wall (rotated U (b.u t) θ)) (rotatedGrad (b.g t) θ) :=
  ⟨weak_rotation D.profile.tails (weak_all w.pos w.one.ac w.one.weak t ht) θ,
    weak_rotation D.profile.tails (weak_all w.pos w.two.ac w.two.weak t ht) θ⟩

theorem ac : AbsolutelyContinuousOnInterval (energy F D a b) 0 T := by
  have h : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le w.pos.le
  have hs : a.spherical D.medium.R T := by
    rw [Bridge.Path.spherical,h]
    exact w.one.sphere_everywhere D.profile.tails w.pos
  have hr : b.spherical D.medium.R T := by
    rw [Bridge.Path.spherical,h]
    exact w.two.sphere_everywhere D.profile.tails w.pos
  apply (total_ac F D.medium w.one.ac w.two.ac hs hr).congr
  rw [h]
  exact fun _ ht => (w.energy_eq ht).symm

/-- The physical power and rotation derivatives and the force test
hold almost everywhere, with no signed speed binding on this interval. -/
theorem tests :
    let f := filmFlow F D a b
    ∀ᵐ t ∂window T, f.Solves t ∧
      HasDerivAt (energy F D a b) (f.rate t) t ∧
      HasDerivAt (rotatedEnergy F D a b t) (f.τ t) 0 ∧
      f.P t + f.C t = D.drive ∧
      f.W t = 2*(L*h)*(D.μ₀*D.H)*(D.A.M*speed a t-D.B.M*speed b t)-f.rate t := by
  intro f
  have hi : ∀ᵐ t ∂window T, t ∈ Set.Ioo 0 T := by
    rw [window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,w.reduction] with t ht hg
  obtain ⟨g,r⟩ := hg
  have r₀ := r.solves D.background
  have hs : f.Solves t := ⟨r₀.geom₁,r₀.geom₂,r₀.llg₁,r₀.llg₂,r₀.stationarity,r₀.ends₁,r₀.ends₂⟩
  have he : energy F D a b =ᶠ[𝓝 t] total F D.medium a b :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Set.Icc 0 T from Icc_mem_nhds ht.1 ht.2).mono fun _ => w.energy_eq
  refine ⟨hs,r.power.congr_of_eventuallyEq he,?_,hs.force.trans (drive_eq F D a b),?_⟩
  · rw [w.orbit_eq (Set.Ioo_subset_Icc_self ht)]
    exact r.angle
  · have h₁ : f.v₁ t = speed a t := (r.read D.background).1
    have h₂ : f.v₂ t = speed b t := (r.read D.background).2.1
    have ha : f.S = L*h := Film.area_eq D.thickness
    have hp := hs.power
    rw [h₁,h₂,ha] at hp
    exact hp

theorem chain :
    (∫ t, (filmFlow F D a b).rate t ∂window T) = energy F D a b T - energy F D a b 0 :=
  ac_chain w.pos w.ac (w.tests.mono fun _ ht => ht.2.1)

theorem laws : (filmFlow F D a b).OnWindow T :=
  Flow.onWindow_of_regular w.pos
    (both_regular D.profile.tails D.A D.params.field w.one.ac w.one.velocity).1
    (both_regular D.profile.tails D.B D.params.field w.two.ac w.two.velocity).2
    (w.tests.mono fun _ ht => ht.1) w.chain

end Window

end MicromagneticDynamicsLaw.FerriJoint
