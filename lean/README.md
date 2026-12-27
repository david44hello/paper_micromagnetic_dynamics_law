<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lean proves estimates in Theorems 1.1–1.5 under the hypotheses below. The general area and boundary results in 1.2(d) are conditional on weighted Sobolev coarea and scalar Gauss–Green with traces. Both results are passed as theorem inputs and are not proved here. For unspecified energies in 1.3(c,d) and 1.4(b,c) the proofs assume the variation identities described below. The library derives them for the stated regular classes. For twisting in 1.2(d), Lean gives an instantaneous Bloch-wall example. Generic dynamical twisting is not proved here. In 1.5(c), Lean transfers variational stationarity. The classical equation transfer assumes the traveling equation on the extended profile. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs have the stated types. | passed |
| nanoda | An independent checker verified the exported comparison proofs. | passed |
| Comparator | The selected proofs match their independently stated Lean targets. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_micromagnetic_dynamics_law/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Exact Speed and Switching Limits Survive Even When 3D Magnetic Patterns Deform

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_micromagnetic_dynamics_law).

## How to read the abstract of version 1

Coverage follows the numbered theorems, with four qualifications to the shorter wording in the abstract.

- **Switching.** The lower bound is on the RMS induction **times the duration**. The induction alone has different units.
- **Stray fields.** The transverse mass uses the chosen easy axis, z in the perpendicular case and y in the in-plane case. The log 2 limit is for the normalized signed cross-term in the specified twist orientation. The twist scale tends to zero first, followed by the limit of infinite thickness divided by wall width.
- **Planar motion.** The neutral Gram bound controls correlations and dissipation. It gives no bound on arbitrary neutral velocity. No stall and signed deflection concern charged limiting mean motion with positive damping under the stated current, energy and convergence hypotheses.
- **Compensation.** Equality of the spin densities and equality of the magnetizations give different compensation conditions when the gyromagnetic ratios differ. The two conditions coincide when the ratios agree.

## What the proofs establish

The estimates apply to solutions of the stated equations. They do not assert existence or long-time convergence of arbitrary driven solutions. The [claim map](CLAIM_MAP.tsv) identifies the declarations for each part. The [reading guide](WHAT_TO_READ.md) gives the input conventions, witnesses and sources.

| Result | Formalized conclusions |
| --- | --- |
| 1.1 | The pinned power law uses the pinning chain rule of the paper or the regular functional hypotheses of `PinChain`. Other results include the force law, mobility floors, separate equality tests, current ceiling and conditional pinning. |
| 1.2 | Finite and limiting torque bounds, sharp projection constant, interior field control, the log 2 limit and chiral torque bounds with the inputs above. The finite traveling-profile criterion includes zero energy change and zero mean phase. |
| 1.3 | Charge transport, seam correction and Hermitian Gram bounds. For general energies, the force law assumes the shift pairing. The power and pure-motion arguments assume the time pairing and the indicated energy regularity. The velocity and Hall conclusions use the corresponding balances. |
| 1.4 | Dissipation from endpoint geometry. For general energies, the impulse proof assumes absolute continuity and the energy derivative pairing. The symmetry argument uses the rotation pairing or its torque consequence. The proofs include sharp paths and a physical triaxial example. |
| 1.5 | Coupled mobility, spin and canting laws, conservative dispersion and width scaling. Stationarity transfers along corresponding variations. The separate classical equation transfer assumes the traveling equation throughout the extended profile. Deriving a pointwise equation from variational stationarity alone is outside the proof. |
| 2.1–2.3 | Gilbert force conversion, projection inequalities, translation invariance and the variational tests. |

215 declarations are mapped. 211 are proved under their own stated hypotheses. The remaining 4 also use one of the two outside theorems below. These counts include several forms of the same result. The map links **33 comparison targets** to theorems in 1.1, 1.2, 1.3, 1.4 and Lemma 2.3. The remaining 182 entries are checked in the library, including all the two-layer results. Comparator checks the matching Lean statements. The correspondence with the paper is described separately.

Some comparisons check a special case of a broader library proof.

| Compared case | Broader proof in the library |
| --- | --- |
| Strong wall motion | `Limits` also treats weak walls under the balance laws below. |
| Localization on every positive time window for the static Zeeman field | `ZeemanLocal.static_field` needs just the chosen window. The spatial decay or compact-cell hypotheses also supply the integrability of the uniform-field pairings. |
| Hall angles with the principal axes aligned to the coordinates | `RotateHall.OnWindow.principal_hall` allows tilted axes without rotating the periodic cell. Physical angles require nonzero drives. |
| Escape with a finite-RMS drive and spatially square-integrable fields | `EscapeRaw.escape` requires the spatial applied axial torque pairing almost everywhere in time and allows divergent pulse energy. `escape_variation` also uses the rotation first variation. |

The switching comparisons assume the energy derivative pairing where needed and express torque by the field pairing. The impulse comparisons use finite RMS and nonnegative internal energy change. `WeightedPulse.axial_energy` proves the weighted axial bound even for infinite unweighted exposure when the weighted cost is finite. `SwitchingGilbert` projects a spatially square-integrable internal field. `EscapeRaw.tangent_sum` identifies the combined tangent field from the Gilbert equation. The pole comparison sets the entire internal field to zero. Its library counterpart needs only the tangent part to vanish.

The library does not infer differentiability of an arbitrary energy from a spatial L² field alone, or the time chain rule for an unspecified functional from a boundary condition alone. No deduction of those identities from field and boundary data alone is claimed for unrestricted functionals.

## When energy derivatives are proved

For regular energy functionals the library derives the path identities used in the comparisons. In these results an H¹ path is represented in L² by the spin, or its excess on infinite domains, and its weak spatial derivatives. The weak natural boundary pairing gives one first variation acting on all admissible tangent tests.

- In 1.1(a), `PinChain` treats locally Lipschitz pinning energies on the admissible graph with a Fréchet derivative within that graph represented on tangent tests. Square integrability of a field alone would not justify a time derivative.
- In 1.3(c,d), `PlaneChain` treats C¹ functionals in a configuration space with regular time paths and differentiable translation orbits. It derives the internal energy derivatives and the translation cancellation for invariant energies. The comparison requires the pinning variation and time pairing when pinning is present. `PlaneChain.Chart.Robin.power` also derives the latter for a C¹ pinning energy represented on tangent directions.
- In 1.4(b,c), `SwitchChain` derives absolute continuity and the time and rotation identities from a locally Lipschitz energy on the weak gradient graph, the path regularity and a Fréchet derivative within the graph represented on all tangent tests. The scalar energy must agree with the functional along the path, including both endpoints. `SwitchMaterial` verifies this regularity for the specified exchange, uniaxial, chiral and magnetostatic terms with bounded measurable local coefficients.

## Assumptions and scope

1. The directional area bound of 1.2(d) uses weighted Sobolev coarea for the precise representative. A general boundary formula uses the scalar Gauss–Green identity on the products in that formula. The strip calculation has its own proof from linewise hypotheses.
2. For 1.4(c), the proof derives the interior field from the Maxwell projection for a uniformly magnetized ellipsoid. It proves strict separation of the sample costs by estimates on the exact semiaxis integrals.
3. The strong wall proofs use the weak natural boundary pairing, essentially time-uniform spatial L¹ bounds for the excess and gradient columns, and the stated time regularity. For pinning, the comparison assumes differentiability of the pin energy along the path and its derivative formula. For general internal functionals, the solution hypotheses include energy regularity and the first-variation chain rule along the path. For pure planar motion the comparison accepts local absolute continuity or continuity at zero with differentiability at positive times. The planar laws use the first variation along translations and spatially square-integrable torque and pinning variation on both geometries. The switching symmetry test uses the first variation under rotations. For weak walls the paper assumes the corresponding force, energy and, where used, rotation laws.
4. The normalized envelope uses an axial anisotropy and positive limiting width. At zero width the undivided bound applies. The pole obstruction concerns a spatially uniform finite-RMS axial drive with zero internal tangent force. Neutral deflection is relative to net force.

The transport estimates hold for real charge. The library proves integrality and conservation for smooth slabs with the paper’s spatial energy bounds. The computational and experimental comparisons, rounded decimal values and open questions in the paper are outside the proof. No numerical experiment is a premise of a mapped inequality.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/) and have Git, Python 3, Bash and GNU coreutils on the path. From this directory run

```bash
./scripts/check.sh
```

The project pins Lean and Mathlib to v4.37.1. The first run downloads dependencies and builds the library. The expected last line is `PASS. Build, mapped declarations, axiom dependencies and comparison.`

The open proofs in [RegistryChallenge.lean](RegistryChallenge.lean) specify the comparison problems. [RegistrySolution.lean](RegistrySolution.lean) proves them independently of that file. To inspect the headline types and axiom sets after the build, run

```bash
lake env lean PrintAxioms.lean
```

Copyright © Dave Goel 2026–now. All rights reserved for the original Lean work and documentation. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for the separate terms covering the two matrix-algebra excerpts.
