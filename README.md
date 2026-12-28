# Exact Speed and Switching Limits Survive Even When 3D Magnetic Patterns Deform

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/KGCHQ.PSPMZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25700618  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25686367

## Abstract

We prove five exact, ansatz-free dynamical inequalities for the three-dimensional Landau–Lifshitz–Gilbert (LLG) equation across domain walls, deforming skyrmions, finite-time magnetization switching, and two-sublattice ferrimagnets, all from one geometric framework pairing exact translation, spin-rotation, and topological conservation identities with complex-structure Bessel and 3 × 3 Hermitian Gram–Schur inequalities on the sphere tangent bundle. First, on laterally periodic films with equal-energy equilibrium endpoints and finite excess energy, a completed-square mobility floor retains the Pontryagin phase-slip flux P_top under pure constant axial fields H_z > 0 (bounding energy-shifted velocity on finite windows and long-time velocity for global solutions with sublinear energy change) and proves the conditional implication that vanishing mean Pontryagin flux forces vanishing mean dissipation and velocity under longitudinal pure adiabatic spin-transfer torque (u = u_x e_x, finite mean width). Second, an all-field-strength quadratic velocity envelope paired with the sharp demagnetizing operator norm ‖P_∇ − (1/2)I‖ = 1/2 bounds the transverse nonlocal stray-field torque universally by (1/2) μ_0 M_s^2 ∫ (1 − m_a^2) d³x for the chosen easy axis a (a = z in thick perpendicular-axis slabs as h/Δ → ∞; a = y in thin in-plane-axis films, both asymptotically sharp), classifies the interior-L² surface-charge cross-term (whose normalized signed value for the specified twisted walls tends to ln 2 as twist scale δ → 0⁺ first, then h/Δ → ∞), and gives exact 3D interfacial and bulk Dzyaloshinskii–Moriya torque ceilings. Third, on R² × (−h/2, h/2) or T² × (−h/2, h/2), a 3 × 3 Hermitian Gram–Schur inequality bounds guiding-center velocity and dissipation for charged skyrmions (Q ≠ 0, unfolded guiding-center velocity) and controls correlations and dissipation for neutral textures (Q = 0, pseudoinverse Schur splitting); with α > 0, nonzero planar pure adiabatic STT (u = (u_x, u_y, 0)), static uniform field, and the stated common limits and energy condition, an unpinned Q ≠ 0 skyrmion's limiting mean velocity cannot vanish or align with u (no-stall and mandatory Hall deflection); and for steady rigid motion (Q ≠ 0, α > 0) under nonzero principal-axis forces of a common dissipation tensor, √(|tan θ_1 tan θ_2|) ≤ 1/α. Fourth, for field-only dynamics on any bounded 3D inhomogeneous spin-U(1)-invariant magnet with ΔE_int ≥ 0, spatially uniform axial drives obey the RMS impulse floor for (μ_0 H_a)_rms T of ((1+α²)/(α γ_e)) ΔΘ while the same RMS impulse for arbitrary space-time vector drives is bounded below by (√(1+α²)/γ_e) ΔΘ (extending Sun and Wang (2006) to all 3D inhomogeneous spin-U(1) magnets), proving that strictly beating this floor with ΔE_int ≥ 0 requires breaking spin-U(1) symmetry—demonstrated constructively by an exact closed-form triaxial-ellipsoid path (K_u = 0, ΔE_int = 0). Fifth, for bound two-sublattice ferrimagnetic walls, an unequal-damping weighted mobility floor with Sobolev control of the residual canting gyrotropy isolates angular-momentum compensation (s_1 = s_2, distinct from M_1 = M_2 when the two gyromagnetic ratios differ), alongside a separate homogeneous conservative reduced σ-model ceiling |v| < c_sw. Double-precision GPU LLG simulations across four suites (distinguishing directly tested PDE inequalities from illustrative finite-window and reduced-model comparisons) and a survey of published spintronics datasets illustrate the sharpness and scope of all five laws.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_micromagnetic_dynamics_law/tree/main/lean (checked with `lake comparator` and `nanoda 0.4.32`). The formalization proves estimates in Theorems 1.1–1.5 and Lemmas 2.1–2.3 of version 1 under the documented variational hypotheses (215 mapped declarations, including 33 comparison targets in `lean/RegistryChallenge.lean` and 182 library-only entries; 211 proved from the stated model data alone, and 4 in Theorem 1.2(d) conditional on weighted scalar Sobolev coarea or scalar Gauss–Green with traces passed as theorem inputs). For unspecified energies in 1.3(c,d) and 1.4(b,c), the proofs assume the stated variation identities (derived in the library for the documented regular classes). For twisting in 1.2(d), Lean proves an instantaneous Bloch-wall example rather than generic dynamical twisting; in 1.5(c), Lean transfers variational stationarity, while the classical equation transfer assumes the traveling equation on the extended profile. Coverage applies to the numbered results of version 1 (identical to version 2, which tightens four abstract clauses to match them) rather than an unqualified reading of the abstract, and excludes numerical simulations and unrestricted existence or convergence claims. There are no custom Lean axioms. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope, qualifications, and reproduction instructions.

## Contents

- `paper/micromagnetic_dynamics_law_v2.pdf`: the paper (v2, 34 pages).
- `paper/micromagnetic_dynamics_law_v2.tex`: its LaTeX source.
- `paper/fig1_walker_3d_nonlocal.pdf, paper/fig2_skyrmion_gram_hall.pdf, paper/fig3_switching_dichotomy.pdf, paper/fig4_ferrimagnet_crossover.pdf`: the figures.
- `lean/`: Lean 4 formalization of the numbered theorems under the documented variational hypotheses (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `third_party/`: licensing terms and third-party Apache-2.0 notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The original Lean 4 files (`lean/`) and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE`).
- The two third-party excerpts listed in `NOTICE` retain their original Apache License, Version 2.0 terms (see `NOTICE` and `third_party/`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_micromagnetic_dynamics_law/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_micromagnetic_dynamics_law/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (371 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 20:55:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_micromagnetic_dynamics_law/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_micromagnetic_dynamics_law/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 13:15:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981840** (`2026-12-27 13:40:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_micromagnetic_dynamics_law/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_micromagnetic_dynamics_law/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 23:55:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981910** (`2026-12-28 00:15:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
