# Exact Speed and Switching Limits Survive Even When 3D Magnetic Patterns Deform

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/KGCHQ.PSPMZ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25686368  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25686367

## Abstract

We prove five exact, ansatz-free dynamical inequalities for the three-dimensional Landau–Lifshitz–Gilbert (LLG) equation across domain walls, deforming skyrmions, finite-time magnetization switching, and two-sublattice ferrimagnets, all from one geometric framework pairing exact translation, spin-rotation, and topological conservation identities with complex-structure Bessel and 3 × 3 Hermitian Gram–Schur inequalities on the sphere tangent bundle. First, on laterally periodic films with equal-energy equilibrium endpoints and finite excess energy, a completed-square mobility floor retains the Pontryagin phase-slip flux P_top under pure constant axial fields H_z > 0 (bounding energy-shifted velocity on finite windows and long-time velocity for global solutions with sublinear energy change) and proves the conditional implication that vanishing mean Pontryagin flux forces vanishing mean dissipation and velocity under longitudinal pure adiabatic spin-transfer torque (u = u_x e_x, finite mean width). Second, an all-field-strength quadratic torque-capacity velocity envelope paired with the sharp demagnetizing operator norm ‖P_∇ − (1/2)I‖ = 1/2 bounds the in-plane nonlocal stray-field torque universally by (1/2) μ_0 M_s^2 ∫ (1 − m_z^2) d³x (asymptotically sharp as h/Δ → ∞ in perpendicular-anisotropy slabs and in thin in-plane easy-axis films), classifies the interior-L² surface-charge cross-term (approaching ln 2 along a thick twisted-wall family), and gives exact 3D interfacial and bulk Dzyaloshinskii–Moriya torque ceilings. Third, on R² × (−h/2, h/2) or T² × (−h/2, h/2), a 3 × 3 Hermitian Gram–Schur inequality bounds velocity and dissipation for charged skyrmions (Q ≠ 0, via seam-free unfolded guiding-center velocity) and neutral textures (Q = 0, via pseudoinverse Schur splitting), enforces no-stall motion and mandatory Hall deflection for unpinned Q ≠ 0 skyrmions under nonzero planar pure adiabatic STT with static uniform field and vanishing total excess-energy rate, and yields √(|tan θ_1 tan θ_2|) ≤ 1/α for steady rigid force-driven motion (Q ≠ 0) along principal axes of a common dissipation tensor. Fourth, for field-only dynamics on any bounded 3D inhomogeneous spin-U(1)-invariant magnet with ΔE_int ≥ 0, spatially uniform axial drives obey the RMS floor ((1+α²)/(α γ_e)) ΔΘ while arbitrary space-time vector drives obey (√(1+α²)/γ_e) ΔΘ (extending Sun and Wang (2006) to all 3D inhomogeneous spin-U(1) magnets), proving that strictly beating this floor with ΔE_int ≥ 0 requires breaking spin-U(1) symmetry—demonstrated constructively by an exact closed-form triaxial-ellipsoid path (K_u = 0, ΔE_int = 0). Fifth, for bound two-sublattice ferrimagnetic walls, an unequal-damping weighted mobility floor with Sobolev control of the residual canting gyrotropy isolates angular-momentum compensation (s_1 = s_2, distinct from M_1 = M_2), alongside a separate homogeneous conservative reduced σ-model ceiling |v| < c_sw. Double-precision GPU LLG simulations across four suites (distinguishing directly tested PDE inequalities from illustrative finite-window and reduced-model comparisons) and a survey of published spintronics datasets illustrate the sharpness and scope of all five laws.

## Contents

- `paper/micromagnetic_dynamics_law_v1.pdf`: the paper (v1, 34 pages).
- `paper/micromagnetic_dynamics_law_v1.tex`: its LaTeX source.
- `paper/fig1_walker_3d_nonlocal.pdf, paper/fig2_skyrmion_gram_hall.pdf, paper/fig3_switching_dichotomy.pdf, paper/fig4_ferrimagnet_crossover.pdf`: the figures.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 13:15:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981840** (`2026-12-27 13:40:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
