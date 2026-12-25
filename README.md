# Splitting into Two Magnetic Phases Minimizes the Hubbard Doping Energy in Two Dimensions to Leading Order at Strong Repulsion and Light Doping

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/DZRNS.CQTFG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25610769  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25584890

## Abstract

When a few electrons are taken out of an antiferromagnet with strong repulsion, the holes may gather in a ferromagnetic region and leave the rest undoped. In 1990 Emery, Kivelson and Lin calculated the energy of such a state for the t-J model. This is an upper bound, and it remained open whether another state has lower energy. We prove for the Hubbard model on the square lattice that, to leading order, no state has lower energy: the first correction to the energy -4t of each hole is exactly theirs, with J = 4t^2/U. This holds in the thermodynamic limit, for repulsion U → ∞ and a hole density of order U^(-1/2) at which the ferromagnetic region does not fill the lattice. In the ground states, a small window at a random place then shows a ferromagnet or an antiferromagnet, with the probabilities of the state of 1990. Many separate ferromagnetic regions are not excluded. At infinite repulsion, also in the thermodynamic limit, no state of a dilute gas of holes has a lower kinetic energy than the polarized one, to leading order in the density. The proof uses a new inequality for fermions in a turning spin background and is partly computer-assisted.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). All main theorems (Theorems 1.1, 1.2, 1.3, 2.1 and 5.3) are proved in Lean, with no step of this paper and no result of the literature assumed. This includes the statement after Theorem 1.2 on the thermodynamic limit at fixed δ and U (without the claim that this first limit exists), and Proposition 5.6, which the paper verifies with a computer. The Lean proof does not use the programs of the paper: it has a computation of its own, which Lean's kernel checks. The results of the three earlier papers of the author (doi:10.5281/zenodo.25442552, doi:10.5281/zenodo.25581877 and doi:10.5281/zenodo.25583913) that the proofs use are proved in Lean as well. In Theorem 1.3 the numbers λ_j are the values of the variational principle. The lemmas and propositions are proved in the form that the main theorems need. Not formalized: Lemmas B.3 and E.2 and the general form of Lemma E.1, which the Lean proof does not need, that the λ_j are the eigenvalues of the operator, the energy for ρ_* ≤ c < 1 (after Theorem 1.2), Remark 5.4, the limit of the pair function for large |K| and its table, the values that the paper gives as decimals, and the other remarks.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000170&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/

## Contents

- `paper/phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf`: the paper (v2, 43 pages).
- `paper/phase_separated_state_hubbard_doping_energy_two_dimensions_v2.tex`: its LaTeX source.
- `paper/fig_fraction.pdf, paper/fig_energy.pdf, paper/fig_mechanism.pdf, paper/fig_pair.pdf, paper/fig_cells.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 01:00:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981373** (`2026-12-24 01:36:02 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 23:00:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981485** (`2026-12-24 23:50:10 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
