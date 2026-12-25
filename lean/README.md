<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000170](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000170&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Splitting into Two Magnetic Phases Minimizes the Hubbard Doping Energy in Two Dimensions to Leading Order at Strong Repulsion and Light Doping

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/


Checked with lake comparator and nanoda.

Theorem numbers as in version 2 of the paper. (Theorems 2.1 and 5.3 and Proposition 5.6 are Theorems 10.1 and 2.3 and Proposition 3.2 of version 1.)

This folder proves the five theorems of the paper. The statements on energies and ground states are about the actual Hubbard and projected t-J Hamiltonians on the fermionic Fock space of the torus $(\mathbb{Z}/L\mathbb{Z})^2$.

**Proved:**

- **Theorem 1.1** (lowest kinetic energy at infinite repulsion and low hole density, with 4 added to the hopping energy for each hole).
- **Theorem 1.2** (doping energy and ground states at strong repulsion), for joint limits and with the thermodynamic limit first (without the claim that the inner limit of the energies exists).
- **Theorem 1.3** (an inequality for Schrödinger operators in a texture), for the values of the variational principle with Dirichlet conditions.
- **Theorem 2.1** (the general lower bound for holes).
- **Theorem 5.3** (a bound by pairs of momenta, on $\mathbb{R}^d$ and on $\mathbb{Z}^d$, $d \ge 1$).
- **Proposition 5.6** (the pair function $\Xi_0(K)$ is positive for $K \ne 0$), the computer-assisted step of the paper. Lean's kernel evaluates a certificate for it.

**Assumed:** nothing but Lean's three axioms `propext`, `Classical.choice` and `Quot.sound`. No theorem has an outside result as a hypothesis. The results of the earlier papers that the proofs use are proved here, too.

**Not in Lean:**

- That the values of the variational principle in Theorem 1.3 are the eigenvalues of the operator with Dirichlet conditions.
- The remark after Theorem 1.2 on the energy for $\rho_* \le c < 1$, and the values that the paper gives as decimals.
- The programs of the paper for Proposition 5.6, its table and its figure. The certificate here is a different computation.
- The physical picture, the relation to earlier work, and the discussion.

Some steps of the proofs differ from the paper, among them the walls between cells and the limit of the lattice form. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them. None of them changes a statement of the theorems.

The one file with open proofs is `RegistryChallenge.lean`. It states the seventeen compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the libraries and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
