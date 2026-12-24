# What to read

This guide explains what the Lean files prove about *Splitting into Two Magnetic Phases Minimizes the Hubbard Doping Energy in Two Dimensions to Leading Order at Strong Repulsion and Light Doping* and where to look.

## The short version

1. All five theorems of the paper are proved: Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 2.1 and Theorem 5.3. Those on energies and ground states speak about the actual Hubbard and projected t-J Hamiltonians on the fermionic Fock space of the torus $(\mathbb{Z}/L\mathbb{Z})^2$.
2. Everything is proved from Lean's three axioms alone. No outside result is assumed. This includes Proposition 5.6, the positivity of the pair function $\Xi_0(K)$ for $K \ne 0$, which the paper verifies with a computer. Lean's kernel checks a certificate for it (see below).
3. To trust the result you need to read the statements in `RegistryChallenge.lean`, with the definitions at its beginning. `HubbardPlane/Defs.lean` has the same definitions. Lean checks the rest.

All hypotheses of a theorem stand in its Lean statement and in the definitions that it uses. The comments above the compared theorems name them, too. Other comments of the library are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

The numbers of theorems, equations and sections are those of version 2 of the paper. In `HubbardTexture/`, `HubbardDoping/` and `HubbardCoexistence/` they are those of three earlier papers. The names `section_1_1_exchange_density`, `section_1_3_undoped_energy` and `section_1_3_minimal_energy` come from there, too. In this paper the three facts belong to Section 1.2.

## The compared statements

`RegistryChallenge.lean` has the definitions and seventeen theorems with open proofs. It imports Mathlib only. `RegistrySolution.lean` imports the library, which proves the same statements under the same names.

| Paper | Lean |
| --- | --- |
| Theorem 1.1, and the same with the upper limit (not in the paper) | `theorem_1_1` |
| Theorem 1.2, energies | `theorem_1_2_energy` |
| Theorem 1.2, states | `theorem_1_2_states` |
| After Theorem 1.2: the thermodynamic limit first | `theorem_1_2_energy_iterated`, `theorem_1_2_states_iterated` |
| Theorem 1.3 | `theorem_1_3` |
| Theorem 2.1 | `theorem_2_1` |
| Theorem 5.3, for $X = \mathbb{R}^d$ and for $X = \mathbb{Z}^d$ | `theorem_5_3_continuum`, `theorem_5_3_lattice` |
| Proposition 5.6 | `prop_5_6` |
| The exchange density $a$, the limit of $-F_0/(JN)$, exists and is positive | `section_1_1_exchange_density` |
| $a$ is the limit of $-F_0/(JN)$: the ground energy without holes is $-J$ times the largest expectation of the exchange sum | `section_1_3_undoped_energy` |
| $\omega_{\mathrm{AF}}$ has the minimal energy density: $a$ is the largest singlet density of translation invariant spin states, and it is attained | `section_1_3_minimal_energy` |
| Not in the paper: $e_\infty(\rho)$ is a lower limit of a bounded quantity for all small $\rho > 0$; sequences and translation-averaged local spin limits as in Theorem 1.2 exist | `eInfty_genuine`, `scalingSequence_exists`, `joint_limits_exist`, `iterated_limits_exist` |

Remarks on the statements.

- **The zero point of the energies.** The kinetic energy is $K = \Pi V_{\mathrm{hop}} \Pi + 4h$: for each hole, 4 is added to the hopping energy. The doping energies are $X_h = E_h - E_0 - h(U/2 - 4)$ and $Y_h = F_h - F_0 + 4h$, where the interaction of the Hubbard model is $\frac U2 \sum_x (n_x - 1)^2$.
- **Theorem 1.1** uses the smallest value of $\langle K\rangle/N$ over all states with $h$ holes and no doubly occupied site, along even tori.
- **Theorem 1.2** is about even tori with $L \ge 4$, $U > 0$ and $h \le N$. The states are averaged over the translations of the torus before the limit.
- **The limits with the thermodynamic limit first** are stated without the claim that the inner limit exists for each fixed $\delta_k$ and $U_k$. Let $0 < \delta_k < 1$, $R_k = (U_k/4)^{1/4} \to \infty$ and $\delta_k R_k^2 \to c$ with $0 < c < \rho_*$. Then, for every $\varepsilon > 0$ and all large $k$, $R_k^2 X_h/h$ and $R_k^2 Y_h/h$ are within $\varepsilon$ of $\kappa_2$ for all large even $L$ with $h/N$ close to $\delta_k$.
- **Theorem 1.3.** The numbers $\lambda_j$ are the values of the variational principle, over the $j$-dimensional spaces of smooth functions with compact support in $\Omega$, that is, with Dirichlet conditions. The paper allows this reading. That for nonempty $\Omega$ of finite area these values are the eigenvalues of the operator with Dirichlet conditions is a standard fact, and it is not proved here.
- **Theorem 2.1** is stated for all states with $1 \le h \le N$ holes and no doubly occupied site, pure or mixed, as positive operators of trace one on Fock space, and for even $L \ge 4$.
- **Theorem 5.3** is stated for every dimension $d \ge 1$. (For $d = 0$ momentum space is the one point $K = 0$, about which the hypotheses say nothing.) The field of projections is $P(x)$, of rank at most one in $\mathbb{C}^2$, and $\Omega$ is the set where $P(x) \ne 0$. The values of $q$ are in any normed group, and the space of $\Phi$ is a separable real Hilbert space. A complex Hilbert space with the real part of its inner product is one. In the second part the paper assumes $\Xi(K) \ge 0$ for all $K \ne 0$, Lean only for almost all $K$. The integral of $\mathrm{tr}\,|\widehat{\mathfrak n}(K)|^2\, \Xi(K)$ over $K$ is taken in $[-\infty, \infty)$, with the convention $0 \cdot (-\infty) = 0$ as in the paper.
- **Proposition 5.6** also says that the integral that defines $\Xi_0(K)$ converges, for every $K \ne 0$.

**Values that Lean fills in.** Lean gives a fixed value to the infimum of an empty set of real numbers, to the lower or upper limit of an unbounded quantity, to the integral of a function that is not integrable and to a quotient with denominator zero. None of these values matters for the theorems. The ground energies are infima over nonempty sets, because $h \le N$. The lower and the upper limit in Theorem 1.1 are taken of a bounded quantity along a nontrivial filter for all small $\rho > 0$ (`eInfty_genuine`), and only these $\rho$ matter for $\rho \to 0$. The limit that defines $a$ exists (`section_1_1_exchange_density`). In the limits of Theorem 1.2 one has $h \ge 1$ eventually, because $c > 0$ and $\delta_k > 0$, so the energy per hole is a true quotient. In Theorem 5.3 the entries of $P$ and, almost everywhere, the functions $\psi_j$ are zero outside of a set of finite volume, because the trace of a projection $P(x) \ne 0$ is at least 1. So their Fourier integrals and sums converge. The integrals in $\mathcal{Q}_\theta$ converge, because $\widehat\psi_j$ decreases fast, $\widehat{\mathfrak n}$ is bounded and $w$ grows at most like $|p|^2$. The denominator $\mathcal{D}$ in $\beta$ is positive for almost every $p$, for every $K \ne 0$: in Theorem 5.3 this is a hypothesis, and for the map $\Phi_0$ it follows from Lemma 5.5. The one point $K = 0$ does not matter, because $d \ge 1$. The form in Theorem 1.3 is an integral of a continuous function with compact support.

## The letters

The names in Lean are those of the letters of version 1. In the definitions and above the compared theorems the comments use the letters of version 2. Other comments in `HubbardPlane/` use those of version 1.

| Lean | Version 1 | Version 2 |
| --- | --- | --- |
| `pairF`, `pairB`, `pairG`, `pairD` | $F$, $b$, $G$, $D$ | $\mathcal{F}$, $\mathcal{B}$, $\mathcal{G}$, $\mathcal{D}$ |
| `pairJ`, `J0`, `Hfun` | $J(K)$, $J_0(K)$, $H(K)$ | $\Xi(K)$, $\Xi_0(K)$, $\overline\Xi(K)$ |
| `signN` | $N = 2P - 1$ on $\Omega$ | $\mathfrak n$ |
| `trev`, `trevHat` | $\mathcal{T}$ | $\Theta$ |
| `jumpAmp`, `jumpOf` | $J_{DD'}$ | $\mathcal{J}_{DD'}$ |
| `κ` | $\kappa$ | $\varkappa$ |
| `scaleAvg` | the mean over $\nu$ | the mean over $\varpi$ |

## The computation in Proposition 5.6

The paper needs that $\overline\Xi(K) = 8\,\Xi_0(K)/(\rho_0 |K|^2)$ is at least $0.025 \min(1, 4|K|^{-2})$ for all $K \ne 0$, where $\Xi_0$ is the pair function for $w(p) = |p|^2$, $\mu = 1$, $\theta = 0.534$ and the map $\Phi_0$ of equation (5.6), an integral over $p \in \mathbb{R}^2$ with $dp/(2\pi)^2$, and $\rho_0 = 1/(4\pi)$. It uses estimates by hand for very small and very large $|K|$ and a program with interval arithmetic in between. The Lean proof is a new one. All files are in `HubbardPlane/Pair/`.

1. *Small and large $|K|$.* For $|K| \le 1/10$ (`Small`) and $|K| \ge 10$ (`Large`) the inequality is proved by estimates. For small $|K|$ they use polar coordinates around the midpoint of $p$ and $p + K$, for large $|K|$ a radial bound around each of the two points.
2. *Two radii.* The integrand depends on $A = |p|^2$ and $B = |p+K|^2$ only (`Integrand`, `Split`), and the plane is divided into columns $A_0 \le A < A_1$. In a column the integrand, with the sign changed, is bounded from above by a simple function, whose integral over the column is $\pi$ times a polynomial (`Angle`, `Majorant`). A lower bound for the integral of the difference is added up over cells in $(A, B)$ (`Weigh`, `PhiCell`). Next to the points with $|p| = |p+K| = 1$, where $\mathcal{D}$ vanishes, and for large $|p|$ there are separate estimates (`Near`, `Tail`).
3. *Certificate.* `Check` is a function on natural numbers that verifies such bounds for an interval of $|K|$ at once. The data in `Data/` cover $1/10 \le |K| \le 10$ with 179 intervals and about 93,000 cells. That a positive answer implies the inequality for every $|K|$ in the interval is proved in Lean (`SoundEnd`, `MiddleRange`). The answer itself is found by Lean's kernel (`decide +kernel`), so that no compiled program is trusted and `native_decide` is not used.

## The definitions

All definitions of the compared theorems are in `HubbardPlane/Defs.lean`.

| Content | Paper |
| --- | --- |
| Torus, $J = 4/U$, $R$, hole density, $X_h$ and $Y_h$; Fock space, the two Hamiltonians, ground energies at fixed electron number | Section 1.2 |
| The exchange density $a$; ground states (pure or mixed), spin states on $\mathbb{Z}^d$, saturated states, antiferromagnetic energy minimizers, translation-averaged limits | Section 1.2 |
| $e_\infty(\rho)$, $\rho_*$, $\kappa_2$ | Sections 1.1 and 1.2 |
| Textures, the Berry connection, $W$, the values $\lambda_j$ | Section 1.4 |
| $\mathcal{F}$, $\mathcal{B}$, $\mathcal{G}$, $\mathcal{D}$, $\beta$, $\Xi(K)$, time reversal and the form $\mathcal{Q}_\theta$ | Section 5 |
| $\Phi_0$, $\Xi_0$ and $\overline\Xi$ | Section 5.5 |
| The kinetic energy of holes, the projection $p_x$, states with $h$ holes | Sections 1.2 and 2 |

The definitions of the model are stated for $d = 2$ and $d = 3$, because the libraries of the earlier papers treat both. For $d = 2$ the general formulas $\rho_* = (ad/(2K_d))^{d/(d+2)}$ and $\kappa_d = (1 + 2/d) K_d\, \rho_*^{2/d}$ with $K_d = \frac{d}{d+2} (2\pi)^2 |B_1|^{-2/d}$ give $K_2 = 2\pi$, $\rho_* = (a/(2\pi))^{1/2}$ and $\kappa_2 = 4\pi\rho_*$, as in the paper.

## How the proofs are organized

`HubbardCoexistence`, `HubbardDoping` and `HubbardTexture` are the libraries of three earlier papers. The first two have the Hamiltonians, the comparison of the two models, the splitting of ground states into two phases, the directions of cells and flipped spins, and the bounds for loops of a hole. From `HubbardTexture`, the library for the cubic lattice, only general parts are used: Fourier transforms, textures, the variational principle, a maximal inequality on lines, long moves of a hole and the singlets of two spins. `HubbardPlane` adds the following.

| Paper | Files in `HubbardPlane/` |
| --- | --- |
| Theorem 5.3 with Lemma 5.2, time reversal | `Pair/Time`, `TimeKernel`, `TimeFactsR`, `TimeFactsZ`, `TimeCore`, `TimeLower`, `TimeReg`, `Theorem` |
| The pair function, Lemma 5.5 and Proposition 5.6 | `Pair/Integrand` and `Pair/Certificate` with the files named above |
| Lemma 5.1 and Theorem 1.3 | `Texture/` |
| The bounded form on the lattice, Lemma A.4 and Proposition A.5 | `Limit/` |
| Flipped spins, Lemma 4.1 to Proposition 4.3 | `Flip/` |
| Walls, Proposition A.1 | `Wall/` |
| The uncertainty of the direction of a cell, Lemma D.1 | `Noise/` |
| The energy of the jumps, Proposition A.2 with Lemma D.2 | `Jump/` |
| Pairs of points on a line, Proposition A.3 | `Body/Line*` |
| The end of the proof, Appendix A.7 | `Body/`, and `Main/Kinetic`, `Main/States` for Theorem 2.1 |
| Theorem 1.1 and Theorem 1.2 | `Main/Infinite`, `Main/StrongPhases`, `Main/Strong` |

## Which steps are proved differently

None of these changes a statement of the theorems. The lemmas and propositions below are proved in the form that the theorems need.

1. **Walls (Appendix A.2).** A wall of weak type has at most $\varkappa^2 l$ flipped sites in each of its two cells, where the paper allows $\varkappa^2 |D|$ and counts those near the wall separately. The number of marked sites is of the same order. With this choice almost every line through two cells meets no flipped site. So Lemma E.2, the dyadic intervals and the general paths of Lemma E.1 in Appendix E are not needed, and they are not formalized. Proposition A.1 and Proposition A.2 are proved for these walls.
2. **Parameters.** $\varkappa$ is a small constant that is chosen after $\delta$ and $b$, where the paper has $\varkappa = (\log l)^{-3}$. The side $l$ is of the order $\varepsilon^{-9/20}$, an example of the choice in (A.1).
3. **Lines (Appendix A.4 and Appendix F).** The sum over a line is compared with means over the interval between the middles of two neighboring cells. So the values of $N_j$ at the middle points $p_j$, the second sum in (A.7), do not occur. The lines are cycles in the torus, and the phases are chosen for each window. The covering by $\mathbb{Z}$ is not used. Proposition A.3 is stated for all lines in both directions together.
4. **Lemma 4.1 and Lemma 4.2.** The constant $\kappa_0 = 1/(\pi - 2)$ is replaced by its lower bound $0.875$, which gives $0.4666\ldots$ in place of $\alpha_2$. This is still larger than $0.466$. The last estimate of Lemma 4.2 has the factor $\delta/b$ in place of $C b^{-2}$. That is enough.
5. **Proposition A.5 (Appendix B).** Before the square is completed, a small positive number is added to the denominator $\mathcal{D}$ for pairs of small momenta. This cut-off costs little and removes the singularity at the Fermi surface. So the estimates of shells in Lemma B.3 and the comparison (B.5) are not needed, and they are not formalized. It is enough to know that the pair function of the lattice is at least $-\varepsilon$. For large $|K|$ the average over the directions of $p$ is not used. Then the number in the last bracket of Appendix B.4 is $0.694$ and not $0.847$, and this is positive, too.
6. **Lemma A.4** is proved for an orthonormal basis of the range of a projection. The operators $0 \le \Gamma \le \mathbf{1}_\Omega P$ are reduced to projections before.
7. **Proposition 5.6.** The computation is a new one, described above. It does not use the programs of the paper.
8. **Long moves of a hole.** A hole goes around unit squares on a ladder. For an odd distance $m$ this exchanges it with the spin at that distance in at most $11 m$ steps, and all other spins stay at their places. An even distance is the sum of two odd ones. The motions in blocks of six sites in Lemma E.1 are not used.

## What is not formalized

- That the values $\lambda_j$ are the eigenvalues of an operator with Dirichlet conditions.
- The remark after Theorem 1.2: the energy for $\rho_* \le c < 1$.
- Lemma E.2, the general form of Lemma E.1, and Lemma B.3, because the proofs here do not need them.
- Remark 5.4, the values that the paper gives as decimals ($\rho_* \approx 0.431$, $\kappa_2 \approx 5.42$, $\alpha_2 = 0.46694\ldots$), the limit of the pair function for $|K| \to \infty$ and its table, and the second program of the paper.
- The physical picture, the conjecture and the open questions, the discussion, and the relation to earlier work.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
