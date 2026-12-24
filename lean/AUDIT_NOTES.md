# Notes on scope

## No outside input

No theorem has an outside result as a hypothesis. Proposition 5.6, which the paper verifies with a computer, is proved with a certificate that Lean's kernel evaluates. `native_decide` is not used. [WHAT_TO_READ.md](WHAT_TO_READ.md) describes the certificate.

## Conventions

- The torus has even side $L \ge 4$. The hopping amplitude is 1, $U > 0$, $J = 4/U$ and $R = J^{-1/4}$. The definitions of the model cover $d = 2$ and $d = 3$, with $R = J^{-1/(d+2)}$. The theorems of the paper use $d = 2$.
- The zero point of the energies: $2d$ is added to the hopping energy for each hole, here 4. The interaction is $\frac U2 \sum_x (n_x - 1)^2$. So $X_h = E_h - E_0 - h(U/2 - 4)$ and $Y_h = F_h - F_0 + 4h$.
- `torusE d L U h` and `torusF d L U h` are the ground energies $E_h$ and $F_h$ at $N - h$ electrons, for $h \le N$.
- `kineticMin d L h` is the ground energy of the projected model at $J = 0$ with $h$ holes, plus $2dh$.
- `eInfty d ρ` is a lower limit of real numbers. `eInfty_genuine` proves for all small $\rho > 0$ that the filter $L \to \infty$, $h/N \to \rho$ is nontrivial and that the quantity is bounded along it.
- The exchange density $a$ is defined as an upper limit along even tori. `section_1_1_exchange_density` proves that the limit exists and is positive.
- A ground state is a positive operator of trace one on Fock space, carried by the sector, with the lowest energy. So mixed states are included.
- A spin state on $\mathbb{Z}^d$ is a consistent family of density matrices on finite windows. Limits are limits of all matrix entries on every window, after averaging over the translations of the torus.
- `texLambda Ω χ α j` is the infimum over the $j$-dimensional spaces of smooth functions with compact support in $\Omega$ of the largest value of the form on unit vectors. These are Dirichlet conditions. It has values in $[0, \infty]$, and the sum in Theorem 1.3 is one in $[0, \infty]$.
- `timeQ` is the form $\mathcal{Q}_\theta(\Gamma)$ of equation (5.3). For a smooth texture and smooth orbitals with compact support it is the energy of Lemma 5.1. This lemma is proved in the library (`lemma_5_1`) and is not compared.
- `pairBeta` is a real number. Where its denominator $\mathcal{D}$ vanishes, Lean's division by zero drops the last term. By the hypothesis of Theorem 5.3 this set of $p$ has measure zero for every $K \ne 0$.
- `pairJ` is the pair function $\Xi$, with values in $[-\infty, \infty]$, and under the hypotheses of Theorem 5.3 in $[-\infty, \infty)$ for every $K \ne 0$. `eintegral` is the integral of the positive part minus that of the negative part. The positive part is integrable in Theorem 5.3, so $\infty - \infty$ does not occur.
- In Theorem 5.3 the projection $\Gamma \le P$ is given by an orthonormal basis of its range (`IsFrame`, `IsLatFrame`). For $\mathbb{R}^d$ the Fourier transforms of these functions decrease faster than every power, as in the paper. The time reversal $\Theta$ enters through its action on Fourier transforms (`trevHat`).

## Reading Theorem 1.2

The theorems on energies are about sequences of even tori, couplings and hole numbers with $R \to \infty$, $L/R \to \infty$ and $\delta R^2 \to c$. A subsequence of such a sequence is again one, so limits along subsequences are included. The theorems on states say that every local limit of translation-averaged ground states is the mixture in which the saturated state has the weight $c/\rho_*$. They do not describe the shape of the ferromagnetic region.

## Differences between the proofs

The main statements are those of the paper, with a slightly weaker hypothesis in the second part of Theorem 5.3. Some steps are stated or proved differently; see [WHAT_TO_READ.md](WHAT_TO_READ.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
