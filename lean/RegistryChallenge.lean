-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Splitting into two magnetic phases minimizes the Hubbard doping energy in two dimensions to leading order

The compared statements of *Splitting into Two Magnetic Phases Minimizes the Hubbard Doping Energy in Two Dimensions to Leading
Order at Strong Repulsion and Light Doping* by Dave Goel: Theorems 1.1, 1.2, 1.3, 2.1 and 5.3, Proposition 5.6, and seven
supporting facts. The file imports Mathlib only. Nothing outside of Lean's library is assumed.

* First come the definitions: the fermionic Fock space of the torus `(ℤ / Lℤ)^d` with two spin states per site, the Hubbard
  and the projected `t-J` Hamiltonian, their ground energies and ground states, and local spin states.
* Then come Fourier transforms and the textures of Theorem 1.3, the pair function `Ξ` of Theorem 5.3 and Proposition 5.6, and
  the states with holes of Theorem 2.1.
* Then come the theorems with open proofs. The libraries `HubbardPlane`, `HubbardTexture`, `HubbardDoping` and
  `HubbardCoexistence` prove them.

Notation: `N = L^d`, `J = 4 / U`, `R = J^(-1/(d+2))`, `δ = h / N`. `E_h` and `F_h` are the ground energies of the Hubbard and
the projected `t-J` Hamiltonian with `N - h` electrons, `X_h = E_h - E_0 - h (U/2 - 2d)` and `Y_h = F_h - F_0 + 2dh`. So `2d` is
added to the hopping energy for each hole. The definitions of the model cover `d = 2` and `d = 3`. The theorems of the paper
have `d = 2`, except that Theorem 5.3 holds for every `d ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Which of the two Hamiltonians is considered: centered repulsive Hubbard or projected `t-J`. -/
inductive Model where
  | hubbard
  | tJ
  deriving DecidableEq, Repr

/-- Admissible even torus side length `L ≥ 4` (Section 1.2). -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`, for `U > 0`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- The length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`, for `U > 0`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1` and `h ≤ N`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

/-- Projected `t-J` excess energy `Y_h = F_h - F_0 + 2 d h`. -/
def excessY (d : Dim) (F_h F_0 : ℝ) (h : ℕ) : ℝ :=
  F_h - F_0 + 2 * d.toReal * (h : ℝ)

end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians (Section 1.2) -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` the value is `0` when `K` is the zero space, which does not occur
in the theorems. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`, repulsive for `U > 0`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The projection `Π` onto `projectedSpace`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S then ψ S else 0
  map_add' ψ χ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]
  map_smul' z ψ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]

/-- Projected `t-J` Hamiltonian `H_{tJ} = Π V_hop Π - J ∑_{⟨xy⟩} P_{xy}`. The sum over unoriented
bonds is written as half the sum over ordered pairs. -/
def tJOp (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) : Module.End ℂ (Fock (V × Fin 2)) :=
  projectionOp V * hoppingOp G * projectionOp V -
    ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- Hubbard ground energy with `n` electrons on the finite graph `G`, for `n ≤ 2 |V|`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

/-- Projected `t-J` ground energy with `n` electrons on the finite graph `G`, for `n ≤ |V|`. -/
def tJEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (tJOp G J) (projectedSpace V ⊓ electronSector (V × Fin 2) n)

end Lattice

section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`, for `L ≥ 1`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- Projected `t-J` ground energy `F_h` at `h` holes and `J = 4 / U` on `(ℤ / Lℤ)^d`, for `U > 0` and `h ≤ N`. -/
def torusF (h : ℕ) : ℝ := tJEnergy (torusGraph d.toNat L) (exchangeJ U) (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

/-- `Y_h = F_h - F_0 + 2 d h`. -/
def torusY (h : ℕ) : ℝ := excessY d (torusF d L U h) (torusF d L U 0) h

end Torus

end FockPart

/-! ## The exchange density (Section 1.2) -/

section ExchangePart

open scoped BigOperators

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the maximum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))

end Exchange

/-- The exchange density `a = lim A(Λ)/N` along even tori. `section_1_1_exchange_density` below states that the limit
exists and is positive for `d = 2` and `d = 3`. By `section_1_3_undoped_energy` it is the limit of `-F_0 / (J N)`. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop

end ExchangePart

/-! ## Ground states -/

section StatesPart

open scoped BigOperators InnerProductSpace

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

end Vectors

/-- Projection of the lattice onto the torus. -/
def toTorus {d : ℕ} (L : ℕ) (x : Fin d → ℤ) : Site d L := fun j => (x j : ZMod L)

end StatesPart

/-! ## Local spin states on `ℤ^d` and translation-averaged limits (Section 1.2) -/

section SpinStatesPart

open scoped BigOperators InnerProductSpace ComplexOrder
open Filter

variable {d : ℕ}

/-- Finite windows of `ℤ^d`. -/
abbrev Window (d : ℕ) : Type := Finset (Fin d → ℤ)

/-- A matrix on the spin configurations of every finite window. -/
abbrev LocalFamily (d : ℕ) : Type :=
  ∀ W : Window d, Matrix (W → Fin 2) (W → Fin 2) ℂ

/-- A state of spins `1/2` on `ℤ^d`: consistent density matrices on all finite windows. -/
def IsSpinState (ω : LocalFamily d) : Prop :=
  (∀ W, (ω W).PosSemidef ∧ (ω W).trace = 1) ∧
    ∀ (W W' : Window d) (hW : W ⊆ W') (σ τ : W → Fin 2),
      ω W σ τ = ∑ σ' : W' → Fin 2, ∑ τ' : W' → Fin 2,
        if (∀ x : W, σ' ⟨x.1, hW x.2⟩ = σ x) ∧ (∀ x : W, τ' ⟨x.1, hW x.2⟩ = τ x) ∧
            (∀ x : W', x.1 ∉ W → σ' x = τ' x) then ω W' σ' τ' else 0

/-- Translation of a window. -/
def shiftWindow (v : Fin d → ℤ) (W : Window d) : Window d := W.image fun x => x + v

/-- Invariance under all lattice translations. -/
def IsTranslationInvariant (ω : LocalFamily d) : Prop :=
  ∀ (v : Fin d → ℤ) (W : Window d) (σ τ : shiftWindow v W → Fin 2),
    ω (shiftWindow v W) σ τ =
      ω W (fun x => σ ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩)
        fun x => τ ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩

/-- Saturated, for a spin state `ω`: on every window it is supported on the totally symmetric spin subspace. -/
def IsSaturated (ω : LocalFamily d) : Prop :=
  ∀ (W : Window d) (π : Equiv.Perm W) (σ τ : W → Fin 2), ω W (σ ∘ π) τ = ω W σ τ

/-- The bond `{0, e_j}`. -/
def unitBond (j : Fin d) : Window d := {0, Pi.single j 1}

/-- Singlet expectation `⟨P_{0,e_j}⟩ = (1 - ⟨T⟩)/2` of a spin state `ω`, `T` the exchange of the two spins. -/
def bondSinglet (ω : LocalFamily d) (j : Fin d) : ℝ :=
  (1 - (∑ σ : unitBond j → Fin 2, ω (unitBond j)
    (fun x => σ ⟨Pi.single j 1 - x.1, (Finset.mem_insert.mp x.2).elim
      (fun h => Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (h ▸ sub_zero _))))
      (fun h => Finset.mem_insert.mpr (.inl (sub_eq_zero.mpr (Finset.mem_singleton.mp h).symm)))⟩) σ).re) / 2

/-- Antiferromagnetic energy minimizer, for a spin state `ω`, defined by its singlet density: translation invariant
with `∑_j ⟨P_{0,e_j}⟩ = a`. For `d = 2` and `d = 3` this is the largest value
(`section_1_3_minimal_energy`), so the Heisenberg energy density is minimal. -/
def IsAFMinimizer (ω : LocalFamily d) : Prop :=
  IsTranslationInvariant ω ∧ ∑ j, bondSinglet ω j = exchangeDensity d

/-- The matrix unit `|s⟩⟨t|` of the spin at a singly occupied site, zero otherwise. -/
def spinUnit {V : Type*} [Fintype V] [DecidableEq V] (x : V) (s t : Fin 2) :
    Module.End ℂ (Fock (V × Fin 2)) := singleOp x * (create (x, s) * annihilate (x, t))

/-- Translation-averaged spin matrix of a state on the torus: the average over `x` of the expectations
`tr (∏_{i ∈ W} |τ_i⟩⟨σ_i| ρ)`, the matrix units acting at the sites `x + i`. This is the spin matrix when
the sites of `W` stay distinct modulo `L`, which holds for every fixed `W` and all large `L`. Only such `L` matter in
the limits. Its trace is the averaged probability that all sites `x + i` carry one electron. -/
def torusFamily {L : ℕ} [NeZero L] (ρ : Module.End ℂ (Fock (Site d L × Fin 2))) : LocalFamily d :=
  fun W σ τ => ((L : ℂ) ^ d)⁻¹ * ∑ x : Site d L, LinearMap.trace ℂ (Fock (Site d L × Fin 2))
    ((W.attach.toList.map fun i => spinUnit (x + toTorus L i.1) (τ i) (σ i)).prod * ρ)

/-- Convergence on every window. -/
def LocalTendsto (seq : ℕ → LocalFamily d) (ω : LocalFamily d) : Prop :=
  ∀ W σ τ, Tendsto (fun n => seq n W σ τ) atTop (nhds (ω W σ τ))

/-- Ground states, pure or mixed, of the Hubbard or the projected `t-J` model on the torus with `N - h`
electrons. For `h ≤ N` these are the states with `h` holes. (For `h > N` the truncated subtraction gives zero
electrons.) -/
def IsTorusGround (d : Dim) (L : ℕ) [NeZero L] (m : Model) (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat L) U)
      (electronSector _ (torusSites d L - h)) ρ
  | .tJ => IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U))
      (projectedSpace _ ⊓ electronSector _ (torusSites d L - h)) ρ

/-- Finite-volume data along a sequence: even tori, couplings, hole numbers and ground states. -/
structure GroundSequence (d : Dim) (m : Model) where
  L : ℕ → ℕ
  ne : ∀ n, NeZero (L n)
  even_size : ∀ n, IsEvenTorusSize (L n)
  U : ℕ → ℝ
  U_pos : ∀ n, 0 < U n
  h : ℕ → ℕ
  h_le : ∀ n, h n ≤ torusSites d (L n)
  ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2))
  ground : ∀ n, IsTorusGround d (L n) m (U n) (h n) (ρ n)

/-- The averaged spin matrices along a sequence. -/
def GroundSequence.family {d : Dim} {m : Model} (S : GroundSequence d m) (n : ℕ) :
    LocalFamily d.toNat :=
  haveI := S.ne n
  torusFamily (S.ρ n)

/-- `ω` is a translation-averaged local spin limit of ground states along some sequence of even tori with `L → ∞` and
`h / N → δ`, at the fixed coupling `U > 0`. -/
def IsThermoLimit (d : Dim) (m : Model) (δ U : ℝ) (ω : LocalFamily d.toNat) : Prop :=
  ∃ S : GroundSequence d m, (∀ n, S.U n = U) ∧ Tendsto S.L atTop atTop ∧
    Tendsto (fun n => holeDensity d (S.L n) (S.h n)) atTop (nhds δ) ∧ LocalTendsto S.family ω

/-- The mixture `p ω_sat + (1 - p) ω_AF` of a translation invariant saturated state and an antiferromagnetic energy
minimizer, both of them spin states. It is a mixture for `0 ≤ p ≤ 1`, as in the theorems. -/
def IsCoexistenceMixture (d : Dim) (p : ℝ) (ω : LocalFamily d.toNat) : Prop :=
  ∃ ωsat ωAF : LocalFamily d.toNat, IsSpinState ωsat ∧ IsSpinState ωAF ∧
    IsTranslationInvariant ωsat ∧ IsSaturated ωsat ∧ IsAFMinimizer ωAF ∧
    ∀ W, ω W = (p : ℂ) • ωsat W + ((1 - p : ℝ) : ℂ) • ωAF W

end SpinStatesPart

end HubbardCoexistence

namespace HubbardDoping

/-! ## The doping energy, Theorems 1.1 and 1.2 -/

section DopingPart

/-- The volume of the unit ball in dimension `d`. -/
def Weyl.ballVol (d : ℕ) : ℝ := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- `K_d = (d / (d + 2)) (2 π)^2 |B_1|^{-2/d}`, for `d ≥ 1`. -/
def Weyl.weylK (d : ℕ) : ℝ := (d : ℝ) / (d + 2) * (2 * Real.pi) ^ 2 * Weyl.ballVol d ^ (-(2 : ℝ) / d)

open Filter Topology HubbardCoexistence
open HubbardDoping.Weyl (weylK)

/-- The smallest value of `⟨K⟩`, `K = Π V_hop Π + 2 d h`, over all states with `h` holes on `(ℤ/Lℤ)^d`, for `h ≤ N`.
It is the ground energy of the projected model at `J = 0` plus `2 d h`. Mixed states give the same minimum. -/
def kineticMin (d : Dim) (L : ℕ) [NeZero L] (h : ℕ) : ℝ :=
  tJEnergy (torusGraph d.toNat L) 0 (torusSites d L - h) + 2 * d.toReal * h

/-- The limit `L → ∞`, `h / N → ρ` along the even tori `L = 2 n + 4`, as a filter on the pairs `(n, h)`. For `ρ < 1` one
has `h ≤ N` eventually. The filter is nontrivial for `ρ ≥ 0` and trivial for `ρ < 0`. -/
def densityLimit (d : Dim) (ρ : ℝ) : Filter (ℕ × ℕ) :=
  (atTop ×ˢ ⊤) ⊓ comap (fun p : ℕ × ℕ => holeDensity d (2 * p.1 + 4) p.2) (𝓝 ρ)

/-- `e_∞(ρ)` for `0 < ρ < 1`: the lower limit, as `L → ∞` along the even tori `L ≥ 4` and `h / N → ρ`, of the smallest
value of `⟨K⟩ / N` over all states with `h` holes. -/
def eInfty (d : Dim) (ρ : ℝ) : ℝ :=
  liminf (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) (densityLimit d ρ)

/-- `ρ_* = (a d / (2 K_d))^{d/(d+2)}`, with the exchange density `a`. -/
def rhoStar (d : Dim) : ℝ :=
  (exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat)) ^ (d.toReal / (d.toReal + 2))

/-- `κ_d = (1 + 2/d) K_d ρ_*^{2/d}`. -/
def kappa (d : Dim) : ℝ := (1 + 2 / d.toReal) * weylK d.toNat * rhoStar d ^ (2 / d.toReal)

/-- The doping energy of either model: `X_h = E_h - E_0 - h (U/2 - 2d)` or `Y_h = F_h - F_0 + 2 d h`. -/
def dopingEnergy (m : Model) (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) : ℝ :=
  match m with
  | .hubbard => torusX d L U h
  | .tJ => torusY d L U h

/-- Even tori with `L ≥ 4`, couplings `U > 0` and hole numbers `h ≤ N` along the limit `R → ∞`, `L / R → ∞`, `δ R^d → c`. -/
structure ScalingSequence (d : Dim) (c : ℝ) where
  L : ℕ → ℕ
  ne : ∀ n, NeZero (L n)
  even_size : ∀ n, IsEvenTorusSize (L n)
  U : ℕ → ℝ
  U_pos : ∀ n, 0 < U n
  h : ℕ → ℕ
  h_le : ∀ n, h n ≤ torusSites d (L n)
  R_tendsto : Tendsto (fun n => polaronR d (U n)) atTop atTop
  LR_tendsto : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop
  density_tendsto : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)

/-- `R² Z_h / h` along the sequence, for `Z = X` or `Z = Y` and `h ≥ 1`. If `c > 0`, then `h ≥ 1` for all large `n`. -/
def ScalingSequence.scaledEnergy {d : Dim} {c : ℝ} (S : ScalingSequence d c) (m : Model) (n : ℕ) : ℝ :=
  haveI := S.ne n
  polaronR d (S.U n) ^ 2 * dopingEnergy m d (S.L n) (S.U n) (S.h n) / S.h n

end DopingPart

end HubbardDoping

namespace HubbardTexture

/-! ## Fourier transforms on `ℝ^d` and `ℤ^d`, and frames (Section 5) -/

section PairPart

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

/-- Momentum space `ℝ^d`, or position space `ℝ^d`. -/
abbrev Mom (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section Kernels

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- `Re tr Γ(p, p') M̂(p' - p)` for a function `M̂` of the momentum with values in the matrices, where
`Γ(p, p') = ∑_j ψ̂_j(p) ψ̂_j(p')^*`. The arguments are `Ph = M̂` and the Fourier transforms `ψ = (ψ̂_j)`. In `pairSN`
it is used for `M̂ = 𝔫̂`. -/
def pairX {m n : ℕ} (Ph : M → Matrix (Fin m) (Fin m) ℂ) (ψ : Fin n → M → Fin m → ℂ) (p p' : M) : ℝ :=
  (∑ j, star (ψ j p') ⬝ᵥ Ph (p' - p) *ᵥ ψ j p).re

/-- `tr |M̂(k)|²`, the sum of the squares of the entries. In Theorem 5.3 it is `tr |𝔫̂(K)|²`. -/
def pairZsq {m : ℕ} (Ph : M → Matrix (Fin m) (Fin m) ℂ) (k : M) : ℝ := ∑ a, ∑ b, ‖Ph k a b‖ ^ 2

end Kernels

section Frames

variable {d m n : ℕ}

/-- `P(x)` is an orthogonal projection of `ℂ^m`. -/
def IsProj (A : Matrix (Fin m) (Fin m) ℂ) : Prop := Aᴴ = A ∧ A * A = A

/-- `f̂(p) = ∫ e^{-i p·x} f(x) dx`, for integrable `f`. In Theorem 5.3 it is used for functions that vanish almost
everywhere outside of a set of finite volume, and these are integrable. -/
def hatC (f : Mom d → ℂ) (p : Mom d) : ℂ := ∫ x, Complex.exp (-(Complex.I * (⟪p, x⟫_ℝ : ℂ))) * f x

/-- The Fourier transform `P̂(k)` of a function with values in the matrices, entry by entry. -/
def hatMat (P : Mom d → Matrix (Fin m) (Fin m) ℂ) (k : Mom d) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => hatC (fun x => P x a b) k

/-- The Fourier transform of a function with values in `ℂ^m`. -/
def hatVec (ψ : Mom d → Fin m → ℂ) (p : Mom d) (a : Fin m) : ℂ := hatC (fun x => ψ x a) p

/-- `ψ̂` decreases faster than every power, for integrable `ψ`. -/
def RapidDecay (ψ : Mom d → Fin m → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ p a, (1 + ‖p‖) ^ k * ‖hatVec ψ p a‖ ≤ C

/-- An orthonormal basis `ψ_1, …, ψ_n` of the range of a projection `Γ ≤ P` of finite rank on `L²(ℝ^d; ℂ^m)`, with
rapidly decreasing Fourier transforms (for integrable `ψ_j`, as in Theorem 5.3). -/
structure IsFrame (P : Mom d → Matrix (Fin m) (Fin m) ℂ) (ψ : Fin n → Mom d → Fin m → ℂ) : Prop where
  measurable : ∀ j, Measurable (ψ j)
  square_integrable : ∀ j a, Integrable (fun x => ‖ψ j x a‖ ^ 2)
  orthonormal : ∀ i j, ∫ x, star (ψ i x) ⬝ᵥ ψ j x = if i = j then 1 else 0
  carried : ∀ j, ∀ᵐ x, P x *ᵥ ψ j x = ψ j x
  decay : ∀ j, RapidDecay (ψ j)

/-- Momentum space of `ℤ^d`: the point `t` of the torus `(ℝ/ℤ)^d` stands for the momentum `p = 2π t`, and the invariant
probability measure for `dp / (2π)^d`. -/
abbrev TorMom (d : ℕ) : Type := UnitAddTorus (Fin d)

/-- `f̂(p) = ∑_x e^{-i p·x} f(x)`, for summable `f`. In Theorem 5.3 it is used for functions that vanish outside of a
finite set. -/
def latHat (f : (Fin d → ℤ) → ℂ) (p : TorMom d) : ℂ := ∑' x, UnitAddTorus.mFourier (-x) p * f x

/-- The Fourier transform `P̂(k)` of a function with values in the matrices, entry by entry. -/
def latHatMat (P : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (k : TorMom d) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => latHat (fun x => P x a b) k

/-- The Fourier transform of a function with values in `ℂ^m`. -/
def latHatVec (ψ : (Fin d → ℤ) → Fin m → ℂ) (p : TorMom d) (a : Fin m) : ℂ := latHat (fun x => ψ x a) p

/-- An orthonormal basis `ψ_1, …, ψ_n` of the range of a projection `Γ ≤ P` of finite rank on `ℓ²(ℤ^d; ℂ^m)`. -/
structure IsLatFrame (P : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (ψ : Fin n → (Fin d → ℤ) → Fin m → ℂ) : Prop where
  square_summable : ∀ j a, Summable fun x => ‖ψ j x a‖ ^ 2
  orthonormal : ∀ i j, ∑' x, star (ψ i x) ⬝ᵥ ψ j x = if i = j then 1 else 0
  carried : ∀ j x, P x *ᵥ ψ j x = ψ j x

end Frames

end PairPart

/-! ## Textures (Section 1.4) -/

section TexturePart

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

variable {d m : ℕ}

/-- The partial derivative `∂_a g`, where `g` is differentiable. -/
def partialD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Fin d) (g : Mom d → E) (x : Mom d) : E :=
  fderiv ℝ g x (EuclideanSpace.single a 1)

/-- `χ : Ω → ℂ^m` is smooth with `|χ(x)| = 1`. Values outside of the open set `Ω` play no role. -/
def IsTexture (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m)) : Prop :=
  ContDiffOn ℝ ∞ χ Ω ∧ ∀ x ∈ Ω, ‖χ x‖ = 1

/-- `i A_a = ⟨χ, ∂_a χ⟩` with the Berry connection `A = -i ⟨χ, ∇χ⟩`. -/
def berry (χ : Mom d → EuclideanSpace ℂ (Fin m)) (a : Fin d) (x : Mom d) : ℂ := ⟪χ x, partialD a χ x⟫_ℂ

/-- `W = |∇χ|² - |⟨χ, ∇χ⟩|²`. -/
def texW (χ : Mom d → EuclideanSpace ℂ (Fin m)) (x : Mom d) : ℝ :=
  ∑ a, (‖partialD a χ x‖ ^ 2 - ‖berry χ a x‖ ^ 2)

/-- The test functions `C_c^∞(Ω)`. -/
def testSpace (Ω : Set (Mom d)) : Submodule ℂ (Mom d → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add _ _).trans (Set.union_subset hf.2.2 hg.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' c f hf := ⟨contDiff_const.smul hf.1, hf.2.1.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c f)).trans hf.2.2⟩

/-- The quadratic form `∫_Ω |(∇ + iA) f|² + α W |f|²` of the operator `-(∇ + iA)² + α W`, for `f ∈ C_c^∞(Ω)`. -/
def texForm (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m)) (α : ℝ) (f : Mom d → ℂ) : ℝ :=
  ∫ x in Ω, ((∑ a, ‖partialD a f x + berry χ a x * f x‖ ^ 2) + α * texW χ x * ‖f x‖ ^ 2)

/-- The value `λ_j`, `j ≥ 1`, that the variational principle gives for `-(∇ + iA)² + α W` in `Ω` with Dirichlet
conditions, for `α ≥ 0`, open `Ω` and a texture `χ`: the infimum over the `j`-dimensional spaces `V ⊂ C_c^∞(Ω)` of the
largest value of the form on the unit vectors of `V`. For `Ω = ∅` and `j ≥ 1` it is `∞`, because then there is no such
space. -/
def texLambda (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m)) (α : ℝ) (j : ℕ) : ℝ≥0∞ :=
  sInf {Λ : ℝ≥0∞ | ∃ V : Submodule ℂ (Mom d → ℂ), V ≤ testSpace Ω ∧ FiniteDimensional ℂ V ∧ Module.finrank ℂ V = j ∧
    ∀ f ∈ V, ENNReal.ofReal (texForm Ω χ α f) ≤ Λ * ENNReal.ofReal (∫ x, ‖f x‖ ^ 2)}

end TexturePart

end HubbardTexture

namespace HubbardPlane

export HubbardTexture (Mom)

/-! ## The pair function (Section 5) -/

section PairPart

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

section General

variable {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The negative part `e_-(p) = (w(p) - μ)_-` of `e(p) = w(p) - μ`. -/
def negE (w : M → ℝ) (μ : ℝ) (p : M) : ℝ := max 0 (μ - w p)

/-- `𝓕 = ½ (e_- + e'_-)` of equation (5.4), where `e = w(p) - μ` and `e' = w(p') - μ`. -/
def pairF (w : M → ℝ) (μ : ℝ) (p p' : M) : ℝ := (negE w μ p + negE w μ p') / 2

/-- `𝓑 = (θ / 8) w(p - p')` of equation (5.4). -/
def pairB (θ : ℝ) (w : M → ℝ) (p p' : M) : ℝ := θ / 8 * w (p - p')

/-- `𝓖 = ½ ‖Φ(p) - Φ(p')‖²` of equation (5.4). -/
def pairG (Φ : M → F) (p p' : M) : ℝ := ‖Φ p - Φ p'‖ ^ 2 / 2

/-- `𝓓 = ½ (|e| + |e'|) - ‖Φ(p)‖² - ‖Φ(p')‖² + ⟨Φ(p), Φ(p')⟩` of equation (5.4), where `e = w(p) - μ` and
`e' = w(p') - μ`. The inner product is real. (For a complex space it is the real part.) -/
def pairD (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ :=
  (|w p - μ| + |w p' - μ|) / 2 - ‖Φ p‖ ^ 2 - ‖Φ p'‖ ^ 2 + inner ℝ (Φ p) (Φ p')

/-- `β = 𝓕 / 2 - (2 𝓕 + 2 𝓑 - 𝓖)² / (8 𝓓)` of equation (5.5) as a real number, for `𝓓 ≠ 0`. (For `𝓓 = 0` Lean's
division by zero drops the last term. In Theorem 5.3 and Proposition 5.6 this occurs only on sets of measure zero.) -/
def pairBeta (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ :=
  pairF w μ p p' / 2 - (2 * pairF w μ p p' + 2 * pairB θ w p p' - pairG Φ p p') ^ 2 / (8 * pairD w μ Φ p p')

end General

/-! ### The form with time reversal, and the pair function as an integral -/

section Time

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- The time reversal `Θ v = i σ_y v̄` on `ℂ²`, an antiunitary map (Section 5.2). -/
def trev (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![conj (v 1), -conj (v 0)]

/-- The Fourier transform of `Θ ψ` in terms of `ψ̂`: `(Θ ψ)^(p) = Θ (ψ̂(-p))`. -/
def trevHat (ψ : M → Fin 2 → ℂ) (p : M) : Fin 2 → ℂ := trev (ψ (-p))

/-- `𝔫(x) = 2 P(x) - tr P(x)`. For a projection `P(x)` of rank one this is `2 P(x) - 1 = 𝐧(x)·σ`, and for `P(x) = 0`
it is zero. -/
def signN (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • P - P.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- `S · 𝔫 (p, p') = Re tr S(p, p') 𝔫̂(p' - p)` with `S = Γ - Θ Γ Θ⁻¹` of equation (5.2). The arguments are `Nh = 𝔫̂`
and the Fourier transforms `ψ = (ψ̂_j)` of an orthonormal basis of the range of `Γ`. -/
def pairSN {n : ℕ} (Nh : M → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → M → Fin 2 → ℂ) (p p' : M) : ℝ :=
  HubbardTexture.pairX Nh ψ p p' - HubbardTexture.pairX Nh (fun j => trevHat (ψ j)) p p'

/-- The form of equation (5.3): `𝒬_θ(Γ) = Tr w Γ - (θ / 8) ∬ w(p - p') S · 𝔫 dp dp'`, for integrable integrands. In
Theorem 5.3 both are integrable. -/
def timeQ {n : ℕ} (ν : Measure M) (θ : ℝ) (w : M → ℝ) (Nh : M → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → M → Fin 2 → ℂ) : ℝ :=
  ∫ p, w p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν - θ / 8 * ∫ z : M × M, w (z.1 - z.2) * pairSN Nh ψ z.1 z.2 ∂ν.prod ν

/-- The integral of a measurable function with values in `[-∞, ∞]`: the integral of its positive part minus that of
its negative part. In Theorem 5.3 the first one is finite, so that no difference `∞ - ∞` occurs. -/
def eintegral {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ a, (f a).toENNReal ∂ν : ℝ≥0∞) : EReal) - ((∫⁻ a, (-f a).toENNReal ∂ν : ℝ≥0∞) : EReal)

/-- The pair function `Ξ(K) = ∫ β(p, p + K) dp` of equation (5.5). For `K ≠ 0`, if `e_-` is integrable and `𝓓 > 0`
almost everywhere, as in Theorem 5.3, then `β ≤ 𝓕 / 2` almost everywhere, and the value lies in `[-∞, ∞)`. -/
def pairJ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ν : Measure M) (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F)
    (K : M) : EReal :=
  eintegral ν fun p => (pairBeta θ w μ Φ p (p + K) : EReal)

end Time

/-- The identities of equation (5.1) for a map `q` on a momentum space `M`: `q(0) = 0` and
`‖q(p) - q(p')‖² = w(p - p')`. So `w(p) = ‖q(p)‖²`. -/
def IsMomentumMap {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F] (q : M → F) (w : M → ℝ) : Prop :=
  q 0 = 0 ∧ ∀ p p', ‖q p - q p'‖ ^ 2 = w (p - p')

/-! ### The choice in two dimensions (Section 5.5) -/

/-- The measure `dp / (2π)^d` on `ℝ^d`. -/
def momMeasure (d : ℕ) : Measure (Mom d) := ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ • volume

/-- `θ = 0.534`, the value of Section 5.5. -/
def theta0 : ℝ := 0.534

open Classical in
/-- `Φ₀(p) = 0` for `|p| ≤ 1` and `Φ₀(p) = (θ / 2)^{1/2} p (1 - |p|⁻⁴)` for `|p| ≥ 1`, equation (5.6), `θ ≥ 0`. -/
def Phi0 (θ : ℝ) (p : Mom 2) : Mom 2 := if 1 ≤ ‖p‖ then (Real.sqrt (θ / 2) * (1 - 1 / ‖p‖ ^ 4)) • p else 0

/-- The weight `w(p) = |p|²`. -/
def wSq {d : ℕ} (p : Mom d) : ℝ := ‖p‖ ^ 2

/-- The integrand `β₀(p, p + K)` of `Ξ₀(K)`: the function `β` for `w(p) = |p|²`, `μ = 1` and `Φ = Φ₀`. -/
def beta0 (θ : ℝ) (K p : Mom 2) : ℝ := pairBeta θ wSq 1 (Phi0 θ) p (p + K)

/-- `Ξ₀(K) = ∫ β₀(p, p + K) dp` with `dp / (2π)²`. For `θ = 0.534` the integral converges for every `K ≠ 0`
(Proposition 5.6). -/
def J0 (θ : ℝ) (K : Mom 2) : ℝ := ∫ p, beta0 θ K p ∂momMeasure 2

/-- `Ξ̄(K) = 8 Ξ₀(K) / (ρ₀ |K|²)` for `K ≠ 0`, with the density `ρ₀ = 1 / (4π)` of the filled disk. -/
def Hfun (θ : ℝ) (K : Mom 2) : ℝ := 8 * J0 θ K / (1 / (4 * Real.pi) * ‖K‖ ^ 2)

end PairPart

/-! ## Holes in the plane: Theorem 1.1 and Theorem 2.1 -/

section StatesPart

open Filter HubbardCoexistence HubbardDoping
open scoped InnerProductSpace

/-- `L_{1,2} = 1 / (8π)`. -/
def L12 : ℝ := 1 / (8 * Real.pi)

/-- For `0 < ρ < 1`: the upper limit, as `L → ∞` along the even tori `L ≥ 4` and `h / N → ρ`, of the smallest value of
`⟨K⟩ / N`, `K = Π V_hop Π + 2 d h`, over all states with `h` holes. -/
def eInftySup (d : Dim) (ρ : ℝ) : ℝ :=
  limsup (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) (densityLimit d ρ)

/-- The constant `2π`. To leading order at low density `ρ`, free spinless fermions in the plane have the kinetic
energy `2π ρ²` per site. -/
def K2 : ℝ := 2 * Real.pi

/-- The kinetic energy of `h` holes, `K = Π V_hop Π + 4 h`, on the torus `(ℤ/Lℤ)²`. It is measured from the bottom of
the band: 4 is added for each hole. -/
def kineticOp (L : ℕ) [NeZero L] (h : ℕ) : Module.End ℂ (Fock (Site 2 L × Fin 2)) :=
  projectionOp (Site 2 L) * hoppingOp (torusGraph 2 L) * projectionOp (Site 2 L) + ((4 * h : ℝ) : ℂ) • 1

/-- The projection `p_x` onto the event that there is a hole at `x`: no electron with either spin. -/
def holeOp {L : ℕ} [NeZero L] (x : Site 2 L) : Module.End ℂ (Fock (Site 2 L × Fin 2)) :=
  (1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) * (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- States, pure or mixed, with `h` holes and no doubly occupied site, for `h ≤ N`: positive operators of trace one
that are carried by this subspace. -/
def IsHoleState (L : ℕ) [NeZero L] (h : ℕ) (ρ : Module.End ℂ (Fock (Site 2 L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site 2 L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site 2 L) ⊓ electronSector (Site 2 L × Fin 2) (torusSites .d2 L - h)

end StatesPart

/-! ## The compared theorems -/

section Theorems

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open HubbardTexture (IsTexture texLambda IsProj hatMat hatVec IsFrame TorMom latHatMat latHatVec IsLatFrame pairZsq)
open scoped ENNReal Matrix InnerProductSpace

/-- **Theorem 1.1.** For `d = 2`, `lim_{ρ → 0} ρ⁻² e_∞(ρ) = 2π`, where `ρ > 0`. Here `e_∞(ρ)` is the lower limit,
along even tori with `L ≥ 4`, `L → ∞` and `h / N → ρ`, of the smallest value of `⟨K⟩ / N` over all states with `h`
holes and no doubly occupied site, and `K = Π V_hop Π + 4 h`, so that 4 is added to the hopping energy for each hole.
The same is true with the upper limit in the definition of `e_∞`; the paper does not state this second part. -/
theorem theorem_1_1 :
    Tendsto (fun ρ : ℝ => eInfty .d2 ρ / ρ ^ 2) (𝓝[>] 0) (𝓝 K2) ∧
      Tendsto (fun ρ : ℝ => eInftySup .d2 ρ / ρ ^ 2) (𝓝[>] 0) (𝓝 K2) := by
  sorry

/-- **Theorem 1.2**, energies: if `0 < c < ρ_*`, then `R² X_h / h → κ_2` and `R² Y_h / h → κ_2` along even tori with
`L ≥ 4`, `U > 0` and `h ≤ N`, in the limit `R → ∞`, `L / R → ∞`, `(h / N) R² → c`. Here
`X_h = E_h - E_0 - h (U/2 - 4)` and `Y_h = F_h - F_0 + 4 h`, so that 4 is added to the hopping energy for each hole,
and `R = (4 / U)^{-1/4}`. -/
theorem theorem_1_2_energy (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (S : ScalingSequence .d2 c) :
    Tendsto (S.scaledEnergy m) atTop (𝓝 (kappa .d2)) := by
  sorry

/-- **Theorem 1.2**, states: let `0 < c < ρ_*`, and take ground states, pure or mixed, of either Hamiltonian on even
tori with `L ≥ 4`, `U > 0` and `h ≤ N`, along `R → ∞`, `L / R → ∞`, `(h / N) R² → c`. Every translation-averaged local
spin limit of them is `(c / ρ_*) ω_sat + (1 - c / ρ_*) ω_AF`, with a translation invariant saturated state `ω_sat` and
an antiferromagnetic energy minimizer `ω_AF`, which may depend on the limit. -/
theorem theorem_1_2_states (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (S : GroundSequence .d2 m)
    (ω : LocalFamily 2) (hR : Tendsto (fun n => polaronR .d2 (S.U n)) atTop atTop)
    (hLR : Tendsto (fun n => (S.L n : ℝ) / polaronR .d2 (S.U n)) atTop atTop)
    (hdens : Tendsto (fun n => holeDensity .d2 (S.L n) (S.h n) * polaronR .d2 (S.U n) ^ 2) atTop (𝓝 c))
    (hω : LocalTendsto S.family ω) : IsCoexistenceMixture .d2 (c / rhoStar .d2) ω := by
  sorry

/-- **After Theorem 1.2**, energies: the thermodynamic limit first. Let `L → ∞` along even tori with `L ≥ 4` and
`h / N → δ_k` at fixed `0 < δ_k < 1` and `U_k > 0`, and then `R_k → ∞` with `δ_k R_k² → c`, where `0 < c < ρ_*`. For
every `ε > 0` and all large `k`, `R_k² X_h / h` and `R_k² Y_h / h` are within `ε` of `κ_2` eventually in the first
limit. Here `X_h = E_h - E_0 - h (U_k/2 - 4)` and `Y_h = F_h - F_0 + 4 h`. It is not claimed that the inner limit
exists. -/
theorem theorem_1_2_energy_iterated (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (δ U : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k ∧ δ k < 1) (hU : ∀ k, 0 < U k) (hR : Tendsto (fun k => polaronR .d2 (U k)) atTop atTop)
    (hdens : Tendsto (fun k => δ k * polaronR .d2 (U k) ^ 2) atTop (𝓝 c)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ p : ℕ × ℕ in densityLimit .d2 (δ k),
      |polaronR .d2 (U k) ^ 2 * dopingEnergy m .d2 (2 * p.1 + 4) (U k) p.2 / p.2 - kappa .d2| ≤ ε := by
  sorry

/-- **After Theorem 1.2**, states: the thermodynamic limit first. Here `ω_k` is a translation-averaged local spin
limit of ground states, pure or mixed, of either Hamiltonian for `L → ∞` along even tori with `L ≥ 4` and
`h / N → δ_k`, at fixed `δ_k > 0` and `U_k > 0`. If then `R_k → ∞`, `δ_k R_k² → c` with `0 < c < ρ_*`, and `ω_k → ω'`
locally, `ω'` is the mixture of Theorem 1.2 with the weight `c / ρ_*` of the saturated state. -/
theorem theorem_1_2_states_iterated (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (δ U : ℕ → ℝ)
    (ω : ℕ → LocalFamily 2) (ω' : LocalFamily 2)
    (hk : ∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit .d2 m (δ k) (U k) (ω k))
    (hR : Tendsto (fun k => polaronR .d2 (U k)) atTop atTop)
    (hdens : Tendsto (fun k => δ k * polaronR .d2 (U k) ^ 2) atTop (𝓝 c)) (hω : LocalTendsto ω ω') :
    IsCoexistenceMixture .d2 (c / rhoStar .d2) ω' := by
  sorry

/-- **Theorem 1.3.** For `α ≥ 0.466`, every open `Ω ⊂ ℝ²` of finite area, every smooth `χ : Ω → ℂ²` with `|χ| = 1`,
and every `μ > 0`, `∑_j (μ - λ_j)_+ ≤ L_{1,2} μ² |Ω|` with `L_{1,2} = 1 / (8π)`. The `λ_j` are the values of the
variational principle for `-(∇ + iA)² + α W` in `Ω` with Dirichlet conditions. (The subtraction in `[0, ∞]` gives the
positive part.) -/
theorem theorem_1_3 (α : ℝ) (hα : 0.466 ≤ α) (Ω : Set (Mom 2)) (hΩ : IsOpen Ω) (hvol : volume Ω < ⊤)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ) (μ : ℝ) (hμ : 0 < μ) :
    ∑' j : ℕ, (ENNReal.ofReal μ - texLambda Ω χ α (j + 1)) ≤ ENNReal.ofReal (L12 * μ ^ 2 * (volume Ω).toReal) := by
  sorry

/-- **Theorem 2.1.** For all `M₀ ≥ 1` and `0 < ζ < 1` there are `ε₀, C₁, Q₀ > 0` such that for all `0 < ε ≤ ε₀`, even
`L ≥ 4` with `L ≥ C₁ / ε`, `0 < μ ≤ M₀ ε²` and every set `Ω` of sites, every state, pure or mixed, with `1 ≤ h ≤ N`
holes and no doubly occupied site satisfies `⟨K⟩ + Q₀ ε² ∑_{x ∉ Ω} ⟨p_x⟩ ≥ (μ - ζ ε²) h - (1 + ζ) L_{1,2} μ² |Ω|`.
Here `K = Π V_hop Π + 4 h`, so that 4 is added to the hopping energy for each hole, and `L_{1,2} = 1 / (8π)`. -/
theorem theorem_2_1 (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧ ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ : ℝ) (Ω : Finset (Site 2 L)) (h : ℕ)
      (ρ : Module.End ℂ (Fock (Site 2 L × Fin 2))), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → μ ≤ M₀ * ε ^ 2 →
      IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites .d2 L → IsHoleState L h ρ →
      (μ - ζ * ε ^ 2) * h - (1 + ζ) * L12 * μ ^ 2 * Ω.card ≤
        stateExpect (kineticOp L h) ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (holeOp x) ρ := by
  sorry

section Pairs

variable {d n : ℕ} {G : Type*} [NormedAddCommGroup G] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- **Theorem 5.3**, for `X = ℝ^d` with `d ≥ 1`. Here `q` is a continuous map to a normed group with the identities
(5.1) for `w`, and `w(p) ≤ C (1 + |p|²)`. The matrices `P(x)` are orthogonal projections in `ℂ²` of rank at most one,
measurable in `x`, with `|Ω| = ∫ tr P(x) dx < ∞`, where `Ω` is the set with `P(x) ≠ 0`, and `ψ_1, …, ψ_n` is an
orthonormal basis of the range of the projection `Γ ≤ P`, with rapidly decreasing Fourier transforms. Further, `Φ` is
a measurable map to a separable real Hilbert space with `‖Φ(p)‖ ≤ C (1 + |p|)`, `0 ≤ θ < 1`, `μ > 0`, `e_-` is
integrable, and for every `K ≠ 0` one has `𝓓(p, p + K) > 0` for almost every `p`. In the second part `Ξ(K) ≥ 0` is
asked for almost every `K` only. -/
theorem theorem_5_3_continuum (hd : 0 < d) (q : Mom d → G) (w : Mom d → ℝ) (hq : Continuous q) (hqw : IsMomentumMap q w)
    (hw1 : ∃ C, ∀ p, w p ≤ C * (1 + ‖p‖ ^ 2)) (P : Mom d → Matrix (Fin 2) (Fin 2) ℂ) (hP : Measurable P)
    (hproj : ∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1) (htr : Integrable fun x => (P x).trace.re) (ψ : Fin n → Mom d → Fin 2 → ℂ)
    (hψ : IsFrame P ψ) (Φ : Mom d → F) (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C * (1 + ‖p‖))
    (θ μ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 < μ) (hint : Integrable (negE w μ) (momMeasure d))
    (hD : ∀ K, K ≠ 0 → ∀ᵐ p ∂momMeasure d, 0 < pairD w μ Φ p (p + K)) :
    eintegral (momMeasure d) (fun K => (pairZsq (hatMat fun x => signN (P x)) K : EReal) * pairJ (momMeasure d) θ w μ Φ K) ≤
      ((timeQ (momMeasure d) θ w (hatMat fun x => signN (P x)) (fun j => hatVec (ψ j)) - μ * n +
        (∫ x, (P x).trace.re) * ∫ p, negE w μ p ∂momMeasure d : ℝ) : EReal) ∧
    ((∀ᵐ K ∂momMeasure d, 0 ≤ pairJ (momMeasure d) θ w μ Φ K) →
      -((∫ x, (P x).trace.re) * ∫ p, negE w μ p ∂momMeasure d) ≤
        timeQ (momMeasure d) θ w (hatMat fun x => signN (P x)) (fun j => hatVec (ψ j)) - μ * n) := by
  sorry

/-- **Theorem 5.3**, for `X = ℤ^d` with `d ≥ 1`, with sums over `x` and the torus of momenta with its probability
measure. Here `q` is a continuous map to a normed group with the identities (5.1) for `w`. The matrices `P(x)` are
orthogonal projections in `ℂ²` of rank at most one with `|Ω| = ∑_x tr P(x) < ∞`, where `Ω` is the set with `P(x) ≠ 0`,
and `ψ_1, …, ψ_n` is an orthonormal basis in `ℓ²` of the range of the projection `Γ ≤ P`. Further, `Φ` is a bounded
measurable map to a separable real Hilbert space, `0 ≤ θ < 1`, `μ > 0`, and for every `K ≠ 0` one has
`𝓓(p, p + K) > 0` for almost every `p`. In the second part `Ξ(K) ≥ 0` is asked for almost every `K` only. -/
theorem theorem_5_3_lattice (hd : 0 < d) (q : TorMom d → G) (w : TorMom d → ℝ) (hq : Continuous q) (hqw : IsMomentumMap q w)
    (P : (Fin d → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) (hproj : ∀ x, IsProj (P x) ∧ (P x).trace.re ≤ 1)
    (htr : Summable fun x => (P x).trace.re) (ψ : Fin n → (Fin d → ℤ) → Fin 2 → ℂ) (hψ : IsLatFrame P ψ) (Φ : TorMom d → F)
    (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ≤ C) (θ μ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hD : ∀ K, K ≠ 0 → ∀ᵐ p, 0 < pairD w μ Φ p (p + K)) :
    eintegral volume (fun K => (pairZsq (latHatMat fun x => signN (P x)) K : EReal) * pairJ volume θ w μ Φ K) ≤
      ((timeQ volume θ w (latHatMat fun x => signN (P x)) (fun j => latHatVec (ψ j)) - μ * n +
        (∑' x, (P x).trace.re) * ∫ p, negE w μ p : ℝ) : EReal) ∧
    ((∀ᵐ K, 0 ≤ pairJ volume θ w μ Φ K) →
      -((∑' x, (P x).trace.re) * ∫ p, negE w μ p) ≤
        timeQ volume θ w (latHatMat fun x => signN (P x)) (fun j => latHatVec (ψ j)) - μ * n) := by
  sorry

end Pairs

/-- **Proposition 5.6.** `Ξ̄(K) ≥ 0.025 min(1, 4 |K|⁻²)` for all `K ≠ 0` in `ℝ²`, where `Ξ̄(K) = 8 Ξ₀(K) / (ρ₀ |K|²)`
and `Ξ₀` is the pair function for `θ = 0.534`, `w(p) = |p|²`, `μ = 1` and the map `Φ₀` of equation (5.6). The first
part says that the integral over `p` that defines `Ξ₀(K)` converges absolutely. -/
theorem prop_5_6 : ∀ K : Mom 2, K ≠ 0 → Integrable (beta0 theta0 K) (momMeasure 2) ∧ 0.025 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta0 K := by
  sorry

end Theorems

end HubbardPlane

/-! ## Supporting facts that are not printed in the paper, for `d = 2` and `d = 3` -/

namespace HubbardDoping

open Filter Topology HubbardCoexistence

/-- For all small densities `ρ > 0` the filter `L → ∞`, `h / N → ρ` is nontrivial, and along it the quantity
`min ⟨K⟩ / N`, whose lower limit is `e_∞(ρ)`, is bounded from above and from below. Convergence is not claimed. -/
theorem eInfty_genuine (d : Dim) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (densityLimit d ρ).NeBot ∧
      IsBoundedUnder (· ≤ ·) (densityLimit d ρ)
        (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) ∧
      IsBoundedUnder (· ≥ ·) (densityLimit d ρ)
        (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) := by
  sorry

/-- For every `c > 0` there are even tori, couplings `U > 0` and hole numbers `h ≤ N` with `R → ∞`, `L / R → ∞` and
`δ R^d → c`, as in Theorem 1.2. -/
theorem scalingSequence_exists (d : Dim) (c : ℝ) (hc : 0 < c) : Nonempty (ScalingSequence d c) := by
  sorry

/-- `-F_0 / J` is the largest expectation of the exchange sum, on every even torus with `L ≥ 4` and for `U > 0`. So the
exchange density `a` is the limit of `-F_0 / (J N)`. -/
theorem section_1_3_undoped_energy (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (hU : 0 < U) :
    torusF d L U 0 = -(exchangeJ U * undopedMax (torusGraph d.toNat L)) := by
  sorry

/-- The exchange density `a` is the largest singlet density `∑_j ⟨P_{0,e_j}⟩` of translation invariant spin states on `ℤ^d`,
and it is attained. So the antiferromagnetic energy minimizers are the states of minimal Heisenberg energy density. -/
theorem section_1_3_minimal_energy (d : Dim) :
    (∀ ω : LocalFamily d.toNat, IsSpinState ω → IsTranslationInvariant ω →
      ∑ j, bondSinglet ω j ≤ exchangeDensity d.toNat) ∧
    ∃ ω : LocalFamily d.toNat, IsSpinState ω ∧ IsAFMinimizer ω := by
  sorry

end HubbardDoping

namespace HubbardCoexistence

open Filter

/-- The exchange density `a = lim A(Λ) / N` of the undoped model: the limit along even tori exists and is positive. -/
theorem section_1_1_exchange_density (d : Dim) :
    Tendsto (fun n : ℕ => undopedMax (torusGraph d.toNat (2 * n + 4)) /
      ((2 * n + 4 : ℕ) : ℝ) ^ d.toNat) atTop (nhds (exchangeDensity d.toNat)) ∧
      0 < exchangeDensity d.toNat := by
  sorry

/-- For both models and every scaled density `c > 0` there are ground states along a joint limit with a
translation-averaged local spin limit. -/
theorem joint_limits_exist (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) :
    ∃ (S : GroundSequence d m) (ω : LocalFamily d.toNat),
      Tendsto (fun n => polaronR d (S.U n)) atTop atTop ∧
      Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop ∧
      Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop
        (nhds c) ∧
      LocalTendsto S.family ω := by
  sorry

/-- For both models and every scaled density `c > 0` there are limits of ground states with the thermodynamic limit
first: translation-averaged local spin limits `ω_k` at fixed `δ_k` and `U_k`, and then a limit `ω'` along `R_k → ∞`,
`δ_k R_k^d → c`. -/
theorem iterated_limits_exist (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) :
    ∃ (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat),
      (∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k)) ∧
      Tendsto (fun k => polaronR d (U k)) atTop atTop ∧
      Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (nhds c) ∧
      LocalTendsto ω ω' := by
  sorry

end HubbardCoexistence
