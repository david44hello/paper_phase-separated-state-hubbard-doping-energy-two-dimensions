-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Optimal
public import HubbardDoping.Main.Minimal

/-! # The exchange density and the energy of the undoped state -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open HubbardCoexistence

/-- `-F_0 / J` is the largest expectation of the exchange sum, on every even torus with `L ≥ 4` and for `U > 0`. So the
exchange density `a` is the limit of `-F_0 / (J N)`. -/
theorem section_1_3_undoped_energy (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (hU : 0 < U) :
    torusF d L U 0 = -(exchangeJ U * undopedMax (torusGraph d.toNat L)) :=
  undoped_energy d L hL U hU

/-- The exchange density `a` is the largest singlet density `∑_j ⟨P_{0,e_j}⟩` of translation invariant spin states on `ℤ^d`,
and it is attained. So the antiferromagnetic energy minimizers are the states of minimal Heisenberg energy density. -/
theorem section_1_3_minimal_energy (d : Dim) :
    (∀ ω : LocalFamily d.toNat, IsSpinState ω → IsTranslationInvariant ω →
      ∑ j, bondSinglet ω j ≤ exchangeDensity d.toNat) ∧
    ∃ ω : LocalFamily d.toNat, IsSpinState ω ∧ IsAFMinimizer ω :=
  ⟨singlet_density_le d, exists_afMinimizer d⟩

end HubbardDoping
