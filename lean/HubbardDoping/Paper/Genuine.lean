-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Paper.Defs
public import HubbardCoexistence.Paper.Satisfiable
import HubbardDoping.Main.Infinite

/-! # The lower limit `e_∞(ρ)` and the sequences in the main theorems are genuine

These statements are not in the paper. They show that `e_∞(ρ)` is a lower limit of a bounded quantity along a nontrivial
filter, and that the sequences of Theorem 1.2 (i) exist. The existence of ground states along such sequences with a
local spin limit is `HubbardCoexistence.joint_limits_exist`. -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open Filter Topology HubbardCoexistence HubbardDoping.InfiniteVolume

/-- For all small densities `ρ > 0` the filter `L → ∞`, `h / N → ρ` is nontrivial, and along it the quantity
`min ⟨K⟩ / N`, whose lower limit is `e_∞(ρ)`, is bounded from above and from below. Convergence is not claimed. -/
theorem eInfty_genuine (d : Dim) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (densityLimit d ρ).NeBot ∧
      IsBoundedUnder (· ≤ ·) (densityLimit d ρ)
        (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) ∧
      IsBoundedUnder (· ≥ ·) (densityLimit d ρ)
        (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) := by
  obtain ⟨ρ₂, C₂, hρ₂, -, H2⟩ := kineticMin_upper d 1 one_pos
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min ρ₂ 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min hρ₂ one_pos))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ρ hρ hρ0
  replace hρ0 : 0 < ρ := hρ0
  have : Fact (0 ≤ ρ) := ⟨hρ0.le⟩
  have hadm := eventually_admissible d (C := C₂) hρ0 (hρ.trans_le (min_le_left _ _)) (hρ.trans_le (min_le_right _ _))
  have hpow : Tendsto (fun p : ℕ × ℕ => (Weyl.weylK d.toNat + 1) *
      holeDensity d (2 * p.1 + 4) p.2 ^ (1 + 2 / d.toReal))
      (densityLimit d ρ) (𝓝 ((Weyl.weylK d.toNat + 1) * ρ ^ (1 + 2 / d.toReal))) :=
    ((density_tendsto d ρ).rpow_const (Or.inl hρ0.ne')).const_mul _
  refine ⟨inferInstance, hpow.isBoundedUnder_le.mono_le ?_, ⟨0, eventually_map.2 ?_⟩⟩
  · filter_upwards [hadm] with p hp
    exact H2 _ _ (isEven_size _) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · filter_upwards [hadm] with p hp
    exact div_nonneg (le_kineticMin d _ (isEven_size _) _ hp.2.1 fun ψ _ _ => Phys.Crossover.kin_nonneg _ _ _)
      (Nat.cast_nonneg _)

/-- For every `c > 0` there are even tori, couplings `U > 0` and hole numbers `h ≤ N` with `R → ∞`, `L / R → ∞` and
`δ R^d → c`, as in Theorem 1.2. -/
theorem scalingSequence_exists (d : Dim) (c : ℝ) (hc : 0 < c) : Nonempty (ScalingSequence d c) := by
  obtain ⟨S, -, h1, h2, h3, -⟩ := joint_limits_exist d .tJ c hc
  exact ⟨⟨S.L, S.ne, S.even_size, S.U, S.U_pos, S.h, S.h_le, h1, h2, h3⟩⟩

end HubbardDoping
