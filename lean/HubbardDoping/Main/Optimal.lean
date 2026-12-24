-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.PhasesUpper
public import HubbardCoexistence.Paper.Satisfiable
import HubbardCoexistence.Phys.TheoremTwo
import HubbardCoexistence.Phys.ExchangeDensity
import Mathlib

/-! # The optimal density of a polarized region, and the energy of the undoped state -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open HubbardCoexistence HubbardCoexistence.Phys
open HubbardDoping.Weyl (weylK)

/-- The weighted arithmetic and geometric means: `D + 2 ≤ D t^{2/D} + 2 / t`. -/
private lemma young_density (D t : ℝ) (hD : 0 < D) (ht : 0 < t) : D + 2 ≤ D * t ^ (2 / D) + 2 * t⁻¹ := by
  have hD2 : 0 < D + 2 := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := D / (D + 2)) (w₂ := 2 / (D + 2)) (p₁ := t ^ (2 / D))
    (p₂ := t⁻¹) (by positivity) (by positivity) (by positivity) (by positivity) (by field_simp)
  have e : (t ^ (2 / D)) ^ (D / (D + 2)) * t⁻¹ ^ (2 / (D + 2)) = 1 := by
    rw [← Real.rpow_mul ht.le, Real.inv_rpow ht.le, show 2 / D * (D / (D + 2)) = 2 / (D + 2) by field_simp]
    exact mul_inv_cancel₀ (by positivity)
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_right h hD2.le
  have e2 : (D / (D + 2) * t ^ (2 / D) + 2 / (D + 2) * t⁻¹) * (D + 2) = D * t ^ (2 / D) + 2 * t⁻¹ := by
    field_simp
  rw [e2, one_mul] at h2
  exact h2

theorem optimal_density (d : Dim) : 0 < rhoStar d ∧
    weylK d.toNat * rhoStar d ^ (2 / d.toReal) + exchangeDensity d.toNat / rhoStar d = kappa d ∧
    ∀ ρ : ℝ, 0 < ρ → kappa d ≤ weylK d.toNat * ρ ^ (2 / d.toReal) + exchangeDensity d.toNat / ρ := by
  have ha : 0 < exchangeDensity d.toNat := (section_1_1_exchange_density d).2
  have hr := (rhoStar_pos d ha).1
  have hD : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hk := PhasesAux.kappa_eq d ha
  refine ⟨hr, by rw [hk]; ring, fun ρ hρ => ?_⟩
  set A := weylK d.toNat * rhoStar d ^ (2 / d.toReal) with hA
  have h1 : kappa d = (1 + 2 / d.toReal) * A := by rw [kappa, hA]; ring
  have h2 : exchangeDensity d.toNat / rhoStar d = 2 / d.toReal * A := by linarith
  have hK := weylK_pos d.toNat (by cases d <;> decide)
  have hA0 : 0 < A := by positivity
  set t := ρ / rhoStar d with ht
  have ht0 : 0 < t := by positivity
  have e1 : weylK d.toNat * ρ ^ (2 / d.toReal) = A * t ^ (2 / d.toReal) := by
    rw [ht, Real.div_rpow hρ.le hr.le, hA]
    have : rhoStar d ^ (2 / d.toReal) ≠ 0 := by positivity
    field_simp
  have e2 : exchangeDensity d.toNat / ρ = 2 / d.toReal * A * t⁻¹ := by
    rw [← h2, ht]
    field_simp
  rw [e1, e2, h1]
  have h4 := mul_le_mul_of_nonneg_left (young_density d.toReal t hD ht0) (by positivity : 0 ≤ A / d.toReal)
  have e3 : A / d.toReal * (d.toReal + 2) = (1 + 2 / d.toReal) * A := by field_simp
  have e4 : A / d.toReal * (d.toReal * t ^ (2 / d.toReal) + 2 * t⁻¹) =
      A * t ^ (2 / d.toReal) + 2 / d.toReal * A * t⁻¹ := by field_simp
  rw [e3, e4] at h4
  exact h4

theorem undoped_energy (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (hU : 0 < U) :
    torusF d L U 0 = -(exchangeJ U * undopedMax (torusGraph d.toNat L)) := by
  have hJ : 0 < 4 / U := by positivity
  rw [torusF_eq d L hL U 0 (Nat.zero_le _), eTJ_zero _ _ hJ, undopedMax_eq _ (torus_bipartite d.toNat L hL.2), exchangeJ,
    ← neg_mul]
  rfl

end HubbardDoping
