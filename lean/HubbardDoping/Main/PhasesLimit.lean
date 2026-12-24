-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseLimit
public import HubbardCoexistence.Phys.LocalStates
public import HubbardCoexistence.Phys.ExchangeDensity
import Mathlib

/-! # Limits of splittings whose fractions are known up to small errors

The weight `p` of a mixture is determined by its singlet density `a (1 - p)`. So the bounds for `p` may be relaxed. -/

@[expose] public section

noncomputable section

namespace HubbardDoping.PhasesAux

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys
open scoped BigOperators

/-- A saturated state has no singlets. -/
lemma bondSinglet_saturated {d : ℕ} {ω : LocalFamily d} (hs : IsSpinState ω) (h : IsSaturated ω) (j : Fin d) :
    bondSinglet ω j = 0 := by
  rw [LocalStates.bondSinglet_eq]
  have e : ∑ σ, ω (unitBond j) (σ ∘ LocalStates.bondFlip j) σ = 1 := by
    rw [← (hs.1 (unitBond j)).2]
    exact Finset.sum_congr rfl fun σ _ => h _ _ _ _
  rw [e]
  simp

lemma bondSinglet_mixture {d : ℕ} {p : ℝ} {ω A B : LocalFamily d}
    (h : ∀ W, ω W = (p : ℂ) • A W + ((1 - p : ℝ) : ℂ) • B W) (j : Fin d) :
    bondSinglet ω j = p * bondSinglet A j + (1 - p) * bondSinglet B j := by
  rw [LocalStates.bondSinglet_eq, LocalStates.bondSinglet_eq, LocalStates.bondSinglet_eq]
  simp_rw [h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- The singlet density of a mixture. -/
lemma mixture_singlets {d : Dim} {p : ℝ} {ω : LocalFamily d.toNat} (h : IsCoexistenceMixture d p ω) :
    ∑ j, bondSinglet ω j = (1 - p) * exchangeDensity d.toNat := by
  obtain ⟨A, B, hA, -, -, hsat, hB, hmix⟩ := h
  simp_rw [bondSinglet_mixture hmix, bondSinglet_saturated hA hsat, mul_zero, zero_add]
  rw [← Finset.mul_sum, hB.2]

lemma mixture_unique {d : Dim} {p q : ℝ} {ω : LocalFamily d.toNat} (hp : IsCoexistenceMixture d p ω)
    (hq : IsCoexistenceMixture d q ω) : p = q := by
  have ha := (exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  have h := (mixture_singlets hp).symm.trans (mixture_singlets hq)
  have h2 := mul_right_cancel₀ ha.ne' h
  linarith

lemma isPhaseSplit_mono {d L : ℕ} [NeZero L] {l : ℕ} {η η' p : ℝ} (h : η ≤ η') {n : ℕ}
    {Ψ : Fin n → TJConf (Site d L) → ℂ} {low : Fin n → Finset (Fin d → Fin (L + 1))}
    (H : IsPhaseSplit d L l η p Ψ low) : IsPhaseSplit d L l η' p Ψ low := by
  have hm : η * (L : ℝ) ^ d ≤ η' * (L : ℝ) ^ d := by gcongr
  exact ⟨H.norm, H.vac.trans hm, H.frac, H.low_singlets.trans hm, H.high_singlets.trans hm⟩

/-- `mixture_of_splits` with bounds for the fraction that hold only up to the error `η`. -/
theorem mixture_of_splits_approx (d : Dim) (lo hi : ℝ) (h0 : 0 < lo) (h1 : hi < 1) (ω : LocalFamily d.toNat)
    (H : ∀ (η : ℝ) (T : Finset (Window d.toNat)), 0 < η →
      ∃ (L : ℕ) (_ : NeZero L) (l n : ℕ) (Ψ : Fin n → TJConf (Site d.toNat L) → ℂ)
        (low : Fin n → Finset (Fin d.toNat → Fin (L + 1))) (p : ℝ),
        1 / η ≤ l ∧ (l : ℝ) ≤ η * L ∧ lo - η ≤ p ∧ p ≤ hi + η ∧ IsPhaseSplit d.toNat L l η p Ψ low ∧
        ∀ W ∈ T, ∀ σ τ : W → Fin 2,
          ‖ω W σ τ - ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Ψ i) x W σ τ‖ ≤ η) :
    ∃ p : ℝ, lo ≤ p ∧ p ≤ hi ∧ IsCoexistenceMixture d p ω := by
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ lo / 2 → ε ≤ (1 - hi) / 2 →
      ∃ p : ℝ, lo - ε ≤ p ∧ p ≤ hi + ε ∧ IsCoexistenceMixture d p ω := by
    intro ε hε h2 h3
    refine mixture_of_splits d (lo - ε) (hi + ε) (by linarith) (by linarith) ω fun η T hη => ?_
    have hm : 0 < min η ε := lt_min hη hε
    obtain ⟨L, ne, l, n, Ψ, low, p, a1, a2, a3, a4, a5, a6⟩ := H (min η ε) T hm
    refine ⟨L, ne, l, n, Ψ, low, p, ?_, ?_, ?_, ?_, isPhaseSplit_mono (min_le_left _ _) a5, fun W hW σ τ =>
      (a6 W hW σ τ).trans (min_le_left _ _)⟩
    · exact (one_div_le_one_div_of_le hm (min_le_left _ _)).trans a1
    · refine a2.trans ?_
      gcongr
      exact min_le_left _ _
    · linarith [min_le_right η ε]
    · linarith [min_le_right η ε]
  have hε₀ : 0 < min (lo / 2) ((1 - hi) / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨p, -, -, hp⟩ := key _ hε₀ (min_le_left _ _) (min_le_right _ _)
  have hall : ∀ ε : ℝ, 0 < ε → lo - ε ≤ p ∧ p ≤ hi + ε := by
    intro ε hε
    obtain ⟨q, q1, q2, hq⟩ := key (min ε (min (lo / 2) ((1 - hi) / 2))) (lt_min hε hε₀)
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    rw [mixture_unique hq hp] at q1 q2
    have := min_le_left ε (min (lo / 2) ((1 - hi) / 2))
    exact ⟨by linarith, by linarith⟩
  exact ⟨p, le_of_forall_pos_sub_le fun ε hε => (hall ε hε).1, le_of_forall_pos_le_add fun ε hε => (hall ε hε).2, hp⟩

end HubbardDoping.PhasesAux
