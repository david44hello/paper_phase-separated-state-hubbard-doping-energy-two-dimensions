-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Infinite
public import HubbardCoexistence.Phys.PhaseSplit
import Mathlib

/-! # The sharp lower bound for the kinetic energy of the measured ensemble

First the inequality for a fixed chemical potential `m`, then the best choice of `m`. -/

@[expose] public section

noncomputable section

namespace HubbardDoping.PhasesAux

open HubbardCoexistence HubbardCoexistence.Phys HubbardDoping.Body
open HubbardDoping.Weyl (weylK)
open scoped BigOperators

lemma ltConst_pos (γ : ℝ) (d : ℕ) (hγ : 0 < γ + 1) : 0 < ltConst γ d := by
  unfold ltConst
  have h1 := Real.Gamma_pos_of_pos hγ
  have h2 : 0 < Real.Gamma (γ + 1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have := Real.pi_pos
  positivity

/-- The constant `R_d L_{1,d}`. -/
def potConst (d : ℕ) : ℝ := ltRatio d * ltConst 1 d

lemma potConst_pos (d : ℕ) : 0 < potConst d := by
  unfold potConst ltRatio
  have h1 := ltConst_pos 1 d (by norm_num)
  have h2 := ltConst_pos (3 / 2) d (by norm_num)
  positivity

/-- The potential that is lowered by the readings: its bound is at most linear in the deficit of the readings. -/
lemma potBound_le {D L : ℕ} [NeZero L] (hD : 1 ≤ D) {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (r : Site D L → ℝ)
    (hr : ∀ x, 0 ≤ r x) :
    potBound D L (μ / (D + 2)) (fun x => μ - (μ + μ / (D + 2)) / a * r x) ≤
      potConst D * μ ^ (1 + (D : ℝ) / 2) / a * ∑ x, max 0 (a - r x) := by
  have hL := ltConst_pos (3 / 2) D (by norm_num)
  have hs : 0 < μ / ((D : ℝ) + 2) := by positivity
  have hA : 0 < μ + μ / ((D : ℝ) + 2) := by positivity
  have he : (1 : ℝ) ≤ ((3 : ℝ) + D) / 2 := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have key : ∀ x, (max 0 (μ - (μ + μ / ((D : ℝ) + 2)) / a * r x + μ / ((D : ℝ) + 2))) ^ (((3 : ℝ) + D) / 2) ≤
      (μ + μ / ((D : ℝ) + 2)) ^ (((3 : ℝ) + D) / 2) * (max 0 (a - r x) / a) := by
    intro x
    have e1 : μ - (μ + μ / ((D : ℝ) + 2)) / a * r x + μ / ((D : ℝ) + 2) =
        (μ + μ / ((D : ℝ) + 2)) * ((a - r x) / a) := by field_simp; ring
    have e2 : max 0 ((μ + μ / ((D : ℝ) + 2)) * ((a - r x) / a)) =
        (μ + μ / ((D : ℝ) + 2)) * (max 0 (a - r x) / a) := by
      rcases le_total 0 (a - r x) with h | h
      · rw [max_eq_right h, max_eq_right (by positivity)]
      · rw [max_eq_left h, max_eq_left, zero_div, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hA.le (div_nonpos_of_nonpos_of_nonneg h ha.le)
    have h0 : 0 ≤ max 0 (a - r x) / a := by positivity
    have h1 : max 0 (a - r x) / a ≤ 1 := by
      rw [div_le_one ha]
      exact max_le ha.le (by linarith [hr x])
    rw [e1, e2, Real.mul_rpow hA.le h0]
    gcongr
    calc (max 0 (a - r x) / a) ^ (((3 : ℝ) + D) / 2) ≤ (max 0 (a - r x) / a) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' h0 h1 zero_le_one he
      _ = _ := Real.rpow_one _
  unfold potBound
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => key x) (by positivity)).trans (le_of_eq ?_)
  have hc := Trace.constant_potential D hD μ hμ
  unfold potConst
  rw [← hc, ← Finset.mul_sum, ← Finset.sum_div]
  ring

lemma scaled_rpow {D : ℕ} {m R J : ℝ} (hm : 0 < m) (hR : 0 < R) (hJR : J * (R ^ D * R ^ 2) = 1) :
    (m / R ^ 2) ^ (1 + (D : ℝ) / 2) = m ^ (1 + (D : ℝ) / 2) * J := by
  have e : (R ^ 2) ^ (1 + (D : ℝ) / 2) = R ^ D * R ^ 2 := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, Real.rpow_natCast R 2, ← pow_add, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [Real.div_rpow hm.le (by positivity), e, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hJR]

/-- **The kinetic energy for a fixed `m`.** Here `μ = m R⁻²`, and `hkin` is Proposition 7.1 for this `μ`. -/
theorem kinetic_fixed_m {D L l n : ℕ} [NeZero L] (hD : 1 ≤ D) {J R a m ζ η p h N : ℝ} (hR : 0 < R) (hJ : 0 < J)
    (hN : 0 ≤ N) (hJR : J * (R ^ D * R ^ 2) = 1) (ha : 0 < a) (hm : 0 < m) (hζ : 0 < ζ) (hζm : ζ ≤ m) (hη : 0 ≤ η)
    (hkin : ∀ (P : Site D L → ℝ) (ψ : TJConf (Site D L) → ℂ), (∀ x, P x ≤ m / R ^ 2) →
      (m / R ^ 2 - ζ * (1 / R) ^ 2) * ∑ x, vacProb x ψ -
          (1 + ζ) * potBound D L (m / R ^ 2 / (D + 2)) P * nsq ψ ≤
        kin (stdSign _) (torusGraph D L) ψ + ∑ x, (m / R ^ 2 - P x) * vacProb x ψ)
    (Ψ : Fin n → TJConf (Site D L) → ℂ) (r : Fin n → (Fin D → Fin (L + 1)) → ℝ) (hr : ∀ ω i, 0 ≤ r ω i)
    (hV : h ≤ ∑ ω, ∑ x, vacProb x (Ψ ω))
    (hS : (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) ≤ η * (R ^ 2 * (J * N)))
    (hdef : (∑ ω, ∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω)) ≤ (a * p + η) * N) :
    (m - ζ) * (h / R ^ 2) - (1 + ζ) * (potConst D * m ^ (1 + (D : ℝ) / 2) / a) * ((a * p + η) * (J * N)) ≤
      (∑ ω, kin (stdSign _) (torusGraph D L) (Ψ ω)) + 2 * m / a * η * (J * N) := by
  have hμ : 0 < m / R ^ 2 := by positivity
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (m / R ^ 2 + m / R ^ 2 / ((D : ℝ) + 2)) / a := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ1 : Q ≤ 2 * m / a / R ^ 2 := by
    have h1 : m / R ^ 2 / ((D : ℝ) + 2) ≤ m / R ^ 2 := div_le_self hμ.le (by linarith)
    calc Q ≤ (m / R ^ 2 + m / R ^ 2) / a := by rw [hQ]; gcongr
      _ = _ := by field_simp; ring
  obtain ⟨g, hg⟩ : ∃ g, g = potConst D * m ^ (1 + (D : ℝ) / 2) / a := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by have := potConst_pos D; rw [hg]; positivity
  have hone : ∀ ω, (m - ζ) / R ^ 2 * (∑ x, vacProb x (Ψ ω)) -
      (1 + ζ) * (g * J) * (∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω)) ≤
      kin (stdSign _) (torusGraph D L) (Ψ ω) + Q * ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) := by
    intro ω
    have h1 := hkin (fun x => m / R ^ 2 - Q * r ω (torCell l x)) (Ψ ω) fun x => by
      have := mul_nonneg hQ0 (hr ω (torCell l x))
      linarith
    have h2 := potBound_le hD hμ ha (fun x : Site D L => r ω (torCell l x)) fun x => hr ω _
    rw [← hQ, scaled_rpow hm hR hJR] at h2
    have h3 : (1 + ζ) * potBound D L (m / R ^ 2 / (D + 2)) (fun x => m / R ^ 2 - Q * r ω (torCell l x)) *
        nsq (Ψ ω) ≤ (1 + ζ) * (g * J) * ∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω) := by
      have h4 := mul_le_mul_of_nonneg_right h2 (nsq_nonneg (Ψ ω))
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + ζ)
      refine le_trans (le_of_eq (by ring)) (h5.trans (le_of_eq ?_))
      rw [hg, ← Finset.sum_mul]
      ring
    have h6 : ∑ x, (m / R ^ 2 - (m / R ^ 2 - Q * r ω (torCell l x))) * vacProb x (Ψ ω) =
        Q * ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h6] at h1
    have h7 : m / R ^ 2 - ζ * (1 / R) ^ 2 = (m - ζ) / R ^ 2 := by field_simp
    rw [h7] at h1
    linarith
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hone ω
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have k1 : (m - ζ) * (h / R ^ 2) ≤ (m - ζ) / R ^ 2 * ∑ ω, ∑ x, vacProb x (Ψ ω) := by
    have h0 : 0 ≤ (m - ζ) / R ^ 2 := div_nonneg (by linarith) (by positivity)
    calc (m - ζ) * (h / R ^ 2) = (m - ζ) / R ^ 2 * h := by ring
      _ ≤ _ := by gcongr
  have k2 : (1 + ζ) * (g * J) * ∑ ω, ∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω) ≤
      (1 + ζ) * g * ((a * p + η) * (J * N)) := by
    calc _ ≤ (1 + ζ) * (g * J) * ((a * p + η) * N) := by gcongr
      _ = _ := by ring
  have k3 : Q * ∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) ≤ 2 * m / a * η * (J * N) := by
    calc _ ≤ Q * (η * (R ^ 2 * (J * N))) := by gcongr
      _ ≤ 2 * m / a / R ^ 2 * (η * (R ^ 2 * (J * N))) := by gcongr
      _ = _ := by field_simp
  rw [← hg]
  linarith

/-- The best `m` for the fraction `p`, and the range of these values. -/
lemma best_m (d : Dim) {c pmin : ℝ} (hc : 0 < c) (hp0 : 0 < pmin) : ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ 0 < m₂ ∧
    ∀ p : ℝ, pmin ≤ p → p ≤ 1 → ∃ m : ℝ, m₁ ≤ m ∧ m ≤ m₂ ∧
      theta d * weylK d.toNat * (c / p) ^ (2 / d.toReal) * c =
        m * c - potConst d.toNat * m ^ (1 + (d.toNat : ℝ) / 2) * p := by
  obtain ⟨m₀, hm₀, H⟩ := legendre d
  have hD : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  refine ⟨m₀ * c ^ (2 / d.toReal), m₀ * (c / pmin) ^ (2 / d.toReal), by positivity, by positivity, fun p hp hp1 => ?_⟩
  have hpp : 0 < p := hp0.trans_le hp
  have hρ : 0 < c / p := by positivity
  refine ⟨m₀ * (c / p) ^ (2 / d.toReal), ?_, ?_, ?_⟩
  · gcongr
    rw [le_div_iff₀ hpp]
    nlinarith
  · gcongr
  · have h := H (c / p) hρ
    rw [Real.rpow_add hρ, Real.rpow_one] at h
    unfold potConst
    rw [← Split.toReal_eq]
    have h2 := congrArg (· * p) h
    have e1 : theta d * weylK d.toNat * (c / p * (c / p) ^ (2 / d.toReal)) * p =
        theta d * weylK d.toNat * (c / p) ^ (2 / d.toReal) * c := by field_simp
    have e2 : (m₀ * (c / p) ^ (2 / d.toReal) * (c / p) - ltRatio d.toNat * ltConst 1 d.toNat *
        (m₀ * (c / p) ^ (2 / d.toReal)) ^ (1 + d.toReal / 2)) * p = m₀ * (c / p) ^ (2 / d.toReal) * c -
        ltRatio d.toNat * ltConst 1 d.toNat * (m₀ * (c / p) ^ (2 / d.toReal)) ^ (1 + d.toReal / 2) * p := by
      field_simp
    rw [e1, e2] at h2
    exact h2.symm

/-- The final arithmetic: `X = h R^D / N`, `Z = R² Y / h`, and all energies are divided by `J N`. -/
lemma final_arith {X Z T a p c m g₀ m₂ g₂ ζ η δ B η₀ k : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hT : T * c = m * c - g₀ * p) (hm : m ≤ m₂) (hg0 : 0 ≤ g₀) (hg : g₀ ≤ g₂) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hζm : ζ ≤ m) (hη : 0 < η) (hδη : δ ≤ η) (hηc : η ≤ c / 2) (hX : |X - c| ≤ δ) (hB : 1 ≤ B) (hZ : Z ≤ B)
    (hk : 0 ≤ k) (hE : k + a * p ≤ X * Z + η)
    (hK : (m - ζ) * X - (1 + ζ) * (g₀ / a) * (a * p + η) ≤ k + 2 * m / a * η)
    (hs1 : ζ * (c + g₂) ≤ c * η₀ / 2) (hs2 : η * (m₂ + 2 * g₂ / a + 1 + 2 * m₂ / a + B) ≤ c * η₀ / 2) :
    T + a * p / c ≤ Z + η₀ := by
  obtain ⟨hX1, hX2⟩ := abs_le.mp hX
  have hap : 0 ≤ a * p := by positivity
  have hXc : c / 2 ≤ X := by linarith
  have hZ1 : -1 ≤ Z := by
    by_contra hcon
    push Not at hcon
    have h1 : X * Z < X * (-1) := mul_lt_mul_of_pos_left hcon (by linarith)
    linarith
  have hZB : |Z| ≤ B := abs_le.mpr ⟨by linarith, hZ⟩
  have h1 : (X - c) * Z ≤ η * B := by
    calc (X - c) * Z ≤ |(X - c) * Z| := le_abs_self _
      _ = |X - c| * |Z| := abs_mul _ _
      _ ≤ η * B := mul_le_mul (hX.trans hδη) hZB (abs_nonneg _) hη.le
  have h2 : m * c - ζ * c - m₂ * η ≤ (m - ζ) * X := by
    have h3 : (m - ζ) * (c - η) ≤ (m - ζ) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : (m - ζ) * η ≤ m₂ * η := by gcongr; linarith
    linarith
  have h5 : (1 + ζ) * (g₀ / a) * (a * p + η) ≤ g₀ * p + ζ * g₂ + η * (2 * g₂ / a) := by
    have e : (1 + ζ) * (g₀ / a) * (a * p + η) = g₀ * p + ζ * (g₀ * p) + (1 + ζ) * (g₀ / a) * η := by
      field_simp
    have h6 : g₀ * p ≤ g₂ := (mul_le_of_le_one_right hg0 hp1).trans hg
    have h7 : ζ * (g₀ * p) ≤ ζ * g₂ := by gcongr
    have h8 : (1 + ζ) * (g₀ / a) * η ≤ 2 * (g₂ / a) * η := by gcongr; linarith
    rw [e]
    have e2 : 2 * (g₂ / a) * η = η * (2 * g₂ / a) := by ring
    linarith
  have h9 : 2 * m / a * η ≤ η * (2 * m₂ / a) := by
    calc 2 * m / a * η ≤ 2 * m₂ / a * η := by gcongr
      _ = _ := by ring
  have h10 : (T + a * p / c) * c ≤ (Z + η₀) * c := by
    have e : (T + a * p / c) * c = T * c + a * p := by field_simp
    rw [e, hT]
    linarith
  exact le_of_mul_le_mul_right h10 hc

end HubbardDoping.PhasesAux
