-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Trial
public import HubbardDoping.Main.Constants
public import HubbardCoexistence.Phys.PhaseSplit.Energy
public import HubbardCoexistence.Phys.ExchangeDensity
import Mathlib

/-! # The upper bound for the doping energy

Free holes in a polarized cube with the optimal density of holes, and the undoped state outside of it. -/

@[expose] public section

noncomputable section

namespace HubbardDoping.PhasesAux

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys
open HubbardDoping.Weyl (weylK)
open scoped BigOperators

/-- `κ_d = a / ρ_* + K_d ρ_*^{2/d}`. -/
lemma kappa_eq (d : Dim) (ha : 0 < exchangeDensity d.toNat) :
    kappa d = exchangeDensity d.toNat / rhoStar d + weylK d.toNat * rhoStar d ^ (2 / d.toReal) := by
  have hρ := (rhoStar_pos d ha).1
  have hK := weylK_pos d.toNat (by cases d <;> decide)
  have hD : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hy : 0 < exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat) := by positivity
  have h1 : rhoStar d ^ (2 / d.toReal) * rhoStar d =
      exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat) := by
    have e : rhoStar d ^ (2 / d.toReal) * rhoStar d = rhoStar d ^ (2 / d.toReal + 1) := by
      rw [Real.rpow_add hρ, Real.rpow_one]
    rw [e]
    unfold rhoStar
    rw [← Real.rpow_mul hy.le]
    have e2 : d.toReal / (d.toReal + 2) * (2 / d.toReal + 1) = 1 := by field_simp; ring
    rw [e2, Real.rpow_one]
  have h2 : rhoStar d ^ (2 / d.toReal) =
      exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat) / rhoStar d := by
    rw [← h1]; field_simp
  unfold kappa
  rw [h2]
  field_simp
  ring

/-- The lowest kinetic energies in the cube. -/
lemma cos_sum_le {D m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin D → ℕ)) :
    ∑ k ∈ S, ∑ j, 2 * (1 - Real.cos (Real.pi * k j / (m + 1))) ≤
      Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j, (k j : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * k j / (m + 1))
  have h2 : (Real.pi * k j / (m + 1)) ^ 2 ≤ Real.pi ^ 2 / (m : ℝ) ^ 2 * (k j : ℝ) ^ 2 := by
    have e : Real.pi ^ 2 / (m : ℝ) ^ 2 * (k j : ℝ) ^ 2 = (Real.pi * k j / m) ^ 2 := by
      field_simp
    rw [e]
    gcongr
    linarith
  linarith

/-- The exchange energy of a cube whose side is slightly larger than `x`. -/
lemma cube_factor (D : ℕ) (a C ε : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → (1 + t) ^ D * (a + C * t) ≤ a + ε := by
  have hc : Continuous fun t : ℝ => (1 + t) ^ D * (a + C * t) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => (1 + t) ^ D * (a + C * t)) (𝓝 0) (𝓝 a) := by
    have := hc.tendsto 0
    simpa using this
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (h0.eventually_le_const (by linarith : a < a + ε))
  refine ⟨δ / 2, by positivity, fun t h1 h2 => H ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
  linarith

/-- The energy of the trial state in units of `h / R²`; `x` is the side of the cube before rounding,
`s = h^{1/D}` and `u = ρ^{1/D}`. -/
lemma trial_arith {D m : ℕ} {J R h s u ρ a C W x B Y : ℝ} (hR : 0 < R) (hh : 0 < h) (hs : 0 < s)
    (hu : 0 < u) (hsD : s ^ D = h) (huD : u ^ D = ρ) (hJ : J * (R ^ D * R ^ 2) = 1) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hx : x = R * s / u) (hm1 : x ≤ m) (hm2 : (m : ℝ) ≤ x + 1)
    (hB : (1 + 1 / x) ^ D * (a + C * (1 / x)) ≤ B)
    (hY : Y ≤ J * (a * (m : ℝ) ^ D + C * (m : ℝ) ^ D / m) + 1 / (m : ℝ) ^ 2 * (W * (h * s ^ 2))) :
    R ^ 2 * Y / h ≤ B / ρ + W * u ^ 2 := by
  have hx0 : 0 < x := by rw [hx]; positivity
  have hm0 : (0 : ℝ) < m := hx0.trans_le hm1
  have hρ : 0 < ρ := by rw [← huD]; positivity
  have hJe : J = 1 / (R ^ D * R ^ 2) := by rw [eq_div_iff (by positivity)]; exact hJ
  have hJ0 : 0 < J := by rw [hJe]; positivity
  have hxD : x ^ D = R ^ D * h / ρ := by rw [hx, div_pow, mul_pow, hsD, huD]
  have h1 : a * (m : ℝ) ^ D + C * (m : ℝ) ^ D / m ≤ x ^ D * B := by
    calc a * (m : ℝ) ^ D + C * (m : ℝ) ^ D / m = (m : ℝ) ^ D * (a + C * (1 / m)) := by ring
      _ ≤ (x + 1) ^ D * (a + C * (1 / x)) := by gcongr
      _ = x ^ D * ((1 + 1 / x) ^ D * (a + C * (1 / x))) := by
          rw [← mul_assoc, ← mul_pow]
          congr 2
          field_simp
      _ ≤ x ^ D * B := by gcongr
  have h2 : 1 / (m : ℝ) ^ 2 * (W * (h * s ^ 2)) ≤ 1 / x ^ 2 * (W * (h * s ^ 2)) := by gcongr
  have h3 : Y ≤ J * (x ^ D * B) + 1 / x ^ 2 * (W * (h * s ^ 2)) :=
    hY.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hJ0.le) h2)
  rw [div_le_iff₀ hh]
  calc R ^ 2 * Y ≤ R ^ 2 * (J * (x ^ D * B) + 1 / x ^ 2 * (W * (h * s ^ 2))) := by gcongr
    _ = (B / ρ + W * u ^ 2) * h := by
        rw [hxD, hJe, hx]
        field_simp

/-- The upper bound for the doping energy of the projected model, for densities below the optimal one. -/
theorem torusY_upper (d : Dim) (c η : ℝ) (hc : 0 < c) (hc' : c < rhoStar d) (hη : 0 < η) :
    ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U →
      R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L → h ≤ torusSites d L →
      |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ δ₀ →
      polaronR d U ^ 2 * torusY d L U h / h ≤ kappa d + η := by
  have hD1 : 1 ≤ d.toNat := by cases d <;> decide
  have hD0 : d.toNat ≠ 0 := by omega
  have hDR : (0 : ℝ) < d.toNat := by exact_mod_cast hD1
  have ha := (exchange_density_tendsto d.toNat hD1).2
  have hρ := (rhoStar_pos d ha).1
  have hK := weylK_pos d.toNat hD1
  have hkap := kappa_eq d ha
  obtain ⟨C, hC, Htrial⟩ := eTJ_torus_le d.toNat hD1
  obtain ⟨A, hA, Hmodes⟩ := Weyl.exists_low_modes d.toNat hD1
  set a := exchangeDensity d.toNat with hadef
  set ρ := rhoStar d with hρdef
  set K := weylK d.toNat with hKdef
  rw [Split.toReal_eq] at hkap
  -- the `D`-th roots
  obtain ⟨u, hu, huD, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u ^ d.toNat = ρ ∧ ρ ^ (2 / (d.toNat : ℝ)) = u ^ 2 := by
    refine ⟨ρ ^ ((d.toNat : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow hρ.le hD0, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    push_cast
    ring
  rw [hu2] at hkap
  have hδ : 0 < min (c / 2) ((ρ - c) / 2) := lt_min (by linarith) (by linarith)
  set δ₀ := min (c / 2) ((ρ - c) / 2) with hδdef
  have hδ1 : δ₀ ≤ c / 2 := min_le_left _ _
  have hδ2 : δ₀ ≤ (ρ - c) / 2 := min_le_right _ _
  obtain ⟨v, hv, hvD⟩ : ∃ v : ℝ, 0 < v ∧ v ^ d.toNat = c / 2 / ρ :=
    ⟨(c / 2 / ρ) ^ ((d.toNat : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by positivity) hD0⟩
  obtain ⟨w, hw, hw1, hwD⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ w ^ d.toNat = (c + δ₀) / ρ := by
    have h1 : (c + δ₀) / ρ < 1 := by rw [div_lt_one hρ]; linarith
    refine ⟨((c + δ₀) / ρ) ^ ((d.toNat : ℝ)⁻¹), by positivity,
      Real.rpow_lt_one (by positivity) h1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) hD0⟩
  -- the parameters
  obtain ⟨t₀, ht₀, Ht⟩ := cube_factor d.toNat a C (η * ρ / 2) (by positivity)
  have hε : 0 < η / (2 * Real.pi ^ 2 * u ^ 2) := by have := Real.pi_pos; positivity
  obtain ⟨h₀, Hh⟩ := Hmodes _ hε
  refine ⟨max 1 (A * u), max 1 (max (max 2 (1 / t₀) / v) (max (3 / (1 - w)) (2 * h₀ / c))), δ₀,
    lt_of_lt_of_le one_pos (le_max_left _ _), lt_of_lt_of_le one_pos (le_max_left _ _), hδ, ?_⟩
  intro L _ U h hL hU hR hLR hhN hdens
  set M₀ := max 1 (max (max 2 (1 / t₀) / v) (max (3 / (1 - w)) (2 * h₀ / c))) with hM₀
  have hM1 : 1 ≤ M₀ := le_max_left _ _
  have hMv : max 2 (1 / t₀) ≤ M₀ * v := by
    rw [← div_le_iff₀ hv]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hMw : 3 ≤ M₀ * (1 - w) := by
    rw [← div_le_iff₀ (by linarith)]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMh : 2 * h₀ ≤ M₀ * c := by
    rw [← div_le_iff₀ hc]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [torusY_eq d L hL U h hhN]
  have hRp := Split.polaronR_pos d hU
  have hJ := Split.exchangeJ_pos hU
  have hJR := Split.exchangeJ_mul d hU
  have hdens' : |(h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat - c| ≤ δ₀ := by
    have e : holeDensity d L h * polaronR d U ^ d.toReal =
        (h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat := by
      unfold holeDensity torusSites
      rw [Split.toReal_eq, Real.rpow_natCast]; push_cast; ring
    rwa [e] at hdens
  clear hdens
  generalize exchangeJ U = J at *
  generalize polaronR d U = R at *
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRA : A * u ≤ R := (le_max_right _ _).trans hR
  have hLM : M₀ ≤ L := le_trans (le_mul_of_one_le_right (by linarith) hR1) hLR
  have hLpos : (0 : ℝ) < L := by linarith
  have hN : (0 : ℝ) < (L : ℝ) ^ d.toNat := by positivity
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdens'
  have hh1 : c / 2 * (L : ℝ) ^ d.toNat ≤ (h : ℝ) * R ^ d.toNat := by
    rw [← le_div_iff₀ hN]; linarith
  have hh2 : (h : ℝ) * R ^ d.toNat ≤ (c + δ₀) * (L : ℝ) ^ d.toNat := by
    rw [← div_le_iff₀ hN]; linarith
  -- many holes
  have hhM : c / 2 * M₀ ≤ h := by
    have h1 : c / 2 * M₀ * R ^ d.toNat ≤ (h : ℝ) * R ^ d.toNat := by
      refine le_trans ?_ hh1
      have h2 : M₀ ≤ M₀ ^ d.toNat := le_self_pow₀ hM1 hD0
      calc c / 2 * M₀ * R ^ d.toNat ≤ c / 2 * M₀ ^ d.toNat * R ^ d.toNat := by gcongr
        _ = c / 2 * (M₀ * R) ^ d.toNat := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hhM
  have hhh : h₀ ≤ h := by
    have : (h₀ : ℝ) ≤ h := by linarith
    exact_mod_cast this
  obtain ⟨s, hs, hsD, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ d.toNat = h ∧ (h : ℝ) ^ ((1 : ℝ) / d.toNat) = s ∧
      (h : ℝ) ^ (1 + (2 : ℝ) / d.toNat) = h * s ^ 2 := by
    refine ⟨(h : ℝ) ^ ((d.toNat : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow hh0.le hD0,
      by rw [one_div], ?_⟩
    rw [Real.rpow_add hh0, Real.rpow_one, ← Real.rpow_natCast ((h : ℝ) ^ _), ← Real.rpow_mul hh0.le]
    congr 2
    push_cast
    ring
  obtain ⟨S, hS1, hS2, hS3⟩ := Hh h hhh
  rw [hs1] at hS2
  rw [hs2] at hS3
  -- the side of the cube
  obtain ⟨x, hx⟩ : ∃ x, x = R * s / u := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxD : x ^ d.toNat = R ^ d.toNat * h / ρ := by rw [hx, div_pow, mul_pow, hsD, huD]
  have hxv : v * L ≤ x := by
    refine le_of_pow_le_pow_left₀ hD0 hx0.le ?_
    rw [mul_pow, hvD, hxD, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hρ).mpr (by linarith)
  have hxw : x ≤ w * L := by
    refine le_of_pow_le_pow_left₀ hD0 (by positivity) ?_
    rw [mul_pow, hwD, hxD, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hρ).mpr (by linarith)
  have hxM : max 2 (1 / t₀) ≤ x := by
    refine hMv.trans (le_trans ?_ hxv)
    rw [mul_comm]
    gcongr
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hxM
  have hxt : 1 / x ≤ t₀ := by
    have := (le_max_right _ _).trans hxM
    rw [div_le_iff₀ ht₀] at this
    rw [div_le_iff₀ hx0]
    linarith
  have hm1 := Nat.le_ceil x
  have hm2 := (Nat.ceil_lt_add_one hx0.le).le
  set m := ⌈x⌉₊ with hmdef
  have hm3 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := hx2.trans hm1
    exact_mod_cast this
  have hm4 : m + 2 ≤ L := by
    have h1 : 3 ≤ (L : ℝ) * (1 - w) := hMw.trans (by gcongr)
    have : (m : ℝ) + 2 ≤ L := by linarith
    exact_mod_cast this
  have hSm : ∀ k ∈ S, ∀ j, 1 ≤ k j ∧ k j ≤ m := fun k hk j => by
    refine ⟨(hS2 k hk j).1, ?_⟩
    have h1 : (k j : ℝ) ≤ m := by
      refine ((hS2 k hk j).2.trans ?_).trans hm1
      rw [hx, le_div_iff₀ hu]
      calc A * s * u = A * u * s := by ring
        _ ≤ R * s := by gcongr
    exact_mod_cast h1
  have hE := Htrial L m J S hm3 hm4 hJ.le hSm
  rw [hS1] at hE
  have hcos := cos_sum_le (by omega : 1 ≤ m) S
  have hpi := Real.pi_pos
  have hY : eTJ (torusGraph d.toNat L) J h - eTJ (torusGraph d.toNat L) J 0 + 2 * d.toReal * h ≤
      J * (a * (m : ℝ) ^ d.toNat + C * (m : ℝ) ^ d.toNat / m) +
        1 / (m : ℝ) ^ 2 * ((K + η / (2 * u ^ 2)) * (h * s ^ 2)) := by
    have h1 : Real.pi ^ 2 / (m : ℝ) ^ 2 * ∑ k ∈ S, ∑ j, (k j : ℝ) ^ 2 ≤
        1 / (m : ℝ) ^ 2 * ((K + η / (2 * u ^ 2)) * (h * s ^ 2)) := by
      calc _ ≤ Real.pi ^ 2 / (m : ℝ) ^ 2 *
            ((K / Real.pi ^ 2 + η / (2 * Real.pi ^ 2 * u ^ 2)) * (h * s ^ 2)) := by gcongr
        _ = _ := by field_simp
    rw [Split.toReal_eq]
    linarith
  have hfin := trial_arith (Y := eTJ (torusGraph d.toNat L) J h - eTJ (torusGraph d.toNat L) J 0 + 2 * d.toReal * h)
    hRp hh0 hs hu hsD huD hJR ha.le hC.le (by positivity) hx hm1 hm2 (Ht (1 / x) (by positivity) hxt) hY
  refine hfin.trans (le_of_eq ?_)
  rw [hkap]
  field_simp
  ring

end HubbardDoping.PhasesAux
