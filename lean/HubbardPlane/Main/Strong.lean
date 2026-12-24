-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Main.Kinetic
public import HubbardDoping.Main.Strong
public import HubbardPlane.Main.StrongPhases
import HubbardDoping.Main.Infinite
import HubbardCoexistence.Phys.TheoremOne
import HubbardCoexistence.Phys.TheoremThree
import Mathlib

/-! # Theorem 1.2

The lower bound for the energy in terms of the fraction `p` of the polarized phase is `κ_2 (q⁻¹ + q) / 2` with
`q = p ρ_* / c`. It has its only minimum `κ_2` at `q = 1`. Together with the upper bound this gives the energies, and the
fraction `p = c / ρ_*`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardDoping
open HubbardDoping.Weyl (weylK)
open scoped BigOperators

/-! ### The minimum of the lower bound -/

/-- The energy `q⁻¹ + q` has its only minimum at `q = 1`. -/
private lemma energy_inv {q : ℝ} (hq : 0 < q) : (q⁻¹ + q - 2) * q = (q - 1) ^ 2 := by
  have h : q⁻¹ * q = 1 := inv_mul_cancel₀ hq.ne'
  linear_combination h

private lemma two_le_energy {q : ℝ} (hq : 0 < q) : 2 ≤ q⁻¹ + q := by
  by_contra hcon
  have h1 : q⁻¹ + q - 2 < 0 := by linarith [not_le.mp hcon]
  have h2 := mul_neg_of_neg_of_pos h1 hq
  rw [energy_inv hq] at h2
  exact absurd h2 (not_lt.mpr (sq_nonneg _))

/-- If `q⁻¹ + q` is close to its minimum, then `q` is close to `1`. -/
private lemma q_close (η : ℝ) (hη : 0 < η) : ∃ s : ℝ, 0 < s ∧ ∀ q : ℝ, 0 < q →
    q⁻¹ + q ≤ 2 + s → |q - 1| ≤ η := by
  refine ⟨min 1 (η ^ 2 / 3), lt_min one_pos (by positivity), fun q hq hE => ?_⟩
  have hs1 := min_le_left (1 : ℝ) (η ^ 2 / 3)
  have hs2 := min_le_right (1 : ℝ) (η ^ 2 / 3)
  have hy : 0 < q⁻¹ := inv_pos.mpr hq
  have hq3 : q ≤ 3 := by linarith
  have h1 : (q - 1) ^ 2 ≤ η ^ 2 := by
    rw [← energy_inv hq]
    calc (q⁻¹ + q - 2) * q ≤ η ^ 2 / 3 * 3 :=
          mul_le_mul (by linarith) hq3 hq.le (by positivity)
      _ = η ^ 2 := by ring
  exact abs_le_of_sq_le_sq h1 hη.le

/-- The change of variables `q = p r / c` when `a = K r²`. -/
private lemma energy_change {K a r c p : ℝ} (hr : 0 < r) (hc : 0 < c) (hp : 0 < p) (ha : a = K * r ^ 2) :
    K * (c / p) + a * p / c = 2 * K * r * ((p * r / c)⁻¹ + p * r / c) / 2 := by
  have h1 : r * (p * r / c)⁻¹ = c / p := by
    rw [inv_div, mul_div_assoc', mul_comm p r, mul_div_mul_left _ _ hr.ne']
  rw [← h1, ha]
  ring

private lemma exchangeDensity_pos : 0 < exchangeDensity Dim.d2.toNat :=
  (exchange_density_tendsto Dim.d2.toNat (by decide)).2

private lemma kappa_two : kappa .d2 = 2 * weylK 2 * rhoStar .d2 := by
  have h : kappa .d2 = (1 + 2 / 2) * weylK 2 * rhoStar .d2 ^ (2 / 2 : ℝ) := rfl
  have e : (2 / 2 : ℝ) = 1 := by norm_num
  rw [e, Real.rpow_one] at h
  rw [h]
  ring

/-- The density `ρ_*` balances the two parts of the energy. -/
private lemma density_eq : exchangeDensity Dim.d2.toNat = weylK 2 * rhoStar .d2 ^ 2 := by
  have ha := exchangeDensity_pos
  have hρ := (rhoStar_pos .d2 ha).1
  obtain ⟨θ, h1⟩ : ∃ θ : ℝ, θ * weylK 2 * (rhoStar .d2 / 1) ^ (2 / 2 : ℝ) +
        exchangeDensity Dim.d2.toNat * 1 / rhoStar .d2 =
      kappa .d2 * (2 * θ * (1 * rhoStar .d2 / rhoStar .d2) ^ (-(2 / 2 : ℝ)) +
        2 * (1 * rhoStar .d2 / rhoStar .d2)) / (2 + 2) :=
    ⟨_, energy_in_q .d2 ha (rhoStar .d2) 1 hρ one_pos⟩
  have e : (2 / 2 : ℝ) = 1 := by norm_num
  rw [one_mul, div_self hρ.ne', Real.one_rpow, e, Real.rpow_one, div_one, mul_one, kappa_two] at h1
  have h2 : exchangeDensity Dim.d2.toNat / rhoStar .d2 = weylK 2 * rhoStar .d2 := by linarith
  rw [div_eq_iff hρ.ne'] at h2
  rw [h2]
  ring

/-- The sharp lower bound `K_2 (c / p) + a p / c` in the variable `q = p ρ_* / c`. -/
private lemma energy_in_q_sharp {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    weylK 2 * (c / p) + exchangeDensity Dim.d2.toNat * p / c =
      kappa .d2 * ((p * rhoStar .d2 / c)⁻¹ + p * rhoStar .d2 / c) / 2 := by
  rw [kappa_two]
  exact energy_change (rhoStar_pos .d2 exchangeDensity_pos).1 hc hp density_eq

/-- States of almost the energy `κ_2` have a fraction `p` close to `c / ρ_*`. -/
private lemma fraction_close (c η : ℝ) (hc : 0 < c) (hη : 0 < η) : ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ, 0 < p →
    weylK 2 * (c / p) + exchangeDensity Dim.d2.toNat * p / c ≤ kappa .d2 + s →
      c / rhoStar .d2 - η ≤ p ∧ p ≤ c / rhoStar .d2 + η := by
  obtain ⟨hρ, hκ⟩ := rhoStar_pos .d2 exchangeDensity_pos
  obtain ⟨s, hs, H⟩ := q_close (η * (rhoStar .d2 / c)) (by positivity)
  refine ⟨kappa .d2 * s / 2, by positivity, fun p hp hE => ?_⟩
  rw [energy_in_q_sharp hc hp] at hE
  have hE' : kappa .d2 * ((p * rhoStar .d2 / c)⁻¹ + p * rhoStar .d2 / c) ≤
      kappa .d2 * (2 + s) := by linarith
  obtain ⟨h1, h2⟩ := abs_le.mp (H (p * rhoStar .d2 / c) (by positivity) (le_of_mul_le_mul_left hE' hκ))
  have hr : 0 < c / rhoStar .d2 := by positivity
  have e1 : (p * rhoStar .d2 / c - 1) * (c / rhoStar .d2) = p - c / rhoStar .d2 := by field_simp
  have e2 : η * (rhoStar .d2 / c) * (c / rhoStar .d2) = η := by field_simp
  have k1 := mul_le_mul_of_nonneg_right h1 hr.le
  have k2 := mul_le_mul_of_nonneg_right h2 hr.le
  rw [e1, neg_mul, e2] at k1
  rw [e1, e2] at k2
  exact ⟨by linarith, by linarith⟩

/-! ### Energies -/

/-- A ground state of the projected model with `h` holes, as a complex vector. -/
private lemma exists_tj_minimizer (d : Dim) (L : ℕ) [NeZero L] (J : ℝ) (h : ℕ) (hh : h ≤ torusSites d L) :
    ∃ Φ : TJConf (Site d.toNat L) → ℂ, SuppOn (fun η => (holes η).card = h) Φ ∧ nsq Φ = 1 ∧
      qf (tjMat (stdSign _) (torusGraph d.toNat L) J) Φ = eTJ (torusGraph d.toNat L) J h := by
  have hne : ∃ η : TJConf (Site d.toNat L), (holes η).card = h := by
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Site d.toNat L))) (n := h)
      (by rw [Finset.card_univ, card_site]; exact hh)
    refine ⟨fun x => if x ∈ T then none else some 0, ?_⟩
    rw [← hT]
    congr 1
    ext x
    simp [holes]
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer (tjMat (stdSign _) (torusGraph d.toNat L) J) hne
  refine ⟨fun η => (ψ η : ℂ), fun η hη => by simp [h1 η hη], ?_, ?_⟩
  · rw [← h2]
    simp [nsq]
  · rw [eTJ, ← h3]
    simp [qf, mul_comm]

/-- The sharp lower bound for the doping energy of the projected model, for densities below the optimal one. -/
private lemma torusY_lower (c η : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (hη : 0 < η) :
    ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U →
      R₀ ≤ polaronR .d2 U → M₀ * polaronR .d2 U ≤ L → h ≤ torusSites .d2 L →
      |holeDensity .d2 L h * polaronR .d2 U ^ Dim.d2.toReal - c| ≤ δ₀ →
      kappa .d2 - η ≤ polaronR .d2 U ^ 2 * torusY .d2 L U h / h := by
  obtain ⟨R₀, M₀, δ₀, hR₀, hM₀, hδ₀, H⟩ := phase_lower_sharp c η hc hc' hη
  refine ⟨R₀, M₀, δ₀, hR₀, hM₀, hδ₀, fun L _ U h hL hU hR hM hh hdens => ?_⟩
  obtain ⟨Φ, hsupp, hnorm, hen⟩ := exists_tj_minimizer .d2 L (exchangeJ U) h hh
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have herr : 0 ≤ δ₀ * exchangeJ U * (L : ℝ) ^ Dim.d2.toNat := by positivity
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨-, -, -, -, p, -, -, hp, -, hE, -, -⟩ := H L U h 1 (fun _ => Φ) (fun _ => 0) hL hU hR hM hh hdens
    (fun _ => by simpa using hsupp) (by simpa using hnorm) (by simpa [hnorm, hen] using herr)
    (by simpa [hen] using herr) (by simpa using mul_nonneg hδ₀.le hh0)
  obtain ⟨hρ, hκ⟩ := rhoStar_pos .d2 exchangeDensity_pos
  rw [energy_in_q_sharp hc hp] at hE
  have h1 : kappa .d2 * 2 ≤ kappa .d2 * ((p * rhoStar .d2 / c)⁻¹ + p * rhoStar .d2 / c) :=
    mul_le_mul_of_nonneg_left (two_le_energy (by positivity)) hκ.le
  linarith

/-- The conditions of the finite-volume bounds hold for large indices. -/
private lemma eventually_scaling (d : Dim) {c : ℝ} (hc : 0 < c) {L h : ℕ → ℕ} {U : ℕ → ℝ}
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hdens : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c))
    (R₀ M₀ δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∀ᶠ n in atTop, R₀ ≤ polaronR d (U n) ∧ M₀ * polaronR d (U n) ≤ L n ∧
      |holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal - c| ≤ δ₀ ∧ 1 ≤ h n := by
  have ev3 : ∀ᶠ n in atTop, |holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal - c| < min δ₀ (c / 2) := by
    have := Metric.tendsto_nhds.mp hdens (min δ₀ (c / 2)) (lt_min hδ₀ (by positivity))
    simpa only [Real.dist_eq] using this
  filter_upwards [hR.eventually_ge_atTop R₀, hR.eventually_gt_atTop 0, hLR.eventually_ge_atTop M₀, ev3]
    with n h1 h0 h2 h3
  refine ⟨h1, (le_div_iff₀ h0).mp h2, h3.le.trans (min_le_left _ _), Nat.one_le_iff_ne_zero.mpr fun h4 => ?_⟩
  have h5 := h3.trans_le (min_le_right _ _)
  rw [h4] at h5
  simp only [holeDensity, Nat.cast_zero, zero_div, zero_mul, zero_sub, abs_neg, abs_of_pos hc] at h5
  linarith

/-- The energies are close to `κ_2`, uniformly for large `R` and `L / R`, and for `δ R²` close to `c`. -/
private lemma energy_uniform (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ),
      IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR .d2 U → M₀ * polaronR .d2 U ≤ L → 1 ≤ h → h ≤ torusSites .d2 L →
      |holeDensity .d2 L h * polaronR .d2 U ^ Dim.d2.toReal - c| ≤ δ₀ →
      |polaronR .d2 U ^ 2 * dopingEnergy m .d2 L U h / h - kappa .d2| ≤ ε := by
  obtain ⟨R₁, M₁, δ₁, hR₁, hM₁, hδ₁, H₁⟩ := torusY_lower c (ε / 2) hc hc' (by positivity)
  obtain ⟨R₂, M₂, δ₂, -, -, hδ₂, H₂⟩ := torusY_upper .d2 c (ε / 2) hc hc' (by positivity)
  obtain ⟨R₃, -, H₃⟩ := doping_energies_close .d2 (ε / 2) (by positivity)
  refine ⟨max R₁ (max R₂ R₃), max M₁ M₂, min δ₁ δ₂, lt_max_of_lt_left hR₁, lt_max_of_lt_left hM₁, lt_min hδ₁ hδ₂, ?_⟩
  intro L _ U h hL hU hR hM hh1 hh hdens
  have hR0 : 0 ≤ polaronR .d2 U := (hR₁.le.trans (le_max_left _ _)).trans hR
  have k1 := H₁ L U h hL hU ((le_max_left _ _).trans hR)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hR0).trans hM) hh (hdens.trans (min_le_left _ _))
  have k2 := H₂ L U h hL hU (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hR0).trans hM) hh (hdens.trans (min_le_right _ _))
  have k3 := abs_le.mp (H₃ L U h hL hU (((le_max_right _ _).trans (le_max_right _ _)).trans hR) hh1 hh)
  rw [abs_le]
  cases m with
  | hubbard =>
    change _ ≤ polaronR .d2 U ^ 2 * torusX .d2 L U h / h - _ ∧ polaronR .d2 U ^ 2 * torusX .d2 L U h / h - _ ≤ _
    constructor <;> linarith [k3.1, k3.2]
  | tJ =>
    change _ ≤ polaronR .d2 U ^ 2 * torusY .d2 L U h / h - _ ∧ polaronR .d2 U ^ 2 * torusY .d2 L U h / h - _ ≤ _
    constructor <;> linarith

private lemma polaronR_rpow (U : ℝ) : polaronR .d2 U ^ Dim.d2.toReal = polaronR .d2 U ^ 2 := by
  rw [Split.toReal_eq, Real.rpow_natCast]
  rfl

/-- **Theorem 1.2**, energies: if `0 < c < ρ_*`, then `R² X_h / h → κ_2` and `R² Y_h / h → κ_2` along even tori with
`L ≥ 4`, `U > 0` and `h ≤ N`, in the limit `R → ∞`, `L / R → ∞`, `(h / N) R² → c`. Here
`X_h = E_h - E_0 - h (U/2 - 4)` and `Y_h = F_h - F_0 + 4 h`, so that 4 is added to the hopping energy for each hole,
and `R = (4 / U)^{-1/4}`. -/
theorem theorem_1_2_energy (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (S : ScalingSequence .d2 c) :
    Tendsto (S.scaledEnergy m) atTop (𝓝 (kappa .d2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, M₀, δ₀, -, -, hδ₀, H⟩ := energy_uniform m c hc hc' (ε / 2) (by positivity)
  filter_upwards [eventually_scaling .d2 hc S.R_tendsto S.LR_tendsto S.density_tendsto R₀ M₀ δ₀ hδ₀]
    with n ⟨h1, h2, h3, h4⟩
  have : NeZero (S.L n) := S.ne n
  rw [Real.dist_eq]
  have h5 : |S.scaledEnergy m n - kappa .d2| ≤ ε / 2 :=
    H (S.L n) (S.U n) (S.h n) (S.even_size n) (S.U_pos n) h1 h2 h4 (S.h_le n) h3
  linarith

/-! ### States -/

/-- Limits of ground states are mixtures, and the fraction of the saturated phase is `c / ρ_*`. The energy fixes the
fraction of the splitting, because the upper bound for the energy is the minimum of the lower bound. -/
private lemma fraction_sharp (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (S : GroundSequence .d2 m)
    (ω : LocalFamily Dim.d2.toNat) (hR : Tendsto (fun n => polaronR .d2 (S.U n)) atTop atTop)
    (hLR : Tendsto (fun n => (S.L n : ℝ) / polaronR .d2 (S.U n)) atTop atTop)
    (hdens : Tendsto (fun n => holeDensity .d2 (S.L n) (S.h n) * polaronR .d2 (S.U n) ^ Dim.d2.toReal) atTop (𝓝 c))
    (hω : LocalTendsto S.family ω) :
    ∃ p : ℝ, c / rhoStar .d2 ≤ p ∧ p ≤ c / rhoStar .d2 ∧ IsCoexistenceMixture .d2 p ω := by
  obtain ⟨hρ, hκ⟩ := rhoStar_pos .d2 exchangeDensity_pos
  have hhi : c / rhoStar .d2 < 1 := (div_lt_one hρ).mpr hc'
  obtain ⟨U₀, C, hU₀, hC, hens⟩ := ground_ensemble .d2 m
  refine mixture_of_splits_approx .d2 (c / rhoStar .d2) (c / rhoStar .d2) (by positivity) hhi ω fun η T hη => ?_
  obtain ⟨s, hs, hfrac⟩ := fraction_close c η hc hη
  -- the accuracy of the splitting
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ W ∈ T, (W.card : ℝ) ≤ B := by
    refine ⟨∑ W ∈ T, (W.card : ℝ) + 1,
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _), fun W hW => ?_⟩
    have := Finset.single_le_sum (f := fun W : Window Dim.d2.toNat => (W.card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hW
    linarith
  have hB0 : 0 < B := by linarith
  set ε : ℝ := min (s / 2) (min (η / 3) (1 / B)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεs : ε ≤ s / 2 := min_le_left _ _
  have hε3 : ε ≤ η / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hεB : B ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    calc B * ε ≤ B * (1 / B) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 1 := by field_simp
  obtain ⟨R₀, M₀, δ₀, -, -, hδ₀, hmain⟩ := phase_lower_sharp c ε hc hc' hε
  obtain ⟨R₃, M₃, δ₃, -, -, hδ₃, hupper⟩ := torusY_upper .d2 c (s / 2) hc hc' (by positivity)
  obtain ⟨R₁, -, hsmall⟩ := ensemble_error_small .d2 C c δ₀ hC hc hδ₀
  obtain ⟨R₂, hR₂, hlarge⟩ := large_U_of_large_R .d2 (max U₀ (3 * (C * B) / η))
  -- a large index
  have ev1 := hR.eventually_ge_atTop (max R₁ R₂)
  have ev2 := eventually_scaling .d2 hc hR hLR hdens R₀ M₀ (min δ₀ (c / 2)) (lt_min hδ₀ (by positivity))
  have ev3 := eventually_scaling .d2 hc hR hLR hdens R₃ M₃ δ₃ hδ₃
  have hLtop : Tendsto (fun n => (S.L n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hLR
    filter_upwards [hR.eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) hn
  have ev4 : ∀ᶠ n in atTop, ∀ W ∈ T, Function.Injective fun i : W => toTorus (S.L n) i.1 := by
    rw [Filter.eventually_all_finset]
    intro W _
    obtain ⟨L₀, hL₀⟩ := window_injective W
    filter_upwards [hLtop.eventually_ge_atTop (L₀ : ℝ)] with n hn
    exact hL₀ _ (by exact_mod_cast hn)
  have ev5 : ∀ᶠ n in atTop, ∀ W ∈ T, ∀ σ τ : W → Fin 2,
      ‖ω W σ τ - S.family n W σ τ‖ ≤ η / 3 := by
    rw [Filter.eventually_all_finset]
    intro W _
    rw [Filter.eventually_all]
    intro σ
    rw [Filter.eventually_all]
    intro τ
    filter_upwards [Metric.tendsto_nhds.mp (hω W σ τ) (η / 3) (by positivity)] with n hn
    rw [dist_comm, dist_eq_norm] at hn
    exact hn.le
  obtain ⟨n, h1, ⟨hRge0, hML, hd0, -⟩, ⟨hRge3, hML3, hd3, -⟩, h4, h5⟩ :=
    (ev1.and (ev2.and (ev3.and (ev4.and ev5)))).exists
  have : NeZero (S.L n) := S.ne n
  have hU := S.U_pos n
  have hRge1 : R₁ ≤ polaronR .d2 (S.U n) := (le_max_left _ _).trans h1
  have hRge2 : R₂ ≤ polaronR .d2 (S.U n) := (le_max_right _ _).trans h1
  have hUl := hlarge (S.U n) hU hRge2
  have hUU : U₀ ≤ S.U n := (le_max_left _ _).trans hUl
  have hCB : C * B / S.U n ≤ η / 3 := by
    have := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hUl)
    rw [div_le_iff₀ hU]
    linarith
  obtain ⟨he1, he2⟩ := hsmall (S.L n) (S.h n) (S.U n) (NeZero.pos _) hU hRge1
    (hd0.trans (min_le_right _ _))
  have hY := hupper (S.L n) (S.U n) (S.h n) (S.even_size n) hU hRge3 hML3 (S.h_le n) hd3
  -- the ensemble and its splitting
  obtain ⟨N, Φ, k, hsupp, hnorm, hen1, hen2, hk, hwin⟩ :=
    hens (S.L n) (S.U n) (S.h n) (S.ρ n) (S.even_size n) hUU (S.h_le n) (S.ground n)
  obtain ⟨l, n', Ψ, low, p, hl1, hl2, hp0, -, hE, hΨ, hcmp⟩ :=
    hmain (S.L n) (S.U n) (S.h n) N Φ k (S.even_size n) hU hRge0 hML (S.h_le n)
      (hd0.trans (min_le_left _ _)) hsupp hnorm (hen1.trans (by gcongr))
      (hen2.trans (by gcongr)) (hk.trans he2)
  obtain ⟨hp1, hp2⟩ := hfrac p hp0 (by linarith)
  have hεη : ε ≤ η := by linarith
  refine ⟨S.L n, S.ne n, l, n', Ψ, low, p, (one_div_le_one_div_of_le hε hεη).trans hl1,
    hl2.trans (by gcongr), hp1, hp2, hΨ.mono hεη, fun W hW σ τ => ?_⟩
  have t1 := h5 W hW σ τ
  have t2 : ‖S.family n W σ τ - (((S.L n : ℕ) : ℂ) ^ Dim.d2.toNat)⁻¹ *
      ∑ x, ∑ i, windowMat (Φ i) x W σ τ‖ ≤ η / 3 := by
    refine (hwin W σ τ (h4 W hW)).trans (le_trans ?_ hCB)
    gcongr
    exact hB W hW
  have t3 : ‖(((S.L n : ℕ) : ℂ) ^ Dim.d2.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Φ i) x W σ τ -
      (((S.L n : ℕ) : ℂ) ^ Dim.d2.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Ψ i) x W σ τ‖ ≤ η / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine norm_average_le _ _ fun x => ?_
    rw [norm_sub_rev]
    exact (hcmp x W σ τ (h4 W hW) ((hB W hW).trans hεB)).trans hε3
  calc _ = ‖(ω W σ τ - S.family n W σ τ) + (S.family n W σ τ - (((S.L n : ℕ) : ℂ) ^ Dim.d2.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Φ i) x W σ τ) + ((((S.L n : ℕ) : ℂ) ^ Dim.d2.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Φ i) x W σ τ - (((S.L n : ℕ) : ℂ) ^ Dim.d2.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Ψ i) x W σ τ)‖ := by congr 1; ring
    _ ≤ η / 3 + η / 3 + η / 3 := norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t3)
    _ = η := by ring

/-- **Theorem 1.2**, states: let `0 < c < ρ_*`, and take ground states, pure or mixed, of either Hamiltonian on even
tori with `L ≥ 4`, `U > 0` and `h ≤ N`, along `R → ∞`, `L / R → ∞`, `(h / N) R² → c`. Every translation-averaged local
spin limit of them is `(c / ρ_*) ω_sat + (1 - c / ρ_*) ω_AF`, with a translation invariant saturated state `ω_sat` and
an antiferromagnetic energy minimizer `ω_AF`, which may depend on the limit. -/
theorem theorem_1_2_states (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar .d2) (S : GroundSequence .d2 m)
    (ω : LocalFamily 2) (hR : Tendsto (fun n => polaronR .d2 (S.U n)) atTop atTop)
    (hLR : Tendsto (fun n => (S.L n : ℝ) / polaronR .d2 (S.U n)) atTop atTop)
    (hdens : Tendsto (fun n => holeDensity .d2 (S.L n) (S.h n) * polaronR .d2 (S.U n) ^ 2) atTop (𝓝 c))
    (hω : LocalTendsto S.family ω) : IsCoexistenceMixture .d2 (c / rhoStar .d2) ω := by
  obtain ⟨p, h1, h2, h3⟩ := fraction_sharp m c hc hc' S ω hR hLR (by simpa only [polaronR_rpow] using hdens) hω
  rwa [le_antisymm h2 h1] at h3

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
  obtain ⟨R₀, M₀, δ₀, hR₀, hM₀, hδ₀, H⟩ := energy_uniform m c hc hc' ε hε
  have hclose : ∀ᶠ k in atTop, |δ k * polaronR .d2 (U k) ^ Dim.d2.toReal - c| < δ₀ := by
    simpa only [Real.dist_eq, polaronR_rpow] using Metric.tendsto_nhds.mp hdens δ₀ hδ₀
  filter_upwards [hclose, hR.eventually_ge_atTop R₀] with k h1 h2
  have hadm := InfiniteVolume.eventually_admissible .d2 (C := 0) (hδ k).1 (hδ k).2 (hδ k).2
  have hden : ∀ᶠ p : ℕ × ℕ in densityLimit .d2 (δ k),
      |holeDensity .d2 (2 * p.1 + 4) p.2 * polaronR .d2 (U k) ^ Dim.d2.toReal - c| < δ₀ :=
    ((((InfiniteVolume.density_tendsto .d2 (δ k)).mul_const _).sub_const c).abs).eventually (gt_mem_nhds h1)
  have hsize : ∀ᶠ p : ℕ × ℕ in densityLimit .d2 (δ k), M₀ * polaronR .d2 (U k) ≤ p.1 :=
    (tendsto_natCast_atTop_atTop.comp (InfiniteVolume.size_tendsto .d2 (δ k))).eventually_ge_atTop _
  filter_upwards [hadm, hden, hsize] with p a1 a2 a3
  refine H _ (U k) p.2 (InfiniteVolume.isEven_size _) (hU k) h2 (a3.trans ?_) a1.1 a1.2.1 a2.le
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) p.1]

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
  have hρ := (rhoStar_pos .d2 exchangeDensity_pos).1
  have e : ∀ c : ℝ, 1 / rhoStar .d2 * c = c / rhoStar .d2 := fun c => by ring
  obtain ⟨p, h1, h2, -, h3⟩ := iterated_of_joint .d2 (rhoStar .d2) (1 / rhoStar .d2) (1 / rhoStar .d2)
    (fun m c S ω h1 h2 h3 h4 h5 h6 => by
      obtain ⟨p, k1, k2, k3⟩ := fraction_sharp m c h1 h2 S ω h3 h4 h5 h6
      rw [e]
      exact ⟨p, k1, k2, (div_lt_one hρ).mpr h2, k3⟩)
    m c δ U ω ω' hc hc' hk hR (by simpa only [polaronR_rpow] using hdens) hω
  rw [e] at h1 h2
  rwa [le_antisymm h2 h1] at h3

end HubbardPlane
