-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Phases
public import HubbardCoexistence.Paper.Satisfiable
import HubbardDoping.Main.Infinite
import HubbardCoexistence.Phys.Bot
import HubbardCoexistence.Phys.TheoremThree
import Mathlib

/-! # Theorem 1.2 -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys
open HubbardDoping.Weyl (weylK)

/-- `R² |X_h - Y_h| / h` is small for large `R`. -/
theorem doping_energies_close (d : Dim) (η : ℝ) (hη : 0 < η) : ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → 1 ≤ h → h ≤ torusSites d L →
      |polaronR d U ^ 2 * torusX d L U h / h - polaronR d U ^ 2 * torusY d L U h / h| ≤ η := by
  obtain ⟨R₀, hR₀, H⟩ := compare_small d η hη
  refine ⟨R₀, by linarith, fun L _ U h hL hU hR hh1 hhN => ?_⟩
  have hh : (0 : ℝ) < h := by exact_mod_cast hh1
  rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact H L U h hL hU hR hh1 hhN

/-! ### Auxiliary facts -/

private lemma toReal_pos (d : Dim) : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]

private lemma exchangeDensity_pos (d : Dim) : 0 < exchangeDensity d.toNat :=
  (exchange_density_tendsto d.toNat (by have := dim_two_le d; omega)).2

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

/-- The lower bound for the doping energy of the projected model, for densities below the optimal one. -/
private lemma torusY_lower (d : Dim) (c η : ℝ) (hc : 0 < c) (hc' : c < rhoStar d) (hη : 0 < η) :
    ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U →
      R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L → h ≤ torusSites d L →
      |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ δ₀ →
      theta d ^ (d.toReal / (d.toReal + 2)) * kappa d - η ≤ polaronR d U ^ 2 * torusY d L U h / h := by
  obtain ⟨R₀, M₀, δ₀, hR₀, hM₀, hδ₀, H⟩ := phase_lower d c η hc hc' hη
  refine ⟨R₀, M₀, δ₀, hR₀, hM₀, hδ₀, fun L _ U h hL hU hR hM hh hdens => ?_⟩
  obtain ⟨Φ, hsupp, hnorm, hen⟩ := exists_tj_minimizer d L (exchangeJ U) h hh
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have herr : 0 ≤ δ₀ * exchangeJ U * (L : ℝ) ^ d.toNat := by positivity
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨-, -, -, -, p, -, -, hp, -, hE, -, -⟩ := H L U h 1 (fun _ => Φ) (fun _ => 0) hL hU hR hM hh hdens
    (fun _ => by simpa using hsupp) (by simpa using hnorm) (by simpa [hnorm, hen] using herr)
    (by simpa [hen] using herr) (by simpa using mul_nonneg hδ₀.le hh0)
  have ha := exchangeDensity_pos d
  obtain ⟨hρ, hκ⟩ := rhoStar_pos d ha
  have hd := toReal_pos d
  rw [energy_in_q d ha c p hc hp] at hE
  have hmin := energy_min d (p * rhoStar d / c) (by positivity)
  have h1 : theta d ^ (d.toReal / (d.toReal + 2)) * kappa d ≤
      kappa d * (d.toReal * theta d * (p * rhoStar d / c) ^ (-(2 / d.toReal)) + 2 * (p * rhoStar d / c)) /
        (d.toReal + 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = kappa d * (theta d ^ (d.toReal / (d.toReal + 2)) * (d.toReal + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin hκ.le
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

theorem energy_bounds (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar d)
    (S : ScalingSequence d c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, theta d ^ (d.toReal / (d.toReal + 2)) * kappa d - ε ≤ S.scaledEnergy m n ∧
      S.scaledEnergy m n ≤ kappa d + ε := by
  obtain ⟨R₁, M₁, δ₁, -, -, hδ₁, H₁⟩ := torusY_lower d c (ε / 2) hc hc' (by positivity)
  obtain ⟨R₂, M₂, δ₂, -, -, hδ₂, H₂⟩ := torusY_upper d c (ε / 2) hc hc' (by positivity)
  obtain ⟨R₃, -, H₃⟩ := doping_energies_close d (ε / 2) (by positivity)
  filter_upwards [eventually_scaling d hc S.R_tendsto S.LR_tendsto S.density_tendsto R₁ M₁ δ₁ hδ₁,
    eventually_scaling d hc S.R_tendsto S.LR_tendsto S.density_tendsto R₂ M₂ δ₂ hδ₂,
    S.R_tendsto.eventually_ge_atTop R₃] with n h1 h2 h3
  have : NeZero (S.L n) := S.ne n
  have k1 := H₁ (S.L n) (S.U n) (S.h n) (S.even_size n) (S.U_pos n) h1.1 h1.2.1 (S.h_le n) h1.2.2.1
  have k2 := H₂ (S.L n) (S.U n) (S.h n) (S.even_size n) (S.U_pos n) h2.1 h2.2.1 (S.h_le n) h2.2.2.1
  have k3 := abs_le.mp (H₃ (S.L n) (S.U n) (S.h n) (S.even_size n) (S.U_pos n) h3 h1.2.2.2 (S.h_le n))
  cases m with
  | hubbard =>
    change _ ≤ polaronR d (S.U n) ^ 2 * torusX d (S.L n) (S.U n) (S.h n) / S.h n ∧
      polaronR d (S.U n) ^ 2 * torusX d (S.L n) (S.U n) (S.h n) / S.h n ≤ _
    constructor <;> linarith [k3.1, k3.2]
  | tJ =>
    change _ ≤ polaronR d (S.U n) ^ 2 * torusY d (S.L n) (S.U n) (S.h n) / S.h n ∧
      polaronR d (S.U n) ^ 2 * torusY d (S.L n) (S.U n) (S.h n) / S.h n ≤ _
    constructor <;> linarith

theorem energy_liminf_limsup (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar d)
    (S : ScalingSequence d c) :
    theta d ^ (d.toReal / (d.toReal + 2)) * kappa d ≤ liminf (S.scaledEnergy m) atTop ∧
    liminf (S.scaledEnergy m) atTop ≤ limsup (S.scaledEnergy m) atTop ∧
    limsup (S.scaledEnergy m) atTop ≤ kappa d := by
  have H := energy_bounds d m c hc hc' S
  have hup : atTop.IsBoundedUnder (· ≤ ·) (S.scaledEnergy m) :=
    ⟨_, eventually_map.mpr ((H 1 one_pos).mono fun _ hn => hn.2)⟩
  have hlo : atTop.IsBoundedUnder (· ≥ ·) (S.scaledEnergy m) :=
    ⟨_, eventually_map.mpr ((H 1 one_pos).mono fun _ hn => hn.1)⟩
  refine ⟨le_of_forall_sub_le fun ε hε => ?_, liminf_le_limsup hup hlo, le_of_forall_pos_le_add fun ε hε => ?_⟩
  · exact le_liminf_of_le hup.isCoboundedUnder_ge ((H ε hε).mono fun _ hn => hn.1)
  · exact limsup_le_of_le hlo.isCoboundedUnder_le ((H ε hε).mono fun _ hn => hn.2)

/-- The bounds of Theorem 1.2 (i) hold uniformly for large `R` and `L / R`, and for `δ R^d` close to `c`. -/
theorem energy_bounds_uniform (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar d)
    (ε : ℝ) (hε : 0 < ε) : ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ),
      IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L → 1 ≤ h → h ≤ torusSites d L →
      |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ δ₀ →
      theta d ^ (d.toReal / (d.toReal + 2)) * kappa d - ε ≤ polaronR d U ^ 2 * dopingEnergy m d L U h / h ∧
        polaronR d U ^ 2 * dopingEnergy m d L U h / h ≤ kappa d + ε := by
  obtain ⟨R₁, M₁, δ₁, hR₁, hM₁, hδ₁, H₁⟩ := torusY_lower d c (ε / 2) hc hc' (by positivity)
  obtain ⟨R₂, M₂, δ₂, -, -, hδ₂, H₂⟩ := torusY_upper d c (ε / 2) hc hc' (by positivity)
  obtain ⟨R₃, -, H₃⟩ := doping_energies_close d (ε / 2) (by positivity)
  refine ⟨max R₁ (max R₂ R₃), max M₁ M₂, min δ₁ δ₂, lt_max_of_lt_left hR₁, lt_max_of_lt_left hM₁, lt_min hδ₁ hδ₂, ?_⟩
  intro L _ U h hL hU hR hM hh1 hh hdens
  have hR0 : 0 ≤ polaronR d U := (hR₁.le.trans (le_max_left _ _)).trans hR
  have k1 := H₁ L U h hL hU ((le_max_left _ _).trans hR)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hR0).trans hM) hh (hdens.trans (min_le_left _ _))
  have k2 := H₂ L U h hL hU (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hR0).trans hM) hh (hdens.trans (min_le_right _ _))
  have k3 := abs_le.mp (H₃ L U h hL hU (((le_max_right _ _).trans (le_max_right _ _)).trans hR) hh1 hh)
  cases m with
  | hubbard =>
    change _ ≤ polaronR d U ^ 2 * torusX d L U h / h ∧ polaronR d U ^ 2 * torusX d L U h / h ≤ _
    constructor <;> linarith [k3.1, k3.2]
  | tJ =>
    change _ ≤ polaronR d U ^ 2 * torusY d L U h / h ∧ polaronR d U ^ 2 * torusY d L U h / h ≤ _
    constructor <;> linarith

/-- Theorem 1.2 (i) with the thermodynamic limit first. -/
theorem energy_bounds_iterated (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) (hc' : c < rhoStar d)
    (δ U : ℕ → ℝ) (hδ : ∀ k, 0 < δ k ∧ δ k < 1) (hU : ∀ k, 0 < U k)
    (hR : Tendsto (fun k => polaronR d (U k)) atTop atTop)
    (hdens : Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (𝓝 c)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ p : ℕ × ℕ in densityLimit d (δ k),
      theta d ^ (d.toReal / (d.toReal + 2)) * kappa d - ε ≤
        polaronR d (U k) ^ 2 * dopingEnergy m d (2 * p.1 + 4) (U k) p.2 / p.2 ∧
      polaronR d (U k) ^ 2 * dopingEnergy m d (2 * p.1 + 4) (U k) p.2 / p.2 ≤ kappa d + ε := by
  obtain ⟨R₀, M₀, δ₀, hR₀, hM₀, hδ₀, H⟩ := energy_bounds_uniform d m c hc hc' ε hε
  have hclose : ∀ᶠ k in atTop, |δ k * polaronR d (U k) ^ d.toReal - c| < δ₀ := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hdens δ₀ hδ₀
  filter_upwards [hclose, hR.eventually_ge_atTop R₀] with k h1 h2
  have hadm := InfiniteVolume.eventually_admissible d (C := 0) (hδ k).1 (hδ k).2 (hδ k).2
  have hden : ∀ᶠ p : ℕ × ℕ in densityLimit d (δ k),
      |holeDensity d (2 * p.1 + 4) p.2 * polaronR d (U k) ^ d.toReal - c| < δ₀ :=
    ((((InfiniteVolume.density_tendsto d (δ k)).mul_const _).sub_const c).abs).eventually (gt_mem_nhds h1)
  have hsize : ∀ᶠ p : ℕ × ℕ in densityLimit d (δ k), M₀ * polaronR d (U k) ≤ p.1 :=
    (tendsto_natCast_atTop_atTop.comp (InfiniteVolume.size_tendsto d (δ k))).eventually_ge_atTop _
  filter_upwards [hadm, hden, hsize] with p a1 a2 a3
  refine H _ (U k) p.2 (InfiniteVolume.isEven_size _) (hU k) h2 (a3.trans ?_) a1.1 a1.2.1 a2.le
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) p.1]

/-- States of almost the energy `κ` have a fraction `p` almost between the two solutions. -/
private lemma fraction_between (d : Dim) (c η : ℝ) (hc : 0 < c) (hη : 0 < η) : ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ, 0 < p →
    theta d * weylK d.toNat * (c / p) ^ (2 / d.toReal) + exchangeDensity d.toNat * p / c ≤ kappa d + s →
      qMinus d * (c / rhoStar d) - η ≤ p ∧ p ≤ qPlus d * (c / rhoStar d) + η := by
  have ha := exchangeDensity_pos d
  obtain ⟨hρ, hκ⟩ := rhoStar_pos d ha
  have hd := toReal_pos d
  obtain ⟨s, hs, H⟩ := q_between d (η * (rhoStar d / c)) (by positivity)
  refine ⟨kappa d * s / (d.toReal + 2), by positivity, fun p hp hE => ?_⟩
  rw [energy_in_q d ha c p hc hp] at hE
  have hE' : kappa d * (d.toReal * theta d * (p * rhoStar d / c) ^ (-(2 / d.toReal)) + 2 * (p * rhoStar d / c)) ≤
      kappa d * (d.toReal + 2 + s) := by
    rw [div_le_iff₀ (by positivity)] at hE
    refine hE.trans_eq ?_
    field_simp
  obtain ⟨h1, h2⟩ := H (p * rhoStar d / c) (by positivity) (le_of_mul_le_mul_left hE' hκ)
  have hr : 0 < c / rhoStar d := by positivity
  have e1 : p * rhoStar d / c * (c / rhoStar d) = p := by field_simp
  have e2 : η * (rhoStar d / c) * (c / rhoStar d) = η := by field_simp
  have k1 := mul_le_mul_of_nonneg_right h1 hr.le
  have k2 := mul_le_mul_of_nonneg_right h2 hr.le
  rw [e1, sub_mul, e2] at k1
  rw [e1, add_mul, e2] at k2
  exact ⟨k1, k2⟩

theorem fraction_bounds (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c)
    (hc' : c < rhoStar d / qPlus d) (S : GroundSequence d m) (ω : LocalFamily d.toNat)
    (hR : Tendsto (fun n => polaronR d (S.U n)) atTop atTop)
    (hLR : Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop)
    (hdens : Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop (𝓝 c))
    (hω : LocalTendsto S.family ω) :
    ∃ p : ℝ, qMinus d * (c / rhoStar d) ≤ p ∧ p ≤ qPlus d * (c / rhoStar d) ∧ qPlus d * (c / rhoStar d) < 1 ∧
      IsCoexistenceMixture d p ω := by
  obtain ⟨hρ, hκ⟩ := rhoStar_pos d (exchangeDensity_pos d)
  obtain ⟨-, hq0, -, hq1⟩ := q_roots d
  have hqp : 0 < qPlus d := by linarith
  have hcρ : c < rhoStar d := hc'.trans (div_lt_self hρ hq1)
  have hhi : qPlus d * (c / rhoStar d) < 1 := by
    rw [lt_div_iff₀ hqp] at hc'
    rw [← mul_div_assoc, div_lt_one hρ]
    linarith
  obtain ⟨U₀, C, hU₀, hC, hens⟩ := ground_ensemble d m
  suffices H : ∃ p : ℝ, qMinus d * (c / rhoStar d) ≤ p ∧ p ≤ qPlus d * (c / rhoStar d) ∧
      IsCoexistenceMixture d p ω by
    obtain ⟨p, h1, h2, h3⟩ := H
    exact ⟨p, h1, h2, hhi, h3⟩
  refine mixture_of_splits_approx d _ _ (by positivity) hhi ω fun η T hη => ?_
  obtain ⟨s, hs, hfrac⟩ := fraction_between d c η hc hη
  -- the accuracy of the splitting
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ W ∈ T, (W.card : ℝ) ≤ B := by
    refine ⟨∑ W ∈ T, (W.card : ℝ) + 1,
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _), fun W hW => ?_⟩
    have := Finset.single_le_sum (f := fun W : Window d.toNat => (W.card : ℝ))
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
  obtain ⟨R₀, M₀, δ₀, -, -, hδ₀, hmain⟩ := phase_lower d c ε hc hcρ hε
  obtain ⟨R₃, M₃, δ₃, -, -, hδ₃, hupper⟩ := torusY_upper d c (s / 2) hc hcρ (by positivity)
  obtain ⟨R₁, -, hsmall⟩ := ensemble_error_small d C c δ₀ hC hc hδ₀
  obtain ⟨R₂, hR₂, hlarge⟩ := large_U_of_large_R d (max U₀ (3 * (C * B) / η))
  -- a large index
  have ev1 := hR.eventually_ge_atTop (max R₁ R₂)
  have ev2 := eventually_scaling d hc hR hLR hdens R₀ M₀ (min δ₀ (c / 2)) (lt_min hδ₀ (by positivity))
  have ev3 := eventually_scaling d hc hR hLR hdens R₃ M₃ δ₃ hδ₃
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
  have hRge1 : R₁ ≤ polaronR d (S.U n) := (le_max_left _ _).trans h1
  have hRge2 : R₂ ≤ polaronR d (S.U n) := (le_max_right _ _).trans h1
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
  have t2 : ‖S.family n W σ τ - (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
      ∑ x, ∑ i, windowMat (Φ i) x W σ τ‖ ≤ η / 3 := by
    refine (hwin W σ τ (h4 W hW)).trans (le_trans ?_ hCB)
    gcongr
    exact hB W hW
  have t3 : ‖(((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Φ i) x W σ τ -
      (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Ψ i) x W σ τ‖ ≤ η / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine norm_average_le _ _ fun x => ?_
    rw [norm_sub_rev]
    exact (hcmp x W σ τ (h4 W hW) ((hB W hW).trans hεB)).trans hε3
  calc _ = ‖(ω W σ τ - S.family n W σ τ) + (S.family n W σ τ - (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Φ i) x W σ τ) + ((((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Φ i) x W σ τ - (((S.L n : ℕ) : ℂ) ^ d.toNat)⁻¹ *
          ∑ x, ∑ i, windowMat (Ψ i) x W σ τ)‖ := by congr 1; ring
    _ ≤ η / 3 + η / 3 + η / 3 := norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t3)
    _ = η := by ring

/-- Theorem 1.2 (ii) with the thermodynamic limit first. -/
theorem fraction_bounds_iterated (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c)
    (hc' : c < rhoStar d / qPlus d) (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat)
    (hk : ∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k))
    (hR : Tendsto (fun k => polaronR d (U k)) atTop atTop)
    (hdens : Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (𝓝 c)) (hω : LocalTendsto ω ω') :
    ∃ p : ℝ, qMinus d * (c / rhoStar d) ≤ p ∧ p ≤ qPlus d * (c / rhoStar d) ∧ qPlus d * (c / rhoStar d) < 1 ∧
      IsCoexistenceMixture d p ω' := by
  have e : ∀ q c : ℝ, q / rhoStar d * c = q * (c / rhoStar d) := fun q c => by ring
  have H := iterated_of_joint d (rhoStar d / qPlus d) (qMinus d / rhoStar d) (qPlus d / rhoStar d)
    (fun m c S ω h1 h2 h3 h4 h5 h6 => by
      simpa only [e] using fraction_bounds d m c h1 h2 S ω h3 h4 h5 h6)
    m c δ U ω ω' hc hc' hk hR hdens hω
  simpa only [e] using H

end HubbardDoping
