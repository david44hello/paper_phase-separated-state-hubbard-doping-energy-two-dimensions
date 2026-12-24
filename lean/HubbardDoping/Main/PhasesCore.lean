-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseSplit
import Mathlib

/-! # The splitting into two phases, with all readings

The proof of `phase_split` for any density `c`, once the energy has an upper bound of the right order. The result
keeps the readings of the singlet density, the kinetic energy and the exchange energy of the measured ensemble. -/

@[expose] public section

noncomputable section

namespace HubbardDoping.PhasesAux

open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Split
open scoped BigOperators

/-- Larger constants give stronger conditions on the parameters. -/
lemma goodParams_mono {a c η c₁ c₂ c₃ c₄ c₅ c₆ c₆' c₇ c₈ cl τ ε₀ θ σ δ₀ : ℝ} {K q : ℕ} (h : c₆ ≤ c₆') (hc : 0 < c)
    (hc₂ : 0 < c₂) (hc₈ : 0 < c₈) (hp : GoodParams a c η c₁ c₂ c₃ c₄ c₅ c₆' c₇ c₈ cl τ ε₀ θ σ δ₀ K q) :
    GoodParams a c η c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ cl τ ε₀ θ σ δ₀ K q := by
  have h1 := hp.ε_pos
  have h2 := hp.θ_pos
  have h3 := hp.σ_pos
  have h4 := hp.δ_pos
  refine { hp with
    ε_cut := le_trans ?_ hp.ε_cut
    θ_cut := le_trans ?_ hp.θ_cut
    K_cut := le_trans ?_ hp.K_cut
    σ_cut := le_trans ?_ hp.σ_cut
    δ_cut := le_trans ?_ hp.δ_cut } <;> gcongr

/-- The kinetic form and the exchange deficit of an ensemble together. -/
lemma ensemble_sum {d L : ℕ} [NeZero L] (hL : 3 ≤ L) {J B : ℝ} {h n : ℕ}
    {Φ : Fin n → TJConf (Site d L) → ℂ} {k : Fin n → ℕ}
    (hsupp : ∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) (hn : ∑ ω, nsq (Φ ω) = 1)
    (hE : (∑ ω, (qf (tjMat (stdSign _) (torusGraph d L) J) (Φ ω) + 2 * d * k ω * nsq (Φ ω))) ≤ B) :
    (∑ ω, kin (stdSign _) (torusGraph d L) (Φ ω)) - 2 * d * h -
        J * ∑ ω, qf (exchangeMat (torusGraph d L)) (Φ ω) ≤ B := by
  refine le_trans (le_of_eq ?_) hE
  have : ∀ ω, qf (tjMat (stdSign _) (torusGraph d L) J) (Φ ω) + 2 * d * k ω * nsq (Φ ω) =
      kin (stdSign _) (torusGraph d L) (Φ ω) - 2 * d * h * nsq (Φ ω) -
        J * qf (exchangeMat (torusGraph d L)) (Φ ω) := fun ω => by
    rw [qf_tj hL _ J _ (hsupp ω)]; push_cast; ring
  simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hn, mul_one]

section Volumes

variable {D L l n : ℕ} [NeZero L] {η p : ℝ} {Ψ : Fin n → TJConf (Site D L) → ℂ}
  {low : Fin n → Finset (Fin D → Fin (L + 1))}

/-- The volume of the cells of the first kind. -/
lemma low_vol (H : IsPhaseSplit D L l η p Ψ low) :
    ∑ ω, ∑ i ∈ low ω, cellVol l Ψ ω i = p * (L : ℝ) ^ D := by
  classical
  rw [← H.frac]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [sum_site_cell_const l fun i => if i ∈ low ω then nsq (Ψ ω) else 0,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ low ω)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬i ∈ low ω), add_zero, Finset.filter_univ_mem]
  · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]; rfl
  · intro i hi
    rw [ite_eq_right (Finset.mem_filter.mp hi).2, mul_zero]

omit [NeZero L] in
lemma split_dsum (low : Fin n → Finset (Fin D → Fin (L + 1))) (f : Fin n → (Fin D → Fin (L + 1)) → ℝ) :
    dsum f = ∑ ω, ∑ i ∈ low ω, f ω i + ∑ ω, ∑ i ∈ (low ω)ᶜ, f ω i := by
  classical
  unfold dsum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => (Finset.sum_add_sum_compl _ _).symm

lemma high_vol (H : IsPhaseSplit D L l η p Ψ low) :
    ∑ ω, ∑ i ∈ (low ω)ᶜ, cellVol l Ψ ω i = (1 - p) * (L : ℝ) ^ D := by
  have h1 := split_dsum low (cellVol l Ψ)
  rw [dsum_cellVol l Ψ H.norm, low_vol H] at h1
  linarith

omit [NeZero L] in
lemma part_le_dsum (S : Fin n → Finset (Fin D → Fin (L + 1))) {f : Fin n → (Fin D → Fin (L + 1)) → ℝ}
    (hf : ∀ ω i, 0 ≤ f ω i) : ∑ ω, ∑ i ∈ S ω, f ω i ≤ dsum f :=
  Finset.sum_le_sum fun ω _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf ω i

/-- The singlets of all cells. -/
lemma singlets_le (H : IsPhaseSplit D L l η p Ψ low) :
    ∑ ω, ∑ i, cellSinglets l i (Ψ ω) ≤ (exchangeDensity D * (1 - p) + 2 * η) * (L : ℝ) ^ D := by
  have h1 := split_dsum low fun ω i => cellSinglets l i (Ψ ω)
  have h2 := (abs_le.mp H.high_singlets).1
  have h3 := H.low_singlets
  have h4 : ∑ ω, ∑ i ∈ (low ω)ᶜ, (exchangeDensity D * cellCard D L l i * nsq (Ψ ω) - cellSinglets l i (Ψ ω)) =
      exchangeDensity D * ((1 - p) * (L : ℝ) ^ D) - ∑ ω, ∑ i ∈ (low ω)ᶜ, cellSinglets l i (Ψ ω) := by
    rw [← high_vol H, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold cellVol; ring
  rw [h4] at h2
  unfold dsum at h1
  rw [h1]
  linarith

/-- The total deficit of the readings is determined by the fraction `p`. -/
lemma readings_deficit {e τ : ℝ} (ha : 0 ≤ exchangeDensity D) (H : IsPhaseSplit D L l η p Ψ low)
    (r : Fin n → (Fin D → Fin (L + 1)) → ℝ) (hr : ∀ ω i, 0 ≤ r ω i) (he : 0 ≤ e) (heτ : e ≤ τ)
    (hcell : ∀ ω i, cellSinglets l i (Ψ ω) ≤ (exchangeDensity D + e) * cellVol l Ψ ω i)
    (hR : errR (cellVol l Ψ) (fun ω i => cellSinglets l i (Ψ ω)) r ≤ τ * (L : ℝ) ^ D) :
    ∑ ω, ∑ x : Site D L, max 0 (exchangeDensity D - r ω (torCell l x)) * nsq (Ψ ω) ≤
      (exchangeDensity D * p + η + 2 * τ) * (L : ℝ) ^ D := by
  set a := exchangeDensity D with hadef
  have ht := cellVol_nonneg l Ψ
  have h1 : ∑ ω, ∑ x : Site D L, max 0 (a - r ω (torCell l x)) * nsq (Ψ ω) =
      dsum fun ω i => cellVol l Ψ ω i * max 0 (a - r ω i) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [sum_site_cell_const l fun i => max 0 (a - r ω i) * nsq (Ψ ω)]
    exact Finset.sum_congr rfl fun i _ => by unfold cellVol; ring
  rw [h1, split_dsum low]
  have h2 : ∑ ω, ∑ i ∈ low ω, cellVol l Ψ ω i * max 0 (a - r ω i) ≤ a * (p * (L : ℝ) ^ D) := by
    rw [← low_vol H, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (max_le ha (by linarith [hr ω i])) (ht ω i)
  have h3 : ∑ ω, ∑ i ∈ (low ω)ᶜ, cellVol l Ψ ω i * max 0 (a - r ω i) ≤
      ∑ ω, ∑ i ∈ (low ω)ᶜ, (a * cellCard D L l i * nsq (Ψ ω) - cellSinglets l i (Ψ ω)) +
        (∑ ω, ∑ i ∈ (low ω)ᶜ, e * cellVol l Ψ ω i +
          ∑ ω, ∑ i ∈ (low ω)ᶜ, |cellSinglets l i (Ψ ω) - r ω i * cellVol l Ψ ω i|) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have g1 := ht ω i
    have g2 := hcell ω i
    have g3 := le_abs_self (cellSinglets l i (Ψ ω) - r ω i * cellVol l Ψ ω i)
    have g4 := abs_nonneg (cellSinglets l i (Ψ ω) - r ω i * cellVol l Ψ ω i)
    have g5 : a * cellCard D L l i * nsq (Ψ ω) = a * cellVol l Ψ ω i := by unfold cellVol; ring
    have g6 := mul_nonneg he g1
    rw [g5]
    rcases le_total 0 (a - r ω i) with hh | hh
    · rw [max_eq_right hh]; nlinarith
    · rw [max_eq_left hh]; nlinarith
  have h4 : ∑ ω, ∑ i ∈ (low ω)ᶜ, e * cellVol l Ψ ω i ≤ e * (L : ℝ) ^ D := by
    refine (part_le_dsum _ fun ω i => mul_nonneg he (ht ω i)).trans (le_of_eq ?_)
    rw [dsum_mul, dsum_cellVol l Ψ H.norm]
  have h5 : ∑ ω, ∑ i ∈ (low ω)ᶜ, |cellSinglets l i (Ψ ω) - r ω i * cellVol l Ψ ω i| ≤ τ * (L : ℝ) ^ D :=
    (part_le_dsum _ fun ω i => abs_nonneg _).trans hR
  have h6 : e * (L : ℝ) ^ D ≤ τ * (L : ℝ) ^ D := by gcongr
  have h7 := (abs_le.mp H.high_singlets).2
  linarith

lemma frac_le_one (H : IsPhaseSplit D L l η p Ψ low) : p ≤ 1 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : 0 ≤ ∑ ω, ∑ i ∈ (low ω)ᶜ, cellVol l Ψ ω i :=
    Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun i _ => cellVol_nonneg l Ψ ω i
  rw [high_vol H] at h1
  have := (mul_nonneg_iff_of_pos_right (by positivity : 0 < (L : ℝ) ^ D)).mp h1
  linarith

end Volumes

/-- The leakage of the readings into the holes, in units of `P R²` with `P = J N`. -/
lemma leak_small {D l q : ℕ} {R P c c₅ c₈ σ τ E kΦ H : ℝ} (hR : 0 < R) (hP : 0 ≤ P) (hl : 1 ≤ l) (hD : 1 ≤ D)
    (hc : 0 < c) (hc₅ : 0 < c₅) (hc₈ : 0 < c₈) (hE : 1 ≤ E) (hσ : 0 < σ)
    (h2 : (l : ℝ) ^ (D + 1) / R ^ 2 ≤ σ) (hσ' : 8 * E * c₅ * (c₈ * c) * σ ≤ τ) (hq : c₅ / q ≤ τ)
    (hk : kΦ ≤ 2 * (c₈ * c) * P) (hH : H ≤ 4 * c * (P * R ^ 2)) :
    c₅ * (l : ℝ) ^ 2 * kΦ + c₅ / q * H ≤ (1 + 4 * c) * τ * (R ^ 2 * P) := by
  have h3 := side_sq hl hD h2
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : 8 * 1 * c₅ * (c₈ * c) * σ ≤ 8 * E * c₅ * (c₈ * c) * σ := by gcongr
  have hτ : 0 ≤ τ := le_trans (by positivity) hq
  have h5 : 2 * (c₅ * (c₈ * c) * σ) ≤ τ := by
    have : 0 ≤ c₅ * (c₈ * c) * σ := by positivity
    linarith
  calc c₅ * (l : ℝ) ^ 2 * kΦ + c₅ / q * H
      ≤ c₅ * (l : ℝ) ^ 2 * (2 * (c₈ * c) * P) + c₅ / q * (4 * c * (P * R ^ 2)) := by gcongr
    _ ≤ c₅ * (σ * R ^ 2) * (2 * (c₈ * c) * P) + τ * (4 * c * (P * R ^ 2)) := by gcongr
    _ = 2 * (c₅ * (c₈ * c) * σ) * (R ^ 2 * P) + 4 * c * τ * (R ^ 2 * P) := by ring
    _ ≤ τ * (R ^ 2 * P) + 4 * c * τ * (R ^ 2 * P) := by gcongr
    _ = _ := by ring

/-- An almost minimizing ensemble at scaled hole density `c` splits into two kinds of cells. The readings `r` of the
singlet density are small near the holes, their deficit is given by the fraction `p` of the first kind, and the energy is
the kinetic energy of the new ensemble and the exchange energy `a p` per site. -/
theorem split_core (d : Dim) (c₈ c : ℝ) (hc₈ : 0 < c₈) (hc : 0 < c) : ∃ pmin : ℝ, 0 < pmin ∧
    ∀ η : ℝ, 0 < η → ∃ R₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < δ₀ ∧ δ₀ ≤ η ∧ δ₀ ≤ c / 2 ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (h n : ℕ) (Φ : Fin n → TJConf (Site d.toNat L) → ℂ) (k : Fin n → ℕ),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → 100 * polaronR d U ≤ L →
        |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ δ₀ →
        eTJ (torusGraph d.toNat L) (exchangeJ U) h ≤ -(exchangeJ U * exMax (torusGraph d.toNat L)) -
          2 * d.toNat * h + c₈ * c * (exchangeJ U * (L : ℝ) ^ d.toNat) →
        (∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) → ∑ ω, nsq (Φ ω) = 1 →
        (∑ ω, qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω)) ≤
          ∑ ω, eTJ (torusGraph d.toNat L) (exchangeJ U) (h + k ω) * nsq (Φ ω) +
            δ₀ * exchangeJ U * (L : ℝ) ^ d.toNat →
        (∑ ω, (qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω) +
            2 * d.toNat * k ω * nsq (Φ ω))) ≤
          eTJ (torusGraph d.toNat L) (exchangeJ U) h + δ₀ * exchangeJ U * (L : ℝ) ^ d.toNat →
        (∑ ω, k ω * nsq (Φ ω)) ≤ δ₀ * h →
        ∃ (l n' : ℕ) (Ψ : Fin n' → TJConf (Site d.toNat L) → ℂ) (r : Fin n' → (Fin d.toNat → Fin (L + 1)) → ℝ)
          (low : Fin n' → Finset (Fin d.toNat → Fin (L + 1))) (p : ℝ),
          1 / η ≤ l ∧ (l : ℝ) ≤ η * L ∧ pmin ≤ p ∧ p ≤ 1 ∧
          IsPhaseSplit d.toNat L l η p Ψ low ∧
          (∀ (x : Site d.toNat L) (W : Window d.toNat) (σ τ : W → Fin 2),
            (Function.Injective fun i : W => toTorus L i.1) → (W.card : ℝ) ≤ 1 / η →
            ‖∑ ω, windowMat (Ψ ω) x W σ τ - ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤ η) ∧
          (∀ ω i, 0 ≤ r ω i) ∧
          (h : ℝ) ≤ ∑ ω, ∑ x, vacProb x (Ψ ω) ∧
          (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) ≤
            η * (polaronR d U ^ 2 * (exchangeJ U * (L : ℝ) ^ d.toNat)) ∧
          (∑ ω, ∑ x : Site d.toNat L, max 0 (exchangeDensity d.toNat - r ω (torCell l x)) * nsq (Ψ ω)) ≤
            (exchangeDensity d.toNat * p + η) * (L : ℝ) ^ d.toNat ∧
          (∑ ω, kin (stdSign _) (torusGraph d.toNat L) (Ψ ω)) +
              exchangeDensity d.toNat * p * (exchangeJ U * (L : ℝ) ^ d.toNat) ≤
            eTJ (torusGraph d.toNat L) (exchangeJ U) h + exchangeJ U * exMax (torusGraph d.toNat L) +
              2 * d.toNat * h + η * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
  have hD : 2 ≤ d.toNat := by cases d <;> norm_num [Dim.toNat]
  have hD1 : 1 ≤ d.toNat := by omega
  have hD23 : d.toNat = 2 ∨ d.toNat = 3 := by cases d <;> simp [Dim.toNat]
  obtain ⟨-, ha⟩ := exchange_density_tendsto d.toNat hD1
  obtain ⟨c₁, hc₁, Hcell⟩ := cellSinglets_le d.toNat hD1
  obtain ⟨c₂, hc₂, Hsum⟩ := sum_cellSinglets d.toNat
  obtain ⟨c₃, hc₃, Hmax⟩ := torus_exMax d.toNat hD1
  obtain ⟨c₄, hc₄, Hmix⟩ := mixed_cells d.toNat
  obtain ⟨c₅, hc₅, Hmeas⟩ := measured_ensemble d.toNat hD
  obtain ⟨c₆, hc₆, Hsmall⟩ := small_cells d.toNat hD
  obtain ⟨c₇, hc₇, Hvol⟩ := volume_sum d.toNat hD
  obtain ⟨b, hb, hb1, hbg⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ 40 * (c₇ * c₈) * b ≤ 1 := by
    refine ⟨min 1 (1 / (40 * (c₇ * c₈))), by positivity, min_le_left _ _, ?_⟩
    calc 40 * (c₇ * c₈) * min 1 (1 / (40 * (c₇ * c₈))) ≤ 40 * (c₇ * c₈) * (1 / (40 * (c₇ * c₈))) := by
          gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have hcl : 0 < (b / 2) ^ d.toNat / (8 * c₇) := by positivity
  refine ⟨(b / 2) ^ d.toNat / (8 * c₇) * c, by positivity, ?_⟩
  intro η₀ hη₀
  obtain ⟨η, hηdef⟩ : ∃ η, η = η₀ / (4 + 4 * c) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηη : η * (4 + 4 * c) = η₀ := by rw [hηdef]; field_simp
  have hη4 : 4 * η ≤ η₀ := by have := mul_pos hη hc; linarith
  obtain ⟨τ, ε₀, θ, σ, δ₀, K, q, hp'⟩ :=
    exists_params (c₇ := c₇) (exchangeDensity d.toNat) c₁ c₂ c₃ c₄ c₅ (max 1 c₆) hc hη hc₈ hcl
  have hp := goodParams_mono (le_max_right 1 c₆) hc hc₂ hc₈ hp'
  have hσ := hp.σ_pos
  have hσ1 : σ ≤ 1 := by linarith [hp.σ_one]
  have hτ := hp.τ_pos
  have hτη : 14 * τ ≤ η := hp.τ_η
  have hδτ : δ₀ ≤ τ := by linarith [hp.δ_τ]
  obtain ⟨R₁, hR₁, Hscale⟩ := exists_scale d.toNat hD23 hσ hσ1
  refine ⟨max R₁ (max (1 / σ) (2 / b)), δ₀,
    lt_of_lt_of_le hR₁ (le_max_left _ _), hp.δ_pos, by linarith, by linarith [hp.δ_c], ?_⟩
  intro L _ U h n Φ k hL hU hR hL100 hdens hup hsupp hn hE1 hE2 hk
  -- scales
  have hRp := polaronR_pos d hU
  have hJ := exchangeJ_pos hU
  have hJR := exchangeJ_mul d hU
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hN : (0 : ℝ) < (L : ℝ) ^ d.toNat := by positivity
  have hdens' : |(h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat - c| ≤ δ₀ := by
    have e : holeDensity d L h * polaronR d U ^ d.toReal =
        (h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat := by
      unfold holeDensity torusSites
      rw [toReal_eq, Real.rpow_natCast]; push_cast; ring
    rwa [e] at hdens
  clear hdens
  generalize exchangeJ U = J at *
  generalize polaronR d U = R at *
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hσR : 1 ≤ σ * R := by
    rw [← div_le_iff₀' hσ]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hbR : 2 ≤ b * R := by
    rw [← div_le_iff₀' hb]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hRL : R ≤ L := by linarith only [hL100, hRp]
  obtain ⟨N, hNdef⟩ : ∃ N, N = (L : ℝ) ^ d.toNat := ⟨_, rfl⟩
  rw [← hNdef] at hN hdens' hE1 hE2 hup
  have hP : 0 < J * N := by positivity
  have hPN : J * N * (R ^ d.toNat * R ^ 2) = N := by
    calc J * N * (R ^ d.toNat * R ^ 2) = J * (R ^ d.toNat * R ^ 2) * N := by ring
      _ = N := by rw [hJR, one_mul]
  have hNR : ∀ x : ℝ, 0 < x → 1 / x ≤ σ → N / x ≤ σ * N := fun x _ hx' => by
    rw [div_eq_mul_one_div, mul_comm]; gcongr
  -- the given ensemble
  obtain ⟨hh1, hh2, hh, hhR⟩ := hole_count hc (by linarith only [hp.δ_c]) hN hRp hPN hdens'
  obtain ⟨hKΦ, hXΦ, hk0, hHt⟩ := ensemble_facts hL3 hJ hsupp hn hup hE2
  have hsumE := ensemble_sum hL3 hsupp hn hE2
  obtain ⟨hHt1, hHt2⟩ := vac_count hk0 (Nat.cast_nonneg h) (by linarith only [hp.δ_one]) hk hhR
  rw [← hHt] at hHt1 hHt2
  -- cells and measurement
  obtain ⟨l, hl1, hlσ, hs1, hs2, hlR⟩ := Hscale R hR1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hlR' : (l : ℝ) ≤ R := hlR.trans (mul_le_of_le_one_left hRp.le hσ1)
  have hl100 : 100 * l ≤ L := by
    have : (100 : ℝ) * l ≤ L := by linarith only [hL100, hlR']
    exact_mod_cast this
  have hlL : l ≤ L := by omega
  obtain ⟨n', Ψ, H', r, m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
    Hmeas L l q n (stdSign _) Φ (fun ω => h + k ω) hl1 hl100 hp.q_one hsupp hn
  have hnΨ : ∑ ω, nsq (Ψ ω) = 1 := by
    have := m3 fun _ => 1
    simpa [hn] using this
  have hHΨ := m3 fun x => (x : ℝ)
  have hEΨ := m3 fun x => eTJ (torusGraph d.toNat L) J x
  obtain ⟨hKΦ2, hKΨ, hKK⟩ := final_kin hp hc hP.le hl1 hs1 hKΦ hHt2 (m4 θ hp.θ_pos)
  have hKΨ0 : 0 ≤ ∑ ω, kin (stdSign _) (torusGraph d.toNat L) (Ψ ω) :=
    Finset.sum_nonneg fun ω _ => kin_nonneg _ _
  -- the kinetic energy grows only slightly
  have hKK2 : ∑ ω, kin (stdSign _) (torusGraph d.toNat L) (Ψ ω) ≤
      ∑ ω, kin (stdSign _) (torusGraph d.toNat L) (Φ ω) + 2 * τ * (J * N) := by
    refine hKK.trans ?_
    have hθ := hp.θ_pos
    have g1 : 2 * (c₈ * c) * θ ≤ τ := by
      calc 2 * (c₈ * c) * θ = 1 * (2 * (c₈ * c)) * θ := by ring
        _ ≤ max 1 c₆ * (2 * (c₈ * c)) * θ := by gcongr; exact le_max_left _ _
        _ ≤ τ := hp'.θ_cut
    have g2 : (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ ≤ τ := by
      calc (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ
          ≤ 1 * ((1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) + c₂ + 1) * σ := by
            rw [one_mul]; gcongr; linarith
        _ ≤ max 1 c₆ * ((1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) + c₂ + 1) * σ := by
            gcongr; exact le_max_left _ _
        _ ≤ τ := hp'.σ_cut
    have g3 : 2 * (c₈ * c) * θ + (1 + 1 / θ) * (c₅ * q) ^ 2 * (4 * c) * σ ≤ 2 * τ := by linarith only [g1, g2]
    have := mul_le_mul_of_nonneg_right g3 hP.le
    linarith only [this]
  -- exchange sums
  have hSΨ : ∑ ω, ∑ i, cellSinglets l i (Ψ ω) ≤
      ∑ ω, qf (exchangeMat (torusGraph d.toNat L)) (Ψ ω) :=
    Finset.sum_le_sum fun ω _ => (Hsum L l (Ψ ω) hL3 hl1 hlL).1
  have hSΦ : ∑ ω, qf (exchangeMat (torusGraph d.toNat L)) (Φ ω) ≤
      ∑ ω, ∑ i, cellSinglets l i (Ψ ω) + c₂ * N / l := by
    rw [m5]
    refine (Finset.sum_le_sum fun ω _ => (Hsum L l (Φ ω) hL3 hl1 hlL).2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hn, mul_one, hNdef]
  have hNl := hNR l hl0 hlσ
  have hSΦ' : ∑ ω, qf (exchangeMat (torusGraph d.toNat L)) (Φ ω) ≤
      ∑ ω, ∑ i, cellSinglets l i (Ψ ω) + c₂ * σ * N := by
    refine hSΦ.trans ?_
    have : c₂ * (N / l) ≤ c₂ * (σ * N) := by gcongr
    rw [mul_div_assoc]; linarith only [this]
  -- excess energy after the measurement
  have hX := excess_transfer hJ.le hSΨ hSΦ' hKK
    (sum_qf_tj hL3 (stdSign _) J hsupp) ((sum_qf_tj hL3 (stdSign _) J m1).trans (by rw [hHΨ])) hE1
  rw [← hEΨ, ← Finset.sum_sub_distrib] at hX
  -- the three kinds of cells
  obtain ⟨ε, hε, hε2, hδ, hδ1, hδ2⟩ := threshold (D := d.toNat) hRp hp.ε_pos hp.ε_one K
  obtain ⟨q₂, hq₂, hm1, hm2⟩ := macro_side hl1 hlR'
  have hq4 : 4 * (l * q₂) ≤ L := by
    have : (4 : ℝ) * ((l * q₂ : ℕ) : ℝ) ≤ L := by linarith only [hm2, hL100, hRp]
    exact_mod_cast this
  have hA := Hsmall L l q₂ K n' J ε (stdSign _) Ψ H' hL3 hl1 hq₂ hq4 hp.K_one hJ.le hε m1 hnΨ
  rw [← hNdef] at hA
  have hA' := final_small hp hRp hN.le hc₆ hc₈ hc hJ hJR hm1 hm2 hε2 hX hKΨ hNl hA
  have hB' := final_leak hp hl1 hD1 hRp hN.le hPN hc hc₅ hc₈ hs2 hδ1 hKΦ2 hHt2
    (large_cells l hδ Ψ r m2) m7
  obtain ⟨hC1, hC2⟩ := final_mixed hp hRp hN.le hPN hc hc₄ hc₈ ha hs2 hδ1 hKΨ
    (Hmix L l n' _ (stdSign _) Ψ hL3 hl1 hlL hδ)
  have hE' : errR (cellVol l Ψ) (fun ω i => cellSinglets l i (Ψ ω)) r ≤ τ * N := by
    refine le_trans m6 ?_
    rw [← hNdef]
    exact mul_le_mul_of_nonneg_right hp.q_read hN.le
  have hcell : ∀ ω i, 0 ≤ cellSinglets l i (Ψ ω) ∧
      cellSinglets l i (Ψ ω) ≤ (exchangeDensity d.toNat + c₁ / l) * cellVol l Ψ ω i := fun ω i => by
    obtain ⟨g1, g2⟩ := Hcell L l i (Ψ ω) hL3 hl1 hlL
    refine ⟨g1, g2.trans (le_of_eq ?_)⟩
    unfold cellVol
    ring
  have he : c₁ / l ≤ τ := by
    refine le_trans ?_ hp.σ_cell
    rw [div_eq_mul_one_div]; gcongr
  have hLσ : 1 / (L : ℝ) ≤ σ := by
    rw [div_le_iff₀ hLpos]
    exact hσR.trans (by gcongr)
  have hmax := Hmax L hL3
  rw [← hNdef] at hmax
  have hall : dsum (fun ω i => exchangeDensity d.toNat * cellVol l Ψ ω i - cellSinglets l i (Ψ ω)) ≤
      (c₈ * c + 2 * τ) * N := by
    rw [dsum_deficit l _ Ψ hnΨ, ← hNdef]
    exact final_all hp hN.le hc₂ hc₃ hNl (hNR L hLpos hLσ) hXΦ hmax hSΦ
  have hvac : ∑ ω, ∑ x, vacProb x (Ψ ω) ≤ η * N := by
    simp_rw [fun ω => sum_vacProb _ (m1 ω)]
    exact hHΨ.trans_le (final_vac hp hc hN.le hσR hRp hD1 hPN hP.le hHt2)
  have hvac2 : (h : ℝ) ≤ ∑ ω, ∑ x, vacProb x (Ψ ω) := by
    simp_rw [fun ω => sum_vacProb _ (m1 ω)]
    rw [hHΨ]
    exact hHt1
  have hlarge : 2 * ((b / 2) ^ d.toNat / (8 * c₇)) * c * N ≤
      ∑ ω, ((Finset.univ.filter fun x : Site d.toNat L =>
        ε * Real.exp (-K) * Real.sqrt (nsq (Ψ ω)) < vacAmp (Ψ ω) x).card : ℝ) * nsq (Ψ ω) := by
    obtain ⟨m, f1, f2, f3, f4⟩ := box_side hb1 hRp hbR hRL
    refine volume_bound hRp hN.le hP.le hPN hb hb1 hbg hc₇ hc hc₈ (m := m) f3 f4
      (Finset.sum_nonneg fun ω _ => mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)) hδ2 hp.ε_vol
      (H := ∑ ω, (H' ω : ℝ) * nsq (Ψ ω)) ?_ hKΨ0 hKΨ ?_
    · rw [hHΨ]
      exact hh1.trans (by gcongr)
    · have := Hvol L m n' _ (stdSign _) Ψ H' hL3 f1 f2 hδ.le m1 hnΨ
      rwa [← hNdef] at this
  have hleak := leak_small (E := Real.exp K ^ 2 / ε₀ ^ 2) hRp hP.le hl1 hD1 hc hc₅ hc₈ (by
      rw [one_le_div (by have := hp.ε_pos; positivity)]
      have g1 : ε₀ ^ 2 ≤ 1 := pow_le_one₀ hp.ε_pos.le hp.ε_one
      have g2 : 1 ≤ Real.exp K ^ 2 := one_le_pow₀ (Real.one_le_exp (Nat.cast_nonneg K))
      linarith) hσ hs2 hp.σ_leak hp.q_read hKΦ2 hHt2
  subst hNdef
  obtain ⟨low, p, hsplit, hp1, hp2⟩ := isPhaseSplit_of l ha Ψ r m2 hnΨ hp.τ_pos.le hp.τ_η
    (by positivity) he hvac hcell hA' hB' hC1 hC2 hE' hall hlarge
  have hση : σ ≤ η := by linarith only [hp.σ_η]
  have hηη₀ : η ≤ η₀ := by linarith only [hη4, hη]
  refine ⟨l, n', Ψ, r, low, p, ?_, ?_, ?_, frac_le_one hsplit, ?_, fun x W σ' τ' hW hWc => ?_, m2, hvac2, ?_, ?_, ?_⟩
  · refine (one_div_le_one_div_of_le hη hηη₀).trans ?_
    rw [div_le_iff₀ hη]
    rw [div_le_iff₀ hl0] at hlσ
    refine hlσ.trans ?_
    rw [mul_comm]; gcongr
  · exact hlR.trans (by gcongr; exact hση.trans hηη₀)
  · linarith only [hp.τ_cl, hp2]
  · have hm : η * (L : ℝ) ^ d.toNat ≤ η₀ * (L : ℝ) ^ d.toNat := by gcongr
    exact ⟨hsplit.norm, hsplit.vac.trans hm, hsplit.frac, hsplit.low_singlets.trans hm,
      hsplit.high_singlets.trans hm⟩
  · refine ((m8 x W σ' τ' hW).trans (final_window hp hη hc₅ hl1 hD1 hlσ ?_)).trans hηη₀
    exact hWc.trans (one_div_le_one_div_of_le hη hηη₀)
  · refine m7.trans (hleak.trans ?_)
    gcongr
    nlinarith only [hτη, hηη, hη, hc, hτ]
  · refine (readings_deficit ha.le hsplit r m2 (by positivity) he (fun ω i => (hcell ω i).2) hE').trans ?_
    gcongr ?_ * _
    linarith only [hη4, hτη, hη]
  · have g1 := singlets_le hsplit
    have g2 := (abs_le.mp hmax).1
    have g3 : c₃ * (L : ℝ) ^ d.toNat / L ≤ c₃ * (σ * (L : ℝ) ^ d.toNat) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hNR L hLpos hLσ) hc₃.le
    have g4 := mul_le_mul_of_nonneg_right hp.σ_max hN.le
    have g5 : (exchangeDensity d.toNat * p - 2 * η - τ) * (L : ℝ) ^ d.toNat ≤
        exMax (torusGraph d.toNat L) - ∑ ω, qf (exchangeMat (torusGraph d.toNat L)) (Φ ω) := by
      linarith only [g1, g2, g3, g4, hSΦ']
    have g6 := mul_le_mul_of_nonneg_left g5 hJ.le
    have g7 : (4 * τ + 2 * η) * (J * (L : ℝ) ^ d.toNat) ≤ η₀ * (J * (L : ℝ) ^ d.toNat) := by
      gcongr
      linarith only [hη4, hτη, hη]
    have g8 : δ₀ * (J * (L : ℝ) ^ d.toNat) ≤ τ * (J * (L : ℝ) ^ d.toNat) := by gcongr
    linarith only [g6, g7, g8, hKK2, hsumE]

end HubbardDoping.PhasesAux
