-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Infinite
public import HubbardCoexistence.Phys.TheoremOne
public import HubbardCoexistence.Phys.PhaseSplit
public import HubbardDoping.Main.PhasesLimit
public import HubbardDoping.Main.PhasesUpper
public import HubbardDoping.Main.PhasesCore
public import HubbardDoping.Main.PhasesSharp

/-! # Two phases with sharp constants

The states of almost minimal energy split into cells with almost no singlets and cells with almost the maximal number of
singlets. The fraction `p` of the first kind enters the lower bound for the energy. -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardDoping.Body HubbardDoping.Spin
open HubbardDoping.Weyl (weylK)
open scoped BigOperators

/-- `mixture_of_splits` with bounds for the fraction that hold only up to the error `η`. -/
theorem mixture_of_splits_approx (d : Dim) (lo hi : ℝ) (h0 : 0 < lo) (h1 : hi < 1) (ω : LocalFamily d.toNat)
    (H : ∀ (η : ℝ) (T : Finset (Window d.toNat)), 0 < η →
      ∃ (L : ℕ) (_ : NeZero L) (l n : ℕ) (Ψ : Fin n → TJConf (Site d.toNat L) → ℂ)
        (low : Fin n → Finset (Fin d.toNat → Fin (L + 1))) (p : ℝ),
        1 / η ≤ l ∧ (l : ℝ) ≤ η * L ∧ lo - η ≤ p ∧ p ≤ hi + η ∧ IsPhaseSplit d.toNat L l η p Ψ low ∧
        ∀ W ∈ T, ∀ σ τ : W → Fin 2,
          ‖ω W σ τ - ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Ψ i) x W σ τ‖ ≤ η) :
    ∃ p : ℝ, lo ≤ p ∧ p ≤ hi ∧ IsCoexistenceMixture d p ω := by
  exact PhasesAux.mixture_of_splits_approx d lo hi h0 h1 ω H

/-- The upper bound for the doping energy of the projected model, for densities below the optimal one. -/
theorem torusY_upper (d : Dim) (c η : ℝ) (hc : 0 < c) (hc' : c < rhoStar d) (hη : 0 < η) :
    ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U →
      R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L → h ≤ torusSites d L →
      |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ δ₀ →
      polaronR d U ^ 2 * torusY d L U h / h ≤ kappa d + η := by
  exact PhasesAux.torusY_upper d c η hc hc' hη

/-- The splitting into two phases together with the lower bound for the energy in terms of the fraction `p`. -/
theorem phase_lower (d : Dim) (c η : ℝ) (hc : 0 < c) (hc' : c < rhoStar d) (hη : 0 < η) :
    ∃ R₀ M₀ δ₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ 0 < δ₀ ∧
      ∀ (L : ℕ) [NeZero L] (U : ℝ) (h n : ℕ) (Φ : Fin n → TJConf (Site d.toNat L) → ℂ) (k : Fin n → ℕ),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
        h ≤ torusSites d L → |holeDensity d L h * polaronR d U ^ d.toReal - c| ≤ δ₀ →
        (∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) → ∑ ω, nsq (Φ ω) = 1 →
        (∑ ω, qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω)) ≤
          ∑ ω, eTJ (torusGraph d.toNat L) (exchangeJ U) (h + k ω) * nsq (Φ ω) +
            δ₀ * exchangeJ U * (L : ℝ) ^ d.toNat →
        (∑ ω, (qf (tjMat (stdSign _) (torusGraph d.toNat L) (exchangeJ U)) (Φ ω) +
            2 * d.toNat * k ω * nsq (Φ ω))) ≤
          eTJ (torusGraph d.toNat L) (exchangeJ U) h + δ₀ * exchangeJ U * (L : ℝ) ^ d.toNat →
        (∑ ω, k ω * nsq (Φ ω)) ≤ δ₀ * h →
        ∃ (l n' : ℕ) (Ψ : Fin n' → TJConf (Site d.toNat L) → ℂ)
          (low : Fin n' → Finset (Fin d.toNat → Fin (L + 1))) (p : ℝ),
          1 / η ≤ l ∧ (l : ℝ) ≤ η * L ∧ 0 < p ∧ p ≤ 1 ∧
          theta d * weylK d.toNat * (c / p) ^ (2 / d.toReal) + exchangeDensity d.toNat * p / c ≤
            polaronR d U ^ 2 * torusY d L U h / h + η ∧
          IsPhaseSplit d.toNat L l η p Ψ low ∧
          ∀ (x : Site d.toNat L) (W : Window d.toNat) (σ τ : W → Fin 2),
            (Function.Injective fun i : W => toTorus L i.1) → (W.card : ℝ) ≤ 1 / η →
            ‖∑ ω, windowMat (Ψ ω) x W σ τ - ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤ η := by
  have hD1 : 1 ≤ d.toNat := by cases d <;> decide
  have ha := (exchange_density_tendsto d.toNat hD1).2
  have hκ := (rhoStar_pos d ha).2
  -- the upper bound for the energy, and the splitting with its readings
  obtain ⟨Ru, Mu, δu, hRu, hMu, hδu, Hup⟩ := torusY_upper d c 1 hc hc' one_pos
  obtain ⟨pmin, hpmin, Hcore⟩ := PhasesAux.split_core d (2 * (kappa d + 1)) c (by linarith) hc
  obtain ⟨m₁, m₂, hm₁, hm₂, Hm⟩ := PhasesAux.best_m d hc hpmin
  -- the parameters
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = PhasesAux.potConst d.toNat * m₂ ^ (1 + (d.toNat : ℝ) / 2) := ⟨_, rfl⟩
  have hpot := PhasesAux.potConst_pos d.toNat
  have hg₂0 : 0 < g₂ := by rw [hg₂]; positivity
  obtain ⟨ζ, hζ, hζ1, hζm, hζs⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ζ ≤ m₁ ∧ ζ * (c + g₂) ≤ c * η / 2 := by
    refine ⟨min (1 / 2) (min m₁ (c * η / 2 / (c + g₂))), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨S, hS⟩ : ∃ S, S = m₂ + 2 * g₂ / exchangeDensity d.toNat + 1 + 2 * m₂ / exchangeDensity d.toNat +
      (kappa d + 1) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨ξ, hξ, hξη, hξc, hξs⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ η ∧ ξ ≤ c / 2 ∧ ξ * S ≤ c * η / 2 := by
    refine ⟨min η (min (c / 2) (c * η / 2 / S)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ hS0]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε₀, C₁, hε₀, hC₁, Hkin⟩ := kinetic_lower d (max 1 (2 * m₂)) ζ (le_max_left _ _) hζ hζ1
  obtain ⟨Rc, δc, hRc, hδc, hδξ, hδc2, Hsplit⟩ := Hcore ξ hξ
  refine ⟨max (max Ru Rc) (1 / ε₀), max (max Mu 100) C₁, min δu δc,
    lt_of_lt_of_le hRu ((le_max_left _ _).trans (le_max_left _ _)),
    lt_of_lt_of_le hMu ((le_max_left _ _).trans (le_max_left _ _)), lt_min hδu hδc, ?_⟩
  intro L _ U h n Φ k hL hU hR hLR hhN hdens hsupp hn hE1 hE2 hk
  have hRp := Split.polaronR_pos d hU
  have hJ := Split.exchangeJ_pos hU
  have hJR := Split.exchangeJ_mul d hU
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : (0 : ℝ) < (L : ℝ) ^ d.toNat := by positivity
  have hLu : Mu * polaronR d U ≤ L :=
    le_trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)) hLR
  have hL100 : 100 * polaronR d U ≤ L :=
    le_trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)) hLR
  have hLC : C₁ * polaronR d U ≤ L := le_trans (by gcongr; exact le_max_right _ _) hLR
  have hRε : 1 / polaronR d U ≤ ε₀ := by
    rw [div_le_iff₀ hRp]
    have := (le_max_right _ _).trans hR
    rwa [div_le_iff₀' hε₀] at this
  have hupper := Hup L U h hL hU (((le_max_left _ _).trans (le_max_left _ _)).trans hR) hLu hhN
    (hdens.trans (min_le_left _ _))
  have hdc := hdens.trans (min_le_right _ _)
  have hdens' : |(h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat - c| ≤ δc := by
    have e : holeDensity d L h * polaronR d U ^ d.toReal =
        (h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat := by
      unfold holeDensity torusSites
      rw [Split.toReal_eq, Real.rpow_natCast]; push_cast; ring
    rwa [e] at hdc
  have hY : torusY d L U h = eTJ (torusGraph d.toNat L) (exchangeJ U) h +
      exchangeJ U * exMax (torusGraph d.toNat L) + 2 * d.toNat * h := by
    rw [torusY_eq d L hL U h hhN, eTJ_zero _ _ hJ, Split.toReal_eq]
    unfold maxExchange exMax
    ring
  -- the energies in units of `J N`
  have hP : 0 < exchangeJ U * (L : ℝ) ^ d.toNat := by positivity
  have hPN : exchangeJ U * (L : ℝ) ^ d.toNat * (polaronR d U ^ d.toNat * polaronR d U ^ 2) =
      (L : ℝ) ^ d.toNat := by
    calc _ = exchangeJ U * (polaronR d U ^ d.toNat * polaronR d U ^ 2) * (L : ℝ) ^ d.toNat := by ring
      _ = _ := by rw [hJR, one_mul]
  obtain ⟨-, -, hh1, hhR⟩ := Split.hole_count hc hδc2 hN hRp hPN hdens'
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  obtain ⟨X, hX⟩ : ∃ X, X = (h : ℝ) * polaronR d U ^ d.toNat / (L : ℝ) ^ d.toNat := ⟨_, rfl⟩
  have hXP : (h : ℝ) / polaronR d U ^ 2 = X * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
    have e : exchangeJ U = 1 / (polaronR d U ^ d.toNat * polaronR d U ^ 2) := by
      rw [eq_div_iff (by positivity)]; exact hJR
    rw [hX, e]
    field_simp
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = polaronR d U ^ 2 * torusY d L U h / h := ⟨_, rfl⟩
  have hYZ : torusY d L U h = X * Z * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
    calc torusY d L U h = Z * (h / polaronR d U ^ 2) := by rw [hZ]; field_simp
      _ = _ := by rw [hXP]; ring
  rw [← hZ] at hupper
  rw [← hX] at hdens'
  have hYup : torusY d L U h ≤ 2 * (kappa d + 1) * c * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
    have h1 : (h : ℝ) / polaronR d U ^ 2 ≤ 2 * c * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc torusY d L U h = Z * (h / polaronR d U ^ 2) := by rw [hZ]; field_simp
      _ ≤ (kappa d + 1) * (h / polaronR d U ^ 2) := by gcongr
      _ ≤ (kappa d + 1) * (2 * c * (exchangeJ U * (L : ℝ) ^ d.toNat)) := by gcongr
      _ = _ := by ring
  have hδJ : min δu δc * exchangeJ U * (L : ℝ) ^ d.toNat ≤ δc * exchangeJ U * (L : ℝ) ^ d.toNat := by
    gcongr
    exact min_le_right _ _
  obtain ⟨l, n', Ψ, r, low, p, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ :=
    Hsplit L U h n Φ k hL hU (((le_max_right _ _).trans (le_max_left _ _)).trans hR) hL100 hdc
      (by rw [hY] at hYup; linarith) hsupp hn (hE1.trans (by linarith)) (hE2.trans (by linarith))
      (hk.trans (by gcongr; exact min_le_right _ _))
  have hp0 : 0 < p := hpmin.trans_le b3
  obtain ⟨m, hm1, hm2, hleg⟩ := Hm p b3 b4
  have hm0 : 0 < m := hm₁.trans_le hm1
  have hD0 : (0 : ℝ) ≤ d.toNat := Nat.cast_nonneg _
  -- the lower bound for the kinetic energy with this `m`
  have hK := PhasesAux.kinetic_fixed_m hD1 hRp hJ hN.le hJR ha hm0 hζ (hζm.trans hm1) hξ.le
    (fun P ψ hPx => Hkin (1 / polaronR d U) L (m / polaronR d U ^ 2) (m / polaronR d U ^ 2 / (d.toNat + 2)) P ψ
      (by positivity) hRε (by rw [div_div_eq_mul_div, div_one]; exact hLC) (by positivity) (by positivity) (by
        have h1 : m / polaronR d U ^ 2 / ((d.toNat : ℝ) + 2) ≤ m / polaronR d U ^ 2 :=
          div_le_self (by positivity) (by linarith)
        have h2 : m / polaronR d U ^ 2 ≤ m₂ / polaronR d U ^ 2 := by gcongr
        have h3 : 2 * m₂ * (1 / polaronR d U) ^ 2 = 2 * (m₂ / polaronR d U ^ 2) := by field_simp
        have h4 : 2 * m₂ * (1 / polaronR d U) ^ 2 ≤ max 1 (2 * m₂) * (1 / polaronR d U) ^ 2 := by
          gcongr
          exact le_max_right _ _
        linarith) hPx)
    Ψ r b7 b8 b9 b10
  obtain ⟨κΨ, hκΨ⟩ : ∃ κΨ, κΨ = (∑ ω, kin (stdSign _) (torusGraph d.toNat L) (Ψ ω)) /
      (exchangeJ U * (L : ℝ) ^ d.toNat) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κΨ := by
    rw [hκΨ]
    exact div_nonneg (Finset.sum_nonneg fun ω _ => Split.kin_nonneg _ _) hP.le
  have hκP : (∑ ω, kin (stdSign _) (torusGraph d.toNat L) (Ψ ω)) = κΨ * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
    rw [hκΨ]; field_simp
  have hE : κΨ + exchangeDensity d.toNat * p ≤ X * Z + ξ := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [← hY, hYZ, hκP] at b11
    linarith
  have hK2 : (m - ζ) * X - (1 + ζ) * (PhasesAux.potConst d.toNat * m ^ (1 + (d.toNat : ℝ) / 2) /
      exchangeDensity d.toNat) * (exchangeDensity d.toNat * p + ξ) ≤ κΨ + 2 * m / exchangeDensity d.toNat * ξ := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hXP, hκP] at hK
    linarith
  have hfin := PhasesAux.final_arith ha hc hp0.le b4 hleg hm2 (by positivity)
    (by rw [hg₂]; gcongr) hζ hζ1.le (hζm.trans hm1) hξ hδξ hξc hdens' (by linarith) hupper hκ0 hE hK2 hζs
    (by rw [← hS]; exact hξs)
  refine ⟨l, n', Ψ, low, p, (one_div_le_one_div_of_le hξ hξη).trans b1, b2.trans (by gcongr), hp0, b4, ?_,
    PhasesAux.isPhaseSplit_mono hξη b5, fun x W σ τ hW hWc =>
      (b6 x W σ τ hW (hWc.trans (one_div_le_one_div_of_le hξ hξη))).trans hξη⟩
  rw [← hZ]
  exact hfin

end HubbardDoping
