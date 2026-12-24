-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import HubbardPlane.Main.Kinetic
import HubbardCoexistence.Phys.PhaseSplit.Energy

/-! # Theorem 1.1 -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardDoping HubbardDoping.InfiniteVolume
open HubbardDoping.Weyl (weylK)

/-- With `m = 4π` one has `L_{1,2} m² = 2π`. -/
private lemma L12_mul_sq : L12 * (4 * Real.pi) ^ 2 = 2 * Real.pi := by
  unfold L12
  have hpi := Real.pi_pos.ne'
  field_simp <;> ring

/-- The lower bound of Theorem 1.1 in finite volume. -/
theorem kineticMin_lower_sharp (ε : ℝ) (hε : 0 < ε) : ∃ ρ₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₁ ∧
    ∀ (L : ℕ) [NeZero L] (h : ℕ), IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites .d2 L → holeDensity .d2 L h ≤ ρ₀ →
      C₁ ≤ h → (K2 - ε) * holeDensity .d2 L h ^ 2 ≤ kineticMin .d2 L h / torusSites .d2 L := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = 4 * Real.pi := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; positivity
  have hLm : L12 * m ^ 2 = 2 * Real.pi := by rw [hmdef]; exact L12_mul_sq
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = min (1 / 2) (ε / (1 + 2 * Real.pi)) := ⟨_, rfl⟩
  have hB : 0 < 1 + 2 * Real.pi := by positivity
  have hζ : 0 < ζ := by rw [hζdef]; exact lt_min (by norm_num) (by positivity)
  have hζ1 : ζ < 1 := by rw [hζdef]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hζε : ζ * (1 + 2 * Real.pi) ≤ ε := by
    rw [← le_div_iff₀ hB, hζdef]
    exact min_le_right _ _
  obtain ⟨ε₀, C₁, Q₀, hε₀, hC₁, -, H⟩ := kinetic_sharp (max 1 m) ζ (le_max_left _ _) hζ hζ1
  refine ⟨ε₀ ^ 2, C₁ ^ 2, by positivity, by positivity, ?_⟩
  intro L _ h hL h1 hh hρ hC
  have hN := sites_pos .d2 L
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have hhρ : (h : ℝ) = holeDensity .d2 L h * torusSites .d2 L := by unfold holeDensity; field_simp
  have hρ0 : 0 < holeDensity .d2 L h := by unfold holeDensity; positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = holeDensity .d2 L h := ⟨_, rfl⟩
  rw [← hρdef] at hρ hhρ hρ0 ⊢
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = Real.sqrt ρ := ⟨_, rfl⟩
  have he : 0 < e := by rw [hedef]; exact Real.sqrt_pos.2 hρ0
  have he2 : e ^ 2 = ρ := by rw [hedef]; exact Real.sq_sqrt hρ0.le
  have hee : e ≤ ε₀ := by
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (add_pos he hε₀)]
  have hsites : (torusSites .d2 L : ℝ) = (L : ℝ) ^ 2 := by
    have h2 := sites_rpow .d2 L 2
    rw [show (2 : ℝ) / Dim.d2.toReal = 1 by norm_num [Dim.toReal], Real.rpow_one, Real.rpow_two] at h2
    exact h2
  have hCe : C₁ / e ≤ L := by
    rw [div_le_iff₀ he]
    have hsq : C₁ ^ 2 ≤ ((L : ℝ) * e) ^ 2 := by
      calc C₁ ^ 2 ≤ (h : ℝ) := hC
        _ = ρ * torusSites .d2 L := hhρ
        _ = ((L : ℝ) * e) ^ 2 := by rw [← he2, hsites]; ring
    have hLe : 0 ≤ (L : ℝ) * e := by positivity
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (add_pos_of_pos_of_nonneg hC₁ hLe)]
  -- the chemical potential at which the Legendre transform has its maximum
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = m * e ^ 2 := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; positivity
  have hμM : μ ≤ max 1 m * e ^ 2 := by
    rw [hμdef]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hμ2 : L12 * μ ^ 2 = 2 * Real.pi * ρ ^ 2 := by
    calc L12 * μ ^ 2 = (L12 * m ^ 2) * (e ^ 2) ^ 2 := by rw [hμdef]; ring
      _ = 2 * Real.pi * ρ ^ 2 := by rw [hLm, he2]
  rw [le_div_iff₀ hN]
  refine le_kineticMin .d2 L hL h hh fun ψ hs hn => ?_
  have hcard : ((Finset.univ : Finset (Site 2 L)).card : ℝ) = torusSites .d2 L := by
    rw [Finset.card_univ, card_site, Nat.cast_pow, hsites]
  have hsum : ∑ x : Site 2 L, vacProb x ψ = h * nsq ψ := Split.sum_vacProb h hs
  have hk : (μ - ζ * e ^ 2) * ∑ x : Site 2 L, vacProb x ψ -
      (1 + ζ) * L12 * μ ^ 2 * (Finset.univ : Finset (Site 2 L)).card * nsq ψ ≤
        kin (stdSign (Site 2 L)) (torusGraph 2 L) ψ + Q₀ * e ^ 2 * ∑ x ∈ (Finset.univ : Finset (Site 2 L))ᶜ, vacProb x ψ :=
    H e L μ Finset.univ ψ he hee hCe hμ hμM
  rw [hsum, hcard, hn, Finset.compl_univ, Finset.sum_empty, mul_zero, add_zero, mul_one, mul_one] at hk
  refine le_trans ?_ hk
  have e1 : (μ - ζ * e ^ 2) * h = (m - ζ) * ρ ^ 2 * torusSites .d2 L := by
    rw [hμdef, he2, hhρ]; ring
  have e2 : (1 + ζ) * L12 * μ ^ 2 * torusSites .d2 L =
      (1 + ζ) * (2 * Real.pi * ρ ^ 2) * torusSites .d2 L := by
    rw [← hμ2]; ring
  rw [e1, e2, hmdef]
  unfold K2
  have e3 : 0 ≤ (ε - ζ * (1 + 2 * Real.pi)) * (ρ ^ 2 * torusSites .d2 L) :=
    mul_nonneg (sub_nonneg.2 hζε) (by positivity)
  have e4 : (4 * Real.pi - ζ) * ρ ^ 2 * torusSites .d2 L -
      (1 + ζ) * (2 * Real.pi * ρ ^ 2) * torusSites .d2 L -
      (2 * Real.pi - ε) * ρ ^ 2 * torusSites .d2 L =
      (ε - ζ * (1 + 2 * Real.pi)) * (ρ ^ 2 * torusSites .d2 L) := by ring
  linarith

/-- The upper bound of Theorem 1.1 in finite volume, from the polarized states. -/
theorem kineticMin_upper_two (ε : ℝ) (hε : 0 < ε) : ∃ ρ₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₁ ∧
    ∀ (L : ℕ) [NeZero L] (h : ℕ), IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites .d2 L → holeDensity .d2 L h ≤ ρ₀ →
      C₁ ≤ h → kineticMin .d2 L h / torusSites .d2 L ≤ (K2 + ε) * holeDensity .d2 L h ^ 2 := by
  have hK : weylK Dim.d2.toNat = K2 := Weyl.weylK_two
  have hp : 1 + 2 / Dim.d2.toReal = 2 := by norm_num [Dim.toReal]
  obtain ⟨ρ₀, C₁, hρ₀, hC₁, H⟩ := kineticMin_upper .d2 ε hε
  refine ⟨ρ₀, C₁, hρ₀, hC₁, fun L _ h hL h1 hh hρ hC => ?_⟩
  have h0 := H L h hL h1 hh hρ hC
  rwa [hK, hp, Real.rpow_two] at h0

/-- Both bounds for the lower and for the upper limit. -/
theorem eInfty_bounds_sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (K2 - ε) * ρ ^ 2 ≤ eInfty .d2 ρ ∧ eInfty .d2 ρ ≤ eInftySup .d2 ρ ∧
      eInftySup .d2 ρ ≤ (K2 + ε) * ρ ^ 2 := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, H1⟩ := kineticMin_lower_sharp ε hε
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, H2⟩ := kineticMin_upper_two ε hε
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min (min ρ₁ ρ₂) 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (lt_min hρ₁ hρ₂) one_pos))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ρ hρ hρ0
  replace hρ0 : 0 < ρ := hρ0
  have : Fact (0 ≤ ρ) := ⟨hρ0.le⟩
  have hρ1 : ρ < 1 := hρ.trans_le (min_le_right _ _)
  have hρ' : ρ < min ρ₁ ρ₂ := hρ.trans_le (min_le_left _ _)
  have ht := density_tendsto .d2 ρ
  have hpow : ∀ c : ℝ, Tendsto (fun p : ℕ × ℕ => c * holeDensity .d2 (2 * p.1 + 4) p.2 ^ 2)
      (densityLimit .d2 ρ) (𝓝 (c * ρ ^ 2)) := fun c =>
    (ht.pow 2).const_mul c
  have hlow : ∀ᶠ p : ℕ × ℕ in densityLimit .d2 ρ,
      (K2 - ε) * holeDensity .d2 (2 * p.1 + 4) p.2 ^ 2 ≤
        kineticMin .d2 (2 * p.1 + 4) p.2 / torusSites .d2 (2 * p.1 + 4) := by
    filter_upwards [eventually_admissible .d2 (C := C₁) hρ0 (hρ'.trans_le (min_le_left _ _)) hρ1] with p hp
    exact H1 _ _ (isEven_size _) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hupp : ∀ᶠ p : ℕ × ℕ in densityLimit .d2 ρ,
      kineticMin .d2 (2 * p.1 + 4) p.2 / torusSites .d2 (2 * p.1 + 4) ≤
        (K2 + ε) * holeDensity .d2 (2 * p.1 + 4) p.2 ^ 2 := by
    filter_upwards [eventually_admissible .d2 (C := C₂) hρ0 (hρ'.trans_le (min_le_right _ _)) hρ1] with p hp
    exact H2 _ _ (isEven_size _) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hbdd : IsBoundedUnder (· ≤ ·) (densityLimit .d2 ρ) fun p : ℕ × ℕ =>
      kineticMin .d2 (2 * p.1 + 4) p.2 / torusSites .d2 (2 * p.1 + 4) :=
    (hpow _).isBoundedUnder_le.mono_le hupp
  have hbdd' : IsBoundedUnder (· ≥ ·) (densityLimit .d2 ρ) fun p : ℕ × ℕ =>
      kineticMin .d2 (2 * p.1 + 4) p.2 / torusSites .d2 (2 * p.1 + 4) :=
    (hpow _).isBoundedUnder_ge.mono_ge hlow
  refine ⟨?_, liminf_le_limsup hbdd hbdd', ?_⟩
  · rw [← (hpow (K2 - ε)).liminf_eq]
    exact liminf_le_liminf hlow (hpow _).isBoundedUnder_ge hbdd.isCoboundedUnder_ge
  · rw [← (hpow (K2 + ε)).limsup_eq]
    exact limsup_le_limsup hupp hbdd'.isCoboundedUnder_le (hpow _).isBoundedUnder_le

/-- Two bounds with an arbitrary error give the limit. -/
lemma tendsto_of_bounds {F : ℝ → ℝ} (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (K2 - ε) * ρ ^ 2 ≤ F ρ ∧ F ρ ≤ (K2 + ε) * ρ ^ 2) :
    Tendsto (fun ρ : ℝ => F ρ / ρ ^ 2) (𝓝[>] 0) (𝓝 K2) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H (ε / 2) (half_pos hε), self_mem_nhdsWithin] with ρ h hρ
  have hp : 0 < ρ ^ 2 := pow_pos hρ 2
  have h1 := (le_div_iff₀ hp).2 h.1
  have h2 := (div_le_iff₀ hp).2 h.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 1.1.** For `d = 2`, `lim_{ρ → 0} ρ⁻² e_∞(ρ) = 2π`, where `ρ > 0`. Here `e_∞(ρ)` is the lower limit,
along even tori with `L ≥ 4`, `L → ∞` and `h / N → ρ`, of the smallest value of `⟨K⟩ / N` over all states with `h`
holes and no doubly occupied site, and `K = Π V_hop Π + 4 h`, so that 4 is added to the hopping energy for each hole.
The same is true with the upper limit in the definition of `e_∞`; the paper does not state this second part. -/
theorem theorem_1_1 :
    Tendsto (fun ρ : ℝ => eInfty .d2 ρ / ρ ^ 2) (𝓝[>] 0) (𝓝 K2) ∧
      Tendsto (fun ρ : ℝ => eInftySup .d2 ρ / ρ ^ 2) (𝓝[>] 0) (𝓝 K2) :=
  ⟨tendsto_of_bounds fun ε hε => (eInfty_bounds_sharp ε hε).mono fun _ h => ⟨h.1, h.2.1.trans h.2.2⟩,
    tendsto_of_bounds fun ε hε => (eInfty_bounds_sharp ε hε).mono fun _ h => ⟨h.1.trans h.2.1, h.2.2⟩⟩

end HubbardPlane
