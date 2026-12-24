-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Texture.Defs

/-! # From orthonormal families to the values of the variational principle -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped ENNReal ComplexConjugate

/-- The values of the variational principle for two forms on a complex vector space. -/
def minMax {E : Type*} [AddCommGroup E] [Module ℂ E] (s q : E → ℝ) (j : ℕ) : ℝ≥0∞ :=
  sInf {Λ : ℝ≥0∞ | ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ Module.finrank ℂ V = j ∧
    ∀ f ∈ V, ENNReal.ofReal (q f) ≤ Λ * ENNReal.ofReal (s f)}

/-- A space of dimension larger than `n` holds a unit vector that is orthogonal to `n` given vectors. -/
private lemma exists_unit_orthogonal {E : Type*} [AddCommGroup E] [Module ℂ E] (s : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ f g, s g f = conj (s f g)) (hs0 : ∀ f, f ≠ 0 → 0 < (s f f).re)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {n : ℕ} (hn : n < Module.finrank ℂ V) (f : Fin n → E) :
    ∃ g ∈ V, s g g = 1 ∧ ∀ i, s (f i) g = 0 := by
  let T : V →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => (s (f i)).comp V.subtype
  have hdim : Module.finrank ℂ (Fin n → ℂ) < Module.finrank ℂ V := by
    first
      | (rw [Module.finrank_fin_fun]; exact hn)
      | simpa using hn
  have hT : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hT
  have hvi : ∀ i, s (f i) (v : E) = 0 := fun i => congrFun (LinearMap.mem_ker.mp hv) i
  have hv0' : (v : E) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hpos : 0 < (s (v : E) (v : E)).re := hs0 _ hv0'
  have him : (s (v : E) (v : E)).im = 0 := Complex.conj_eq_iff_im.mp (hs _ _).symm
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (s (v : E) (v : E)).re := ⟨_, rfl⟩
  have hreal : s (v : E) (v : E) = (r : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re, hr]) (by rw [Complex.ofReal_im, him])
  rw [← hr] at hpos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (c * r) = 1 := by
    refine ⟨(Real.sqrt r)⁻¹, ?_⟩
    have h1 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hpos.le
    calc (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r)
        = (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r)) := by rw [h2]
      _ = 1 := by rw [inv_mul_cancel_left₀ h1, inv_mul_cancel₀ h1]
  refine ⟨(c : ℂ) • (v : E), V.smul_mem _ v.2, ?_, fun i => ?_⟩
  · have h1 : s ((c : ℂ) • (v : E)) ((c : ℂ) • (v : E)) = (c : ℂ) * ((c : ℂ) * s (v : E) (v : E)) := by
      rw [LinearMap.map_smulₛₗ₂, map_smul, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
    rw [h1, hreal]
    exact_mod_cast hc
  · rw [map_smul, hvi, smul_zero]

/-- The greedy choice: after `N` steps there is an orthonormal family whose energy controls the first `N` terms. -/
private lemma greedy {E : Type*} [AddCommGroup E] [Module ℂ E] (s q : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ f g, s g f = conj (s f g)) (hs0 : ∀ f, f ≠ 0 → 0 < (s f f).re)
    (μ : ℝ) (hμ : 0 < μ) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (n : ℕ) (f : Fin n → E), n ≤ N ∧ (∀ i j, s (f i) (f j) = if i = j then 1 else 0) ∧
      0 ≤ μ * n - ∑ i, (q (f i) (f i)).re + N * ε ∧
      ∑ j ∈ Finset.range N, (ENNReal.ofReal μ - minMax (fun f => (s f f).re) (fun f => (q f f).re) (j + 1)) ≤
        ENNReal.ofReal (μ * n - ∑ i, (q (f i) (f i)).re + N * ε) := by
  induction N with
  | zero => exact ⟨0, fun i => i.elim0, le_rfl, fun i => i.elim0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨n, f, hnN, horth, h0, hsum⟩ := ih
    rcases le_or_gt (ENNReal.ofReal μ)
      (minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1)) with hle | hlt
    · have hstep : μ * n - ∑ i, (q (f i) (f i)).re + N * ε ≤
          μ * n - ∑ i, (q (f i) (f i)).re + ((N + 1 : ℕ) : ℝ) * ε := by
        have h1 : ((N + 1 : ℕ) : ℝ) * ε = N * ε + ε := by push_cast; ring
        linarith
      refine ⟨n, f, hnN.trans N.le_succ, horth, h0.trans hstep, ?_⟩
      rw [Finset.sum_range_succ, tsub_eq_zero_iff_le.mpr hle, add_zero]
      exact hsum.trans (ENNReal.ofReal_le_ofReal hstep)
    · have hfin : minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1) ≠ ∞ := ne_top_of_lt hlt
      have hlt2 : minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1) <
          min (minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1) + ENNReal.ofReal ε)
            (ENNReal.ofReal μ) :=
        lt_min (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hε).ne') hlt
      obtain ⟨Λ, ⟨V, hV, hdim, hVq⟩, hΛ⟩ := sInf_lt_iff.mp hlt2
      have hnV : n < Module.finrank ℂ V := by rw [hdim]; exact Nat.lt_succ_of_le hnN
      obtain ⟨g, hgV, hgg, hfg⟩ := exists_unit_orthogonal s hs hs0 V hnV f
      have hqΛ : ENNReal.ofReal (q g g).re ≤ Λ := by
        have h := hVq g hgV
        simpa [hgg] using h
      have hqμ : (q g g).re < μ :=
        (ENNReal.ofReal_lt_ofReal_iff hμ).mp (hqΛ.trans_lt (hΛ.trans_le (min_le_right _ _)))
      have hd : 0 ≤ μ - (q g g).re := by linarith
      have hd' : 0 ≤ μ - (q g g).re + ε := by linarith
      have hqm : ENNReal.ofReal (q g g).re ≤
          minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1) + ENNReal.ofReal ε :=
        hqΛ.trans (hΛ.le.trans (min_le_left _ _))
      have hterm : ENNReal.ofReal μ - minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1) ≤
          ENNReal.ofReal (μ - (q g g).re + ε) := by
        rw [tsub_le_iff_right]
        calc ENNReal.ofReal μ = ENNReal.ofReal ((μ - (q g g).re) + (q g g).re) := by rw [sub_add_cancel]
          _ ≤ ENNReal.ofReal (μ - (q g g).re) + ENNReal.ofReal (q g g).re := ENNReal.ofReal_add_le
          _ ≤ ENNReal.ofReal (μ - (q g g).re) +
              (minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1) + ENNReal.ofReal ε) :=
            add_le_add le_rfl hqm
          _ = ENNReal.ofReal (μ - (q g g).re + ε) +
              minMax (fun f => (s f f).re) (fun f => (q f f).re) (N + 1) := by
            rw [ENNReal.ofReal_add hd hε.le]
            first
              | ac_rfl
              | ring
      have hgf : ∀ i, s g (f i) = 0 := fun i => by rw [hs (f i) g, hfg i, map_zero]
      obtain ⟨F, hF1, hF2⟩ : ∃ F : Fin (n + 1) → E, (∀ i : Fin n, F i.castSucc = f i) ∧ F (Fin.last n) = g :=
        ⟨Fin.lastCases (motive := fun _ => E) g f, fun i => by simp, by simp⟩
      have hval : μ * ((n + 1 : ℕ) : ℝ) - ∑ i, (q (F i) (F i)).re + ((N + 1 : ℕ) : ℝ) * ε =
          (μ * n - ∑ i, (q (f i) (f i)).re + N * ε) + (μ - (q g g).re + ε) := by
        rw [Fin.sum_univ_castSucc]
        simp only [hF1, hF2]
        push_cast
        ring
      have horth' : ∀ i j, s (F i) (F j) = if i = j then 1 else 0 := by
        intro i
        refine Fin.lastCases (motive := fun i => ∀ j, s (F i) (F j) = if i = j then 1 else 0) ?_ ?_ i
        · intro j
          refine Fin.lastCases (motive := fun j => s (F (Fin.last n)) (F j) = if Fin.last n = j then 1 else 0)
            ?_ ?_ j
          · simp [hF2, hgg]
          · intro j
            simp [hF1, hF2, hgf, (Fin.castSucc_lt_last j).ne']
        · intro i j
          refine Fin.lastCases (motive := fun j => s (F i.castSucc) (F j) = if i.castSucc = j then 1 else 0)
            ?_ ?_ j
          · simp [hF1, hF2, hfg, (Fin.castSucc_lt_last i).ne]
          · intro j
            simp [hF1, horth]
      refine ⟨n + 1, F, Nat.succ_le_succ hnN, horth', ?_, ?_⟩
      · rw [hval]
        exact add_nonneg h0 hd'
      · rw [hval, Finset.sum_range_succ, ENNReal.ofReal_add h0 hd']
        exact add_le_add hsum hterm

/-- The bound for finite sums. -/
private lemma sum_range_bound {E : Type*} [AddCommGroup E] [Module ℂ E] (s q : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ f g, s g f = conj (s f g)) (hs0 : ∀ f, f ≠ 0 → 0 < (s f f).re)
    (μ B : ℝ) (hμ : 0 < μ) (hB : 0 ≤ B)
    (H : ∀ (n : ℕ) (f : Fin n → E), (∀ i j, s (f i) (f j) = if i = j then 1 else 0) →
      -B ≤ ∑ i, (q (f i) (f i)).re - μ * n) (N : ℕ) :
    ∑ j ∈ Finset.range N, (ENNReal.ofReal μ - minMax (fun f => (s f f).re) (fun f => (q f f).re) (j + 1)) ≤
      ENNReal.ofReal B := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨ε, hε, hNε⟩ : ∃ ε : ℝ, 0 < ε ∧ (N : ℝ) * ε ≤ δ := by
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨(δ : ℝ) / ((N : ℝ) + 1), div_pos hδ' hN, ?_⟩
    have h1 : ((N : ℝ) + 1) * ((δ : ℝ) / ((N : ℝ) + 1)) = δ := mul_div_cancel₀ _ hN.ne'
    have h2 : 0 < (δ : ℝ) / ((N : ℝ) + 1) := div_pos hδ' hN
    rw [add_mul, one_mul] at h1
    linarith
  obtain ⟨n, f, _, horth, _, hsum⟩ := greedy s q hs hs0 μ hμ ε hε N
  have hH := H n f horth
  have h3 : μ * n - ∑ i, (q (f i) (f i)).re + N * ε ≤ B + δ := by linarith
  refine (hsum.trans (ENNReal.ofReal_le_ofReal h3)).trans_eq ?_
  rw [ENNReal.ofReal_add hB hδ'.le, ENNReal.ofReal_coe_nnreal]

/-- If `∑ q(f_i) - μ n ≥ -B` for all orthonormal families, then `∑_j (μ - λ_j)_+ ≤ B`. -/
theorem variational_sum {E : Type*} [AddCommGroup E] [Module ℂ E] (s q : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ f g, s g f = conj (s f g)) (hs0 : ∀ f, f ≠ 0 → 0 < (s f f).re)
    (hq : ∀ f g, q g f = conj (q f g)) (hq0 : ∀ f, 0 ≤ (q f f).re) (μ B : ℝ) (hμ : 0 < μ) (hB : 0 ≤ B)
    (H : ∀ (n : ℕ) (f : Fin n → E), (∀ i j, s (f i) (f j) = if i = j then 1 else 0) →
      -B ≤ ∑ i, (q (f i) (f i)).re - μ * n) :
    ∑' j : ℕ, (ENNReal.ofReal μ - minMax (fun f => (s f f).re) (fun f => (q f f).re) (j + 1)) ≤ ENNReal.ofReal B := by
  exact ENNReal.tsum_le_of_sum_range_le fun N => sum_range_bound s q hs hs0 μ B hμ hB H N

end HubbardTexture
