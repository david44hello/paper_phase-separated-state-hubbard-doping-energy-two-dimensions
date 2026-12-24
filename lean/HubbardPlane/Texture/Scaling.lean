-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.Time
public import HubbardPlane.Pair.Certificate
public import HubbardPlane.Limit.Defs

/-! # The map of Section 5.5 for a general level `μ` -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open scoped ENNReal ComplexConjugate

/-- `Φ(p) = √μ Φ₀(p / √μ)`. -/
def PhiMu (μ : ℝ) (p : Mom 2) : Mom 2 := Real.sqrt μ • Phi0 theta0 ((Real.sqrt μ)⁻¹ • p)

/-! ### Measurability and growth -/

private lemma measurable_Phi0_aux (θ : ℝ) : Measurable (Phi0 θ) := by
  unfold Phi0
  apply Measurable.ite (measurableSet_le measurable_const measurable_norm)
  · have hc : Measurable
        (fun p : Mom 2 => Real.sqrt (θ / 2) * (1 - 1 / ‖p‖ ^ 4)) :=
      measurable_const.mul
        (measurable_const.sub (measurable_const.div (measurable_norm.pow_const 4)))
    exact hc.smul measurable_id
  · exact measurable_const

private lemma measurable_PhiMu_aux (μ : ℝ) : Measurable (PhiMu μ) := by
  change Measurable
    (fun p : Mom 2 => Real.sqrt μ • Phi0 theta0 ((Real.sqrt μ)⁻¹ • p))
  exact (measurable_const :
      Measurable (fun _ : Mom 2 => Real.sqrt μ)).smul
    ((measurable_Phi0_aux theta0).comp
      ((measurable_const :
        Measurable (fun _ : Mom 2 => (Real.sqrt μ)⁻¹)).smul measurable_id))

private lemma growth_real_aux (a x : ℝ)
    (h : a ^ 2 ≤ 16 / 27 * theta0 * max 0 (x ^ 2 - 1)) : a ^ 2 ≤ x ^ 2 := by
  have hm : max 0 (x ^ 2 - 1) ≤ x ^ 2 :=
    max_le (sq_nonneg x) (by linarith)
  have hm0 : 0 ≤ max 0 (x ^ 2 - 1) := le_max_left _ _
  unfold theta0 at h
  linarith

private lemma norm_Phi0_le_aux (p : Mom 2) : ‖Phi0 theta0 p‖ ≤ ‖p‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (growth_real_aux _ _ (lemma_5_5.1 p))

private lemma norm_PhiMu_le_aux (μ : ℝ) (hμ : 0 < μ) (p : Mom 2) :
    ‖PhiMu μ p‖ ≤ ‖p‖ := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hinv : 0 ≤ (Real.sqrt μ)⁻¹ := inv_nonneg.mpr hs.le
  have h := norm_Phi0_le_aux ((Real.sqrt μ)⁻¹ • p)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv] at h
  unfold PhiMu
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.le]
  calc
    Real.sqrt μ * ‖Phi0 theta0 ((Real.sqrt μ)⁻¹ • p)‖ ≤
        Real.sqrt μ * ((Real.sqrt μ)⁻¹ * ‖p‖) :=
      mul_le_mul_of_nonneg_left h hs.le
    _ = ‖p‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs), one_mul]

/-! ### Scaling -/

private lemma wSq_sqrt_smul_aux {d : ℕ} (μ : ℝ) (hμ : 0 ≤ μ) (p : Mom d) :
    wSq (Real.sqrt μ • p) = μ * wSq p := by
  simp only [wSq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg μ), mul_pow, Real.sq_sqrt hμ]

private lemma wSq_rescale_aux {d : ℕ} (μ : ℝ) (hμ : 0 < μ) (p : Mom d) :
    wSq p = μ * wSq ((Real.sqrt μ)⁻¹ • p) := by
  have ht : Real.sqrt μ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hμ)
  calc
    wSq p = wSq (Real.sqrt μ • ((Real.sqrt μ)⁻¹ • p)) := by
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    _ = μ * wSq ((Real.sqrt μ)⁻¹ • p) :=
      wSq_sqrt_smul_aux μ hμ.le _

private lemma abs_scale_aux (μ : ℝ) (hμ : 0 < μ) (x : ℝ) :
    |μ * x - μ| = μ * |x - 1| := by
  have he : μ * x - μ = μ * (x - 1) := by ring
  rw [he, abs_mul, abs_of_pos hμ]

private lemma max_scale_aux (μ : ℝ) (hμ : 0 < μ) (x : ℝ) :
    max 0 (μ - μ * x) = μ * max 0 (1 - x) := by
  rcases le_total x 1 with hx | hx
  · have hl : 0 ≤ μ - μ * x := by
      nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hx)]
    rw [max_eq_right hl, max_eq_right (sub_nonneg.mpr hx)]
    ring
  · have hl : μ - μ * x ≤ 0 := by
      nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hx)]
    rw [max_eq_left hl, max_eq_left (sub_nonpos.mpr hx), mul_zero]

private lemma div_scale_aux (μ : ℝ) (hμ : 0 < μ) (n u : ℝ) :
    (μ * n) ^ 2 / (8 * (μ * u)) = μ * (n ^ 2 / (8 * u)) := by
  have hμ' : μ ≠ 0 := ne_of_gt hμ
  by_cases hu : u = 0
  · subst hu
    rw [mul_zero, mul_zero, div_zero, div_zero, mul_zero]
  · have h1 : (8 * (μ * u)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero hμ' hu)
    have h2 : (8 * u) ≠ 0 := mul_ne_zero (by norm_num) hu
    rw [← mul_div_assoc, div_eq_div_iff h1 h2]
    ring

private lemma beta_real_aux (μ : ℝ) (hμ : 0 < μ) (F B G D : ℝ) :
    μ * F / 2 - (2 * (μ * F) + 2 * (μ * B) - μ * G) ^ 2 / (8 * (μ * D)) =
      μ * (F / 2 - (2 * F + 2 * B - G) ^ 2 / (8 * D)) := by
  have hn : 2 * (μ * F) + 2 * (μ * B) - μ * G = μ * (2 * F + 2 * B - G) := by
    ring
  rw [hn, div_scale_aux μ hμ]
  ring

private lemma negE_scale_aux (μ : ℝ) (hμ : 0 < μ) (p : Mom 2) :
    negE wSq μ p = μ * negE wSq 1 ((Real.sqrt μ)⁻¹ • p) := by
  unfold negE
  rw [wSq_rescale_aux μ hμ p]
  exact max_scale_aux μ hμ _

private lemma pairF_scale_aux (μ : ℝ) (hμ : 0 < μ) (p p' : Mom 2) :
    pairF wSq μ p p' =
      μ * pairF wSq 1 ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  unfold pairF
  rw [negE_scale_aux μ hμ p, negE_scale_aux μ hμ p']
  ring

private lemma pairB_scale_aux (θ μ : ℝ) (hμ : 0 < μ) (p p' : Mom 2) :
    pairB θ wSq p p' =
      μ * pairB θ wSq ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  unfold pairB
  rw [wSq_rescale_aux μ hμ (p - p'), smul_sub]
  ring

private lemma norm_sq_smul_aux (μ : ℝ) (hμ : 0 < μ) (v : Mom 2) :
    ‖Real.sqrt μ • v‖ ^ 2 = μ * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg μ),
    mul_pow, Real.sq_sqrt hμ.le]

private lemma inner_smul_aux (μ : ℝ) (hμ : 0 < μ) (u v : Mom 2) :
    inner ℝ (Real.sqrt μ • u) (Real.sqrt μ • v) = μ * inner ℝ u v := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt hμ.le]

private lemma pairG_scale_aux (μ : ℝ) (hμ : 0 < μ) (p p' : Mom 2) :
    pairG (PhiMu μ) p p' =
      μ * pairG (Phi0 theta0) ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  unfold pairG PhiMu
  rw [← smul_sub, norm_sq_smul_aux μ hμ]
  ring

private lemma pairD_scale_aux (μ : ℝ) (hμ : 0 < μ) (p p' : Mom 2) :
    pairD wSq μ (PhiMu μ) p p' =
      μ * pairD wSq 1 (Phi0 theta0)
        ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  unfold pairD PhiMu
  rw [wSq_rescale_aux μ hμ p, wSq_rescale_aux μ hμ p',
    abs_scale_aux μ hμ, abs_scale_aux μ hμ,
    norm_sq_smul_aux μ hμ, norm_sq_smul_aux μ hμ, inner_smul_aux μ hμ]
  ring

private lemma pairBeta_scale_aux (θ μ : ℝ) (hμ : 0 < μ) (p p' : Mom 2) :
    pairBeta θ wSq μ (PhiMu μ) p p' =
      μ * pairBeta θ wSq 1 (Phi0 theta0)
        ((Real.sqrt μ)⁻¹ • p) ((Real.sqrt μ)⁻¹ • p') := by
  unfold pairBeta
  rw [pairF_scale_aux μ hμ p p', pairB_scale_aux θ μ hμ p p',
    pairG_scale_aux μ hμ p p', pairD_scale_aux μ hμ p p']
  exact beta_real_aux μ hμ _ _ _ _

private lemma pairBeta_shift_aux (μ : ℝ) (hμ : 0 < μ) (K p : Mom 2) :
    pairBeta theta0 wSq μ (PhiMu μ) p (p + K) =
      μ * beta0 theta0 ((Real.sqrt μ)⁻¹ • K) ((Real.sqrt μ)⁻¹ • p) := by
  rw [pairBeta_scale_aux theta0 μ hμ p (p + K)]
  simp only [smul_add, beta0]

/-! ### Positivity of `D` -/

private lemma pairD_pos_aux (μ : ℝ) (hμ : 0 < μ) (p p' : Mom 2)
    (hp : wSq p ≠ μ) : 0 < pairD wSq μ (PhiMu μ) p p' := by
  have hq : ‖(Real.sqrt μ)⁻¹ • p‖ ^ 2 ≠ 1 := by
    intro h
    apply hp
    have h' : wSq ((Real.sqrt μ)⁻¹ • p) = 1 := h
    rw [wSq_rescale_aux μ hμ p, h', mul_one]
  have habs : 0 < |‖(Real.sqrt μ)⁻¹ • p‖ ^ 2 - 1| :=
    abs_pos.mpr (sub_ne_zero.mpr hq)
  have hc : 0 < 0.025 * (|‖(Real.sqrt μ)⁻¹ • p‖ ^ 2 - 1| +
      |‖(Real.sqrt μ)⁻¹ • p'‖ ^ 2 - 1|) :=
    mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg habs (abs_nonneg _))
  rw [pairD_scale_aux μ hμ p p']
  exact mul_pos hμ (hc.trans_le (lemma_5_5.2 _ _))

private lemma ae_wSq_ne_aux (μ : ℝ) (hμ : 0 < μ) :
    ∀ᵐ p : Mom 2 ∂momMeasure 2, wSq p ≠ μ := by
  have hs :
      (volume : Measure (Mom 2)) {p : Mom 2 | wSq p = μ} = 0 := by
    have hset :
        {p : Mom 2 | wSq p = μ} =
          Metric.sphere (0 : Mom 2) (Real.sqrt μ) := by
      ext p
      simp only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right, wSq]
      constructor
      · intro h
        have hh := congrArg Real.sqrt h
        simpa only [Real.sqrt_sq (norm_nonneg p)] using hh
      · intro h
        rw [h, Real.sq_sqrt hμ.le]
    rw [hset]
    exact Measure.addHaar_sphere volume _ _
  rw [ae_iff]
  simp only [not_not]
  unfold momMeasure
  simp [Measure.smul_apply, hs]

/-! ### The integral `J(K)` -/

private lemma integrable_lintegral_ofReal_ne_top_aux
    {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f : α → ℝ} (hf : Integrable f ν) :
    (∫⁻ a, ENNReal.ofReal (f a) ∂ν) ≠ ⊤ := by
  have hbound :
      (∫⁻ a, ENNReal.ofReal (f a) ∂ν) ≤
        ∫⁻ a, ‖f a‖ₑ ∂ν := by
    apply lintegral_mono
    intro a
    calc
      ENNReal.ofReal (f a) ≤ ENNReal.ofReal ‖f a‖ :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [Real.norm_eq_abs] using le_abs_self (f a))
      _ = ‖f a‖ₑ := by
        change ENNReal.ofReal (‖f a‖₊ : ℝ) = (‖f a‖₊ : ℝ≥0∞)
        simp only [ENNReal.ofReal_coe_nnreal]
  exact ne_of_lt (hbound.trans_lt hf.hasFiniteIntegral)

private lemma eintegral_coe_integrable_aux
    {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f : α → ℝ} (hf : Integrable f ν) :
    eintegral ν (fun a => (f a : EReal)) =
      ((∫ a, f a ∂ν : ℝ) : EReal) := by
  have hp := integrable_lintegral_ofReal_ne_top_aux ν hf
  have hn : (∫⁻ a, ENNReal.ofReal (-f a) ∂ν) ≠ ⊤ :=
    integrable_lintegral_ofReal_ne_top_aux ν hf.neg
  unfold eintegral
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub, EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]

private lemma J0_real_aux (H J r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (h : H = 8 * J / (c * r ^ 2)) (hH : 0 ≤ H) : 0 ≤ J := by
  have hden : 0 < c * r ^ 2 := mul_pos hc (pow_pos hr 2)
  have h8 : H * (c * r ^ 2) = 8 * J := by
    rw [h, div_mul_cancel₀ _ (ne_of_gt hden)]
  have hprod : 0 ≤ H * (c * r ^ 2) := mul_nonneg hH hden.le
  linarith

private lemma J0_nonneg_aux (K : Mom 2) (hK : K ≠ 0) : 0 ≤ J0 theta0 K := by
  have hm : (0 : ℝ) ≤ min 1 (4 / ‖K‖ ^ 2) :=
    le_min zero_le_one (div_nonneg (by norm_num) (sq_nonneg _))
  have h25 : (0 : ℝ) ≤ 0.025 := by norm_num
  have hH : 0 ≤ Hfun theta0 K :=
    le_trans (mul_nonneg h25 hm) (prop_5_6 K hK).2
  have hc : (0 : ℝ) < 1 / (4 * Real.pi) :=
    one_div_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  exact J0_real_aux (Hfun theta0 K) (J0 theta0 K) ‖K‖ (1 / (4 * Real.pi))
    (norm_pos_iff.mpr hK) hc rfl hH

private lemma pairJ_scale_aux
    (μ : ℝ) (hμ : 0 < μ) (K : Mom 2) (hK : K ≠ 0) :
    pairJ (momMeasure 2) theta0 wSq μ (PhiMu μ) K =
      ((μ * (Real.sqrt μ) ^ 2 *
        J0 theta0 ((Real.sqrt μ)⁻¹ • K) : ℝ) : EReal) := by
  have ht : Real.sqrt μ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hμ)
  obtain ⟨K', hK'def⟩ : ∃ K' : Mom 2, K' = (Real.sqrt μ)⁻¹ • K := ⟨_, rfl⟩
  have hK' : K' ≠ 0 := by
    rw [hK'def]
    exact smul_ne_zero (inv_ne_zero ht) hK
  have hb : Integrable (beta0 theta0 K') (momMeasure 2) := (prop_5_6 K' hK').1
  have hc :
      ENNReal.ofReal (((2 * Real.pi) ^ (2 : ℕ))⁻¹) ≠ 0 := by
    have hpos : 0 < ((2 * Real.pi) ^ (2 : ℕ))⁻¹ :=
      inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 2)
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
  have hbvol : Integrable (beta0 theta0 K') (volume : Measure (Mom 2)) := by
    unfold momMeasure at hb
    exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).mp hb
  have hbscaledvol :
      Integrable
        (fun p : Mom 2 => beta0 theta0 K' ((Real.sqrt μ)⁻¹ • p))
        (volume : Measure (Mom 2)) :=
    hbvol.comp_smul (inv_ne_zero ht)
  have hbscaled :
      Integrable
        (fun p : Mom 2 => beta0 theta0 K' ((Real.sqrt μ)⁻¹ • p))
        (momMeasure 2) := by
    unfold momMeasure
    exact hbscaledvol.smul_measure ENNReal.ofReal_ne_top
  have hi :
      Integrable
        (fun p : Mom 2 => μ * beta0 theta0 K' ((Real.sqrt μ)⁻¹ • p))
        (momMeasure 2) :=
    hbscaled.const_mul μ
  have hchange :
      (∫ p : Mom 2, beta0 theta0 K' ((Real.sqrt μ)⁻¹ • p) ∂momMeasure 2) =
        (Real.sqrt μ) ^ 2 *
          ∫ p : Mom 2, beta0 theta0 K' p ∂momMeasure 2 := by
    simp only [momMeasure, integral_smul_measure]
    rw [Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure (Mom 2)) (beta0 theta0 K') (Real.sqrt_nonneg μ)]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    ring
  have hfun :
      (fun p : Mom 2 =>
        (pairBeta theta0 wSq μ (PhiMu μ) p (p + K) : EReal)) =
      (fun p : Mom 2 =>
        ((μ * beta0 theta0 K' ((Real.sqrt μ)⁻¹ • p) : ℝ) : EReal)) := by
    funext p
    rw [pairBeta_shift_aux μ hμ K p, hK'def]
  unfold pairJ
  rw [hfun, eintegral_coe_integrable_aux (momMeasure 2) hi,
    integral_const_mul, hchange, ← hK'def]
  apply congrArg (fun x : ℝ => (x : EReal))
  unfold J0
  exact (mul_assoc _ _ _).symm

/-- The scaled map is admissible in Theorem 5.3, and `J(K) ≥ 0` for all `K ≠ 0`. -/
theorem phiMu_facts (μ : ℝ) (hμ : 0 < μ) : Measurable (PhiMu μ) ∧ (∃ C, ∀ p, ‖PhiMu μ p‖ ≤ C * (1 + ‖p‖)) ∧
    ∀ K : Mom 2, K ≠ 0 → (∀ᵐ p ∂momMeasure 2, 0 < pairD wSq μ (PhiMu μ) p (p + K)) ∧
      0 ≤ pairJ (momMeasure 2) theta0 wSq μ (PhiMu μ) K := by
  refine ⟨measurable_PhiMu_aux μ, ⟨1, fun p => ?_⟩, fun K hK => ⟨?_, ?_⟩⟩
  · have h := norm_PhiMu_le_aux μ hμ p
    linarith
  · filter_upwards [ae_wSq_ne_aux μ hμ] with p hp
    exact pairD_pos_aux μ hμ p (p + K) hp
  · rw [pairJ_scale_aux μ hμ K hK]
    have ht : (Real.sqrt μ)⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hμ))
    have hJ : 0 ≤ J0 theta0 ((Real.sqrt μ)⁻¹ • K) :=
      J0_nonneg_aux _ (smul_ne_zero ht hK)
    have hn :
        0 ≤ μ * (Real.sqrt μ) ^ 2 * J0 theta0 ((Real.sqrt μ)⁻¹ • K) :=
      mul_nonneg
        (mul_nonneg hμ.le (pow_nonneg (Real.sqrt_nonneg μ) 2)) hJ
    exact_mod_cast hn

/-! ### The integral of the negative part -/

private lemma negE_compactSupport_aux (μ : ℝ) (hμ : 0 < μ) :
    HasCompactSupport (negE (wSq (d := 2)) μ) := by
  change IsCompact
    (closure (Function.support (negE (wSq (d := 2)) μ)))
  refine (isCompact_closedBall (0 : Mom 2) (Real.sqrt μ)).of_isClosed_subset
    isClosed_closure ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  have ht : Real.sqrt μ < ‖p‖ := lt_of_not_ge h
  have hp2 : μ ≤ ‖p‖ ^ 2 := by
    calc
      μ = (Real.sqrt μ) ^ 2 := (Real.sq_sqrt hμ.le).symm
      _ ≤ ‖p‖ ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg μ) (norm_nonneg p)).2 ht.le
  change max 0 (μ - ‖p‖ ^ 2) ≠ 0 at hp
  exact hp (max_eq_left (sub_nonpos.mpr hp2))

private lemma negE_integrable_aux (μ : ℝ) (hμ : 0 < μ) :
    Integrable (negE (wSq (d := 2)) μ) (momMeasure 2) := by
  have hcont : Continuous (negE (wSq (d := 2)) μ) := by
    change Continuous (fun p : Mom 2 => max 0 (μ - ‖p‖ ^ 2))
    exact continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
  have hi :
      Integrable (negE (wSq (d := 2)) μ) (volume : Measure (Mom 2)) :=
    hcont.integrable_of_hasCompactSupport (negE_compactSupport_aux μ hμ)
  unfold momMeasure
  exact hi.smul_measure ENNReal.ofReal_ne_top

private lemma radial_calc_aux (μ s : ℝ) (hs : s ^ 2 = μ) :
    μ * (s ^ 2 / 2) - s ^ 4 / 4 = μ ^ 2 / 4 := by
  have h4 : s ^ 4 = μ ^ 2 := by
    rw [← hs]
    ring
  rw [h4, hs]
  ring

private lemma radial_negE_integral_aux (μ : ℝ) (hμ : 0 < μ) :
    (∫ r in Set.Ioi (0 : ℝ), r * max 0 (μ - r ^ 2)) = μ ^ 2 / 4 := by
  have ht : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
  have htrunc :
      (Set.Ioi (0 : ℝ)).indicator
          (fun r : ℝ => r * max 0 (μ - r ^ 2)) =
        (Set.Ioc (0 : ℝ) (Real.sqrt μ)).indicator
          (fun r : ℝ => r * (μ - r ^ 2)) := by
    funext r
    by_cases hr : 0 < r
    · by_cases hrt : r ≤ Real.sqrt μ
      · have hrsq : r ^ 2 ≤ μ := by
          calc
            r ^ 2 ≤ (Real.sqrt μ) ^ 2 :=
              (sq_le_sq₀ hr.le ht).2 hrt
            _ = μ := Real.sq_sqrt hμ.le
        have hm1 : r ∈ Set.Ioi (0 : ℝ) := hr
        have hm2 : r ∈ Set.Ioc (0 : ℝ) (Real.sqrt μ) := ⟨hr, hrt⟩
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2,
          max_eq_right (sub_nonneg.mpr hrsq)]
      · have hrt' : Real.sqrt μ ≤ r := (lt_of_not_ge hrt).le
        have hrsq : μ ≤ r ^ 2 := by
          calc
            μ = (Real.sqrt μ) ^ 2 := (Real.sq_sqrt hμ.le).symm
            _ ≤ r ^ 2 := (sq_le_sq₀ ht hr.le).2 hrt'
        have hm1 : r ∈ Set.Ioi (0 : ℝ) := hr
        have hm2 : r ∉ Set.Ioc (0 : ℝ) (Real.sqrt μ) := fun h => hrt h.2
        rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2,
          max_eq_left (sub_nonpos.mpr hrsq), mul_zero]
    · have hm1 : r ∉ Set.Ioi (0 : ℝ) := fun h => hr h
      have hm2 : r ∉ Set.Ioc (0 : ℝ) (Real.sqrt μ) := fun h => hr h.1
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  have hI :
      (∫ r in Set.Ioi (0 : ℝ), r * max 0 (μ - r ^ 2)) =
        ∫ r in Set.Ioc (0 : ℝ) (Real.sqrt μ), r * (μ - r ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc, htrunc]
  have hfun :
      (fun r : ℝ => r * (μ - r ^ 2)) =
        (fun r : ℝ => μ * r ^ 1 - r ^ 3) := by
    funext r
    ring
  have h1 :
      IntervalIntegrable (fun r : ℝ => μ * r ^ 1) volume 0 (Real.sqrt μ) :=
    (continuous_const.mul (continuous_id.pow 1)).intervalIntegrable _ _
  have h2 :
      IntervalIntegrable (fun r : ℝ => r ^ 3) volume 0 (Real.sqrt μ) :=
    (continuous_id.pow 3).intervalIntegrable _ _
  rw [hI, ← intervalIntegral.integral_of_le ht, hfun,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  have hcalc := radial_calc_aux μ (Real.sqrt μ) (Real.sq_sqrt hμ.le)
  refine Eq.trans ?_ hcalc
  norm_num

private lemma volume_real_ball_aux :
    (volume : Measure (Mom 2)).real (Metric.ball (0 : Mom 2) 1) = Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]

private lemma integral_negE_volume_aux (μ : ℝ) (hμ : 0 < μ) :
    (∫ p : Mom 2, negE wSq μ p) = Real.pi * μ ^ 2 / 2 := by
  have h := integral_fun_norm_addHaar (volume : Measure (Mom 2))
    (fun r : ℝ => max 0 (μ - r ^ 2))
  have hr :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (2 - 1) • max 0 (μ - r ^ 2)) =
        μ ^ 2 / 4 := by
    simpa only [Nat.add_one_sub_one, Nat.reduceSub, pow_one, smul_eq_mul] using
      radial_negE_integral_aux μ hμ
  rw [finrank_euclideanSpace_fin, volume_real_ball_aux, hr] at h
  change (∫ p : Mom 2, max 0 (μ - ‖p‖ ^ 2)) = Real.pi * μ ^ 2 / 2
  rw [h, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- `∫ (|p|² - μ)_- dp = L_{1,2} μ²`. -/
theorem integral_negE (μ : ℝ) (hμ : 0 < μ) : Integrable (negE wSq μ) (momMeasure 2) ∧
    ∫ p, negE (wSq (d := 2)) μ p ∂momMeasure 2 = L12 * μ ^ 2 := by
  refine ⟨negE_integrable_aux μ hμ, ?_⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnn : 0 ≤ ((2 * Real.pi) ^ (2 : ℕ))⁻¹ :=
    inv_nonneg.mpr (sq_nonneg _)
  rw [momMeasure, integral_smul_measure, integral_negE_volume_aux μ hμ,
    ENNReal.toReal_ofReal hnn, smul_eq_mul]
  unfold L12
  field_simp
  try ring

end HubbardPlane
