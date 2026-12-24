-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.Time
public import HubbardTexture.Texture.Gauge

/-! # The form of Section 5 for a texture (Lemma 5.1) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (IsTexture texForm testSpace texP texPsi hatMat hatVec)
open scoped ENNReal ComplexConjugate InnerProductSpace ContDiff Matrix

private lemma momMeasure_eq (d : ℕ) :
    momMeasure d = HubbardTexture.momMeasure d := rfl

private lemma wSq_eq (d : ℕ) :
    (wSq : Mom d → ℝ) = HubbardTexture.wSq := rfl

private theorem momMeasure_haar (d : ℕ) : (HubbardTexture.momMeasure d).IsAddHaarMeasure := by
  have h0 : ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ ≠ 0 := by
    have hpos : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹ := inv_pos.mpr (pow_pos Real.two_pi_pos d)
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  unfold HubbardTexture.momMeasure
  exact Measure.IsAddHaarMeasure.smul _ h0 ENNReal.ofReal_ne_top

open Classical in
/-- The indicator of `Ω` times the `2 × 2` identity matrix: `1_Ω · 1`. -/
private def texI {d : ℕ} (Ω : Set (Mom d)) (x : Mom d) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x ∈ Ω then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0

private lemma unit_sum {d : ℕ} (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin 2))
    (hχ : IsTexture Ω χ) {x : Mom d} (hx : x ∈ Ω) :
    ∑ a, star (χ x a) * χ x a = 1 := by
  have h : ⟪χ x, χ x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hχ.2 x hx]
    norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  change (∑ a, χ x a * star (χ x a)) = 1 at h
  simpa only [mul_comm] using h

private lemma signN_texP_eq {d : ℕ} (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin 2))
    (hχ : IsTexture Ω χ) (x : Mom d) :
    signN (texP Ω χ x) = (2 : ℂ) • texP Ω χ x - texI Ω x := by
  classical
  by_cases hx : x ∈ Ω
  · have hs := unit_sum Ω χ hχ hx
    have htr : (texP Ω χ x).trace = 1 := by
      unfold texP
      rw [if_pos hx]
      change (∑ a, χ x a * star (χ x a)) = 1
      simpa only [mul_comm] using hs
    simp [signN, texI, hx, htr]
  · simp [signN, texP, texI, hx]

private lemma texI_measurable {d : ℕ} (Ω : Set (Mom d)) (hΩ : IsOpen Ω) :
    Measurable (texI Ω) := by
  classical
  change Measurable
    (Ω.piecewise (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)))
  exact continuous_const.continuousOn.measurable_piecewise
    continuous_const.continuousOn hΩ.measurableSet

private lemma texI_isProj {d : ℕ} (Ω : Set (Mom d)) (x : Mom d) :
    HubbardTexture.IsProj (texI Ω x) := by
  classical
  by_cases hx : x ∈ Ω <;> simp [texI, hx, HubbardTexture.IsProj]

private lemma texI_trace_integrable {d : ℕ} (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (hvol : volume Ω < ⊤) :
    Integrable (fun x => (texI Ω x).trace.re) := by
  classical
  have htr : (fun x => (texI Ω x).trace.re) = Ω.indicator (fun _ => (2 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
      simp only [texI, if_pos hx, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.one_apply_eq, Complex.add_re, Complex.one_re]
      norm_num
    · simp [texI, hx]
  rw [htr, integrable_indicator_iff hΩ.measurableSet]
  exact integrableOn_const (ne_of_lt hvol)

private lemma texI_frame {d n : ℕ} (Ω : Set (Mom d))
    (χ : Mom d → EuclideanSpace ℂ (Fin 2)) (f : Fin n → Mom d → ℂ)
    (hf : ∀ j, f j ∈ testSpace Ω)
    (hframeP : HubbardTexture.IsFrame (texP Ω χ) (fun j => texPsi χ (f j))) :
    HubbardTexture.IsFrame (texI Ω) (fun j => texPsi χ (f j)) where
  measurable := hframeP.measurable
  square_integrable := hframeP.square_integrable
  orthonormal := hframeP.orthonormal
  carried j := Filter.Eventually.of_forall fun x => by
    classical
    by_cases hx : x ∈ Ω
    · simp [texI, hx]
    · have hz : f j x = 0 := by
        by_contra h
        exact hx ((hf j).2.2 (subset_closure h))
      ext a
      simp [texI, hx, texPsi, hz]
  decay := hframeP.decay

private lemma hatC_integrand_integrable {d : ℕ} (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (hvol : volume Ω < ⊤) (g : Mom d → ℂ) (hg : Measurable g)
    (hbd : ∀ x, ‖g x‖ ≤ Ω.indicator (fun _ => (1 : ℝ)) x) (k : Mom d) :
    Integrable (fun x => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * g x) := by
  have hint : Integrable (Ω.indicator (fun _ : Mom d => (1 : ℝ))) :=
    (integrable_indicator_iff hΩ.measurableSet).mpr (integrableOn_const (ne_of_lt hvol))
  have he : Continuous (fun x : Mom d => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * g x) :=
    (he.measurable.mul hg).aestronglyMeasurable
  refine hint.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hexp : ‖Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, hexp, one_mul]
  exact hbd x

private lemma texP_entry_bound {d : ℕ} (Ω : Set (Mom d))
    (χ : Mom d → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (a b : Fin 2) (x : Mom d) :
    ‖texP Ω χ x a b‖ ≤ Ω.indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx]
    simp only [texP, if_pos hx, Matrix.of_apply, norm_mul, norm_star]
    have hle (c : Fin 2) : ‖χ x c‖ ≤ 1 := by
      have h := EuclideanSpace.norm_sq_eq (χ x)
      rw [hχ.2 x hx] at h
      have hc : ‖χ x c‖ ^ 2 ≤ 1 ^ 2 := by
        rw [h]
        exact Finset.single_le_sum (fun i _ => sq_nonneg ‖χ x i‖) (Finset.mem_univ c)
      nlinarith [norm_nonneg (χ x c)]
    have ha := hle a
    have hb := hle b
    nlinarith [norm_nonneg (χ x a), norm_nonneg (χ x b)]
  · simp [texP, hx]

private lemma texI_entry_bound {d : ℕ} (Ω : Set (Mom d)) (a b : Fin 2) (x : Mom d) :
    ‖texI Ω x a b‖ ≤ Ω.indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx]
    simp only [texI, if_pos hx]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  · simp [texI, hx]

/-- `N̂(k) = 2 P̂(k) - (1_Ω)^ (k) · 1` and `tr N̂(k) = 0`. -/
private lemma hatMat_signN_props {d : ℕ} (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (hvol : volume Ω < ⊤) (χ : Mom d → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (hP : Measurable (texP Ω χ)) (k : Mom d) :
    hatMat (fun x => signN (texP Ω χ x)) k =
      (2 : ℂ) • hatMat (texP Ω χ) k - hatMat (texI Ω) k ∧
    hatMat (fun x => signN (texP Ω χ x)) k 0 0 +
      hatMat (fun x => signN (texP Ω χ x)) k 1 1 = 0 := by
  have hP_int (a b : Fin 2) :
      Integrable (fun x => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * texP Ω χ x a b) :=
    hatC_integrand_integrable Ω hΩ hvol (fun x => texP Ω χ x a b)
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hP))
      (texP_entry_bound Ω χ hχ a b) k
  have hI_int (a b : Fin 2) :
      Integrable (fun x => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * texI Ω x a b) :=
    hatC_integrand_integrable Ω hΩ hvol (fun x => texI Ω x a b)
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (texI_measurable Ω hΩ)))
      (texI_entry_bound Ω a b) k
  have hN_eq (a b : Fin 2) :
      (fun x => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * signN (texP Ω χ x) a b) =
      (fun x => (2 : ℂ) * (Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * texP Ω χ x a b) -
        Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * texI Ω x a b) := by
    funext x
    rw [signN_texP_eq Ω χ hχ x]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hN_int (a b : Fin 2) :
      Integrable (fun x => Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * signN (texP Ω χ x) a b) := by
    rw [hN_eq a b]
    exact ((hP_int a b).const_mul 2).sub (hI_int a b)
  constructor
  · ext a b
    simp only [hatMat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      HubbardTexture.hatC]
    rw [hN_eq a b, integral_sub ((hP_int a b).const_mul 2) (hI_int a b), integral_const_mul]
  · simp only [hatMat, Matrix.of_apply, HubbardTexture.hatC]
    rw [← integral_add (hN_int 0 0) (hN_int 1 1)]
    have hzero :
        (fun x =>
          Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * signN (texP Ω χ x) 0 0 +
          Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) * signN (texP Ω χ x) 1 1) =
        fun _ => (0 : ℂ) := by
      funext x
      have htr : signN (texP Ω χ x) 0 0 + signN (texP Ω χ x) 1 1 = 0 := by
        simp only [signN, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply_eq]
        ring
      calc
        _ = Complex.exp (-(Complex.I * (⟪k, x⟫_ℝ : ℂ))) *
            (signN (texP Ω χ x) 0 0 + signN (texP Ω χ x) 1 1) := by ring
        _ = 0 := by rw [htr, mul_zero]
    rw [hzero, integral_zero]

/-- For a traceless `2 × 2` matrix `M`, `⟨𝒯 v, M (𝒯 u)⟩ = -⟨u, M v⟩`. -/
private lemma trev_form_traceless (M : Matrix (Fin 2) (Fin 2) ℂ)
    (htr : M 0 0 + M 1 1 = 0) (u v : Fin 2 → ℂ) :
    star (trev v) ⬝ᵥ M *ᵥ trev u = -(star u ⬝ᵥ M *ᵥ v) := by
  have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, trev, h11]
  ring

private lemma pairX_trevHat {d n : ℕ} (Nh : Mom d → Matrix (Fin 2) (Fin 2) ℂ)
    (htr : ∀ k, Nh k 0 0 + Nh k 1 1 = 0)
    (ψ : Fin n → Mom d → Fin 2 → ℂ) (p p' : Mom d) :
    HubbardTexture.pairX Nh (fun j => trevHat (ψ j)) p p' =
      -HubbardTexture.pairX Nh ψ (-p') (-p) := by
  unfold HubbardTexture.pairX
  have hsub : (-p) - (-p') = p' - p := by abel
  rw [hsub, ← Complex.neg_re, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact trev_form_traceless (Nh (p' - p)) (htr (p' - p)) (ψ j (-p)) (ψ j (-p'))

private lemma pairX_signN {d n : ℕ}
    (Nh Ph Qh : Mom d → Matrix (Fin 2) (Fin 2) ℂ)
    (hN : ∀ k, Nh k = (2 : ℂ) • Ph k - Qh k)
    (ψ : Fin n → Mom d → Fin 2 → ℂ) (p p' : Mom d) :
    HubbardTexture.pairX Nh ψ p p' =
      2 * HubbardTexture.pairX Ph ψ p p' - HubbardTexture.pairX Qh ψ p p' := by
  unfold HubbardTexture.pairX
  have hpt (A B : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
      star v ⬝ᵥ ((2 : ℂ) • A - B) *ᵥ u =
        (2 : ℂ) * (star v ⬝ᵥ A *ᵥ u) - star v ⬝ᵥ B *ᵥ u := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  have hsum : (∑ j, star (ψ j p') ⬝ᵥ Nh (p' - p) *ᵥ ψ j p) =
      (2 : ℂ) * (∑ j, star (ψ j p') ⬝ᵥ Ph (p' - p) *ᵥ ψ j p) -
        ∑ j, star (ψ j p') ⬝ᵥ Qh (p' - p) *ᵥ ψ j p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hN (p' - p)]
    exact hpt (Ph (p' - p)) (Qh (p' - p)) (ψ j p) (ψ j p')
  rw [hsum, Complex.sub_re]
  simp [Complex.mul_re]

private lemma momentum_sq_sub {d : ℕ} (p q : Mom d) :
    HubbardTexture.wSq (p - q) = HubbardTexture.wSq p + HubbardTexture.wSq q - 2 * ⟪p, q⟫_ℝ := by
  have hs (r : Mom d) : ⟪r, r⟫_ℝ = ‖r‖ ^ 2 := by
    simpa using real_inner_self_eq_norm_sq r
  have h := hs (p - q)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hs p, hs q] at h
  change ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * ⟪p, q⟫_ℝ
  linarith only [h, real_inner_comm p q]

private lemma inner_weight_bound {d : ℕ} (p q : Mom d) :
    |⟪p, q⟫_ℝ| ≤ HubbardTexture.wSq p + HubbardTexture.wSq q := by
  have hm := momentum_sq_sub p q
  have hp := momentum_sq_sub p (-q)
  simp only [HubbardTexture.wSq, inner_neg_right, norm_neg] at hm hp
  unfold HubbardTexture.wSq
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg ‖p - q‖, sq_nonneg ‖p - (-q)‖, sq_nonneg ‖p‖, sq_nonneg ‖q‖]

private lemma cross_integrable {d : ℕ}
    (X : Mom d × Mom d → ℝ) (μ : Measure (Mom d × Mom d))
    (hK : Integrable (fun z => (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) * X z) μ) :
    Integrable (fun z => ⟪z.1, z.2⟫_ℝ * X z) μ := by
  let R : Mom d × Mom d → ℝ :=
    fun z => ⟪z.1, z.2⟫_ℝ / (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2)
  have hR : Measurable R := by
    dsimp [R, HubbardTexture.wSq]
    fun_prop
  have heq :
      (fun z => ⟪z.1, z.2⟫_ℝ * X z) =
        (fun z => R z * ((HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) * X z)) := by
    funext z
    dsimp only [R]
    by_cases hw : HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2 = 0
    · have hi : |⟪z.1, z.2⟫_ℝ| ≤ 0 := by
        simpa only [hw] using inner_weight_bound z.1 z.2
      have hz : ⟪z.1, z.2⟫_ℝ = 0 :=
        abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
      simp [hz]
    · field_simp [hw] <;> ring
  have hmeas : AEStronglyMeasurable (fun z => ⟪z.1, z.2⟫_ℝ * X z) μ := by
    rw [heq]
    exact hR.aestronglyMeasurable.mul hK.aestronglyMeasurable
  refine hK.norm.mono' hmeas ?_
  filter_upwards [] with z
  have hw : 0 ≤ HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2 := by
    unfold HubbardTexture.wSq
    positivity
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw] using
    mul_le_mul_of_nonneg_right (inner_weight_bound z.1 z.2) (abs_nonneg (X z))

private lemma pair_second_weight {d m n : ℕ}
    (Ph : Mom d → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin n → Mom d → Fin m → ℂ) (V : ℝ)
    (D : HubbardTexture.PairData (HubbardTexture.momMeasure d) HubbardTexture.wSq Ph ψ V) :
    Integrable
      (fun z : Mom d × Mom d =>
        (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) * HubbardTexture.pairX Ph ψ z.1 z.2)
      ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) ∧
    (∫ z : Mom d × Mom d,
      (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) * HubbardTexture.pairX Ph ψ z.1 z.2
      ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d))) =
      2 * (∫ p, HubbardTexture.wSq p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂HubbardTexture.momMeasure d) := by
  classical
  haveI : (HubbardTexture.momMeasure d).IsAddHaarMeasure := momMeasure_haar d
  have hw : Measurable (HubbardTexture.wSq : Mom d → ℝ) := by
    unfold HubbardTexture.wSq
    fun_prop
  have hw0 : ∀ p : Mom d, 0 ≤ HubbardTexture.wSq p := fun p => sq_nonneg ‖p‖
  obtain ⟨hi, _, hei, _⟩ :=
    HubbardTexture.lemma_5_1_a hw hw0 D HubbardTexture.wSq hw
      ⟨1, fun p => by rw [abs_of_nonneg (hw0 p)]; linarith⟩
  have hs (z : Mom d × Mom d) :
      HubbardTexture.pairX Ph ψ z.2 z.1 = HubbardTexture.pairX Ph ψ z.1 z.2 :=
    (HubbardTexture.pair_symm D z.2 z.1).1
  have hj' : Integrable
      (fun z : Mom d × Mom d => HubbardTexture.wSq z.2 * HubbardTexture.pairX Ph ψ z.2 z.1)
      ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) := by
    exact (integrable_swap_iff
      (f := fun z : Mom d × Mom d =>
        HubbardTexture.wSq z.1 * HubbardTexture.pairX Ph ψ z.1 z.2)).2 hi
  have hj : Integrable
      (fun z : Mom d × Mom d => HubbardTexture.wSq z.2 * HubbardTexture.pairX Ph ψ z.1 z.2)
      ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) :=
    hj'.congr (Filter.Eventually.of_forall fun z =>
      congrArg (fun t : ℝ => HubbardTexture.wSq z.2 * t) (hs z))
  have hej :
      (∫ z : Mom d × Mom d,
        HubbardTexture.wSq z.2 * HubbardTexture.pairX Ph ψ z.1 z.2
        ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d))) =
      ∫ p, HubbardTexture.wSq p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂HubbardTexture.momMeasure d := by
    calc
      _ = ∫ z : Mom d × Mom d,
          HubbardTexture.wSq z.2 * HubbardTexture.pairX Ph ψ z.2 z.1
          ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z =>
          congrArg (fun t : ℝ => HubbardTexture.wSq z.2 * t) (hs z).symm
      _ = ∫ z : Mom d × Mom d,
          HubbardTexture.wSq z.1 * HubbardTexture.pairX Ph ψ z.1 z.2
          ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) := by
        first
        | exact integral_prod_swap
            (fun z : Mom d × Mom d =>
              HubbardTexture.wSq z.1 * HubbardTexture.pairX Ph ψ z.1 z.2)
        | exact (integral_prod_swap
            (fun z : Mom d × Mom d =>
              HubbardTexture.wSq z.1 * HubbardTexture.pairX Ph ψ z.1 z.2)).symm
      _ = _ := hei
  constructor
  · have heq :
        (fun z : Mom d × Mom d =>
          (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) * HubbardTexture.pairX Ph ψ z.1 z.2) =
        (fun z : Mom d × Mom d => HubbardTexture.wSq z.1 * HubbardTexture.pairX Ph ψ z.1 z.2) +
          (fun z : Mom d × Mom d => HubbardTexture.wSq z.2 * HubbardTexture.pairX Ph ψ z.1 z.2) := by
      funext z
      exact add_mul (HubbardTexture.wSq z.1) (HubbardTexture.wSq z.2)
        (HubbardTexture.pairX Ph ψ z.1 z.2)
    rw [heq]
    exact hi.add hj
  · simp_rw [add_mul]
    rw [integral_add hi hj, hei, hej]
    ring

private lemma pair_sub_weight {d n : ℕ}
    (R : Mom d → Matrix (Fin 2) (Fin 2) ℂ)
    (hR : Measurable R)
    (hproj : ∀ x, HubbardTexture.IsProj (R x))
    (htr : Integrable (fun x => (R x).trace.re))
    (ψ : Fin n → Mom d → Fin 2 → ℂ)
    (hframe : HubbardTexture.IsFrame R ψ) :
    Integrable
      (fun z : Mom d × Mom d =>
        HubbardTexture.wSq (z.1 - z.2) *
          HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2)
      ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) ∧
    Integrable
      (fun z : Mom d × Mom d =>
        (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) *
          HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2)
      ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) ∧
    (∫ z : Mom d × Mom d,
      (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) *
        HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2
      ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d))) =
      2 * (∫ p, HubbardTexture.wSq p * ∑ j, ∑ a, ‖hatVec (ψ j) p a‖ ^ 2
        ∂HubbardTexture.momMeasure d) ∧
    (∫ z : Mom d × Mom d,
      HubbardTexture.wSq (z.1 - z.2) *
        HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2
      ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d))) =
      2 * (∫ p, HubbardTexture.wSq p * ∑ j, ∑ a, ‖hatVec (ψ j) p a‖ ^ 2
        ∂HubbardTexture.momMeasure d) -
      2 * (∫ z : Mom d × Mom d,
        ⟪z.1, z.2⟫_ℝ *
          HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2
        ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d))) := by
  have hw : Measurable (HubbardTexture.wSq : Mom d → ℝ) := by
    unfold HubbardTexture.wSq
    fun_prop
  have D := HubbardTexture.pairData_continuum R hR hproj htr ψ hframe HubbardTexture.wSq hw
    (fun p => sq_nonneg ‖p‖) ⟨1, fun p => by dsimp [HubbardTexture.wSq]; linarith⟩
  obtain ⟨hK, hKm⟩ := pair_second_weight (hatMat R) (fun j => hatVec (ψ j))
    (∫ x, (R x).trace.re) D
  have hcross := cross_integrable
    (fun z => HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2)
    ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) hK
  have heq :
      (fun z : Mom d × Mom d =>
        HubbardTexture.wSq (z.1 - z.2) *
          HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2) =
      (fun z : Mom d × Mom d =>
        (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) *
          HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2 -
        2 * (⟪z.1, z.2⟫_ℝ *
          HubbardTexture.pairX (hatMat R) (fun j => hatVec (ψ j)) z.1 z.2)) := by
    funext z
    rw [momentum_sq_sub]
    ring
  refine ⟨?_, hK, hKm, ?_⟩
  · rw [heq]
    exact hK.sub (hcross.const_mul 2)
  · rw [heq, integral_sub hK (hcross.const_mul 2), integral_const_mul, hKm]

private lemma texture_component_contDiff {d : ℕ}
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (f : Mom d → ℂ) (hf : f ∈ testSpace Ω) (a : Fin 2) :
    ContDiff ℝ ∞ (fun x => texPsi χ f x a) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport f
  · have hxo : x ∈ Ω := hf.2.2 hx
    have hc : ContDiffAt ℝ ∞ χ x :=
      (hχ.1 x hxo).contDiffAt (hΩ.mem_nhds hxo)
    have ha : ContDiffAt ℝ ∞ (fun y => χ y a) x := by
      exact
        (contDiff_piLp_apply (p := 2) (i := a) :
          ContDiff ℝ ∞ (fun y : EuclideanSpace ℂ (Fin 2) => y a)).contDiffAt.comp x hc
    exact hf.1.contDiffAt.mul ha
  · have hn : (tsupport f)ᶜ ∈ nhds x :=
      (isClosed_tsupport f).isOpen_compl.mem_nhds hx
    have heq : (fun y => texPsi χ f y a) =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
      filter_upwards [hn] with y hy
      have hz : f y = 0 := by
        by_contra h
        exact hy (subset_closure h)
      simp [texPsi, hz]
    first
    | exact contDiffAt_const.congr_of_eventuallyEq heq
    | exact contDiffAt_const.congr_of_eventuallyEq heq.symm

private lemma texture_component_compact {d : ℕ}
    (χ : Mom d → EuclideanSpace ℂ (Fin 2))
    (f : Mom d → ℂ) (hf : HasCompactSupport f) (a : Fin 2) :
    HasCompactSupport (fun x => texPsi χ f x a) := by
  apply IsCompact.of_isClosed_subset hf (isClosed_tsupport _)
  apply closure_mono
  intro x hx
  change f x ≠ 0
  intro hzero
  apply hx
  simp [texPsi, hzero]

private lemma texI_mixed_eq_gradient {d n : ℕ} (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (hvol : volume Ω < ⊤) (χ : Mom d → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω) :
    (∫ z : Mom d × Mom d,
      ⟪z.1, z.2⟫_ℝ *
        HubbardTexture.pairX (hatMat (texI Ω)) (fun j => hatVec (texPsi χ (f j))) z.1 z.2
      ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d))) =
    ∫ p, HubbardTexture.wSq p * ∑ j, ∑ b, ‖hatVec (texPsi χ (f j)) p b‖ ^ 2
      ∂HubbardTexture.momMeasure d := by
  classical
  have hF : ∀ j b, ContDiff ℝ ∞ fun x => texPsi χ (f j) x b := fun j b =>
    texture_component_contDiff Ω hΩ χ hχ (f j) (hf j) b
  have hc : ∀ j b, HasCompactSupport fun x => texPsi χ (f j) x b := fun j b =>
    texture_component_compact χ (f j) (hf j).2.1 b
  rw [HubbardTexture.fourier_gradient (fun j => texPsi χ (f j)) hF hc,
    HubbardTexture.fourier_mixed (texI Ω) (texI_measurable Ω hΩ) (texI_isProj Ω)
      (texI_trace_integrable Ω hΩ hvol) (fun j => texPsi χ (f j)) hF hc]
  refine Finset.sum_congr rfl fun j _ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hx : x ∈ Ω
  · simp only [texI, if_pos hx, Matrix.one_mulVec, dotProduct, Pi.star_apply,
      Fin.sum_univ_two, Complex.add_re, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · have hzero (b : Fin 2) :
        HubbardTexture.partialD a (fun y => texPsi χ (f j) y b) x = 0 := by
      have hts : tsupport (fun y => texPsi χ (f j) y b) ⊆ tsupport (f j) := by
        apply closure_mono
        intro y hy
        change f j y ≠ 0
        intro hz
        apply hy
        simp [texPsi, hz]
      have hn : x ∉ tsupport (fun y => texPsi χ (f j) y b) :=
        fun hx' => hx ((hf j).2.2 (hts hx'))
      have hz : fderiv ℝ (fun y => texPsi χ (f j) y b) x = 0 :=
        fderiv_of_notMem_tsupport ℝ hn
      simp [HubbardTexture.partialD, hz]
    simp [texI, hx, hzero]

open scoped Pointwise in
private lemma integral_neg_swap {d : ℕ} (g : Mom d × Mom d → ℝ)
    (hg : Integrable g ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d))) :
    Integrable (fun z : Mom d × Mom d => g (-z.2, -z.1))
      ((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) ∧
    ∫ z : Mom d × Mom d, g (-z.2, -z.1)
        ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) =
      ∫ z : Mom d × Mom d, g z
        ∂((HubbardTexture.momMeasure d).prod (HubbardTexture.momMeasure d)) := by
  let ν := HubbardTexture.momMeasure d
  haveI : ν.IsAddHaarMeasure := momMeasure_haar d
  let e : Mom d × Mom d ≃ᵐ Mom d × Mom d :=
    { toFun := fun z => (-z.2, -z.1)
      invFun := fun z => (-z.2, -z.1)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp
      measurable_toFun := by
        change Measurable fun z : Mom d × Mom d => (-z.2, -z.1)
        exact (by fun_prop : Continuous fun z : Mom d × Mom d => (-z.2, -z.1)).measurable
      measurable_invFun := by
        change Measurable fun z : Mom d × Mom d => (-z.2, -z.1)
        exact (by fun_prop : Continuous fun z : Mom d × Mom d => (-z.2, -z.1)).measurable }
  have hneg_meas : Measurable (fun p : Mom d => -p) :=
    (continuous_neg : Continuous fun p : Mom d => -p).measurable
  have hneg : MeasurePreserving (fun p : Mom d => -p) ν ν := by
    refine ⟨hneg_meas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hneg_meas hs]
    have hpre : (fun p : Mom d => -p) ⁻¹' s = (-1 : ℝ) • s := by
      ext p
      constructor
      · intro hp
        exact ⟨-p, hp, by simp⟩
      · rintro ⟨q, hq, rfl⟩
        simpa using hq
    rw [hpre, Measure.addHaar_smul]
    simp
  have hmp : MeasurePreserving e (ν.prod ν) (ν.prod ν) :=
    (hneg.prod hneg).comp Measure.measurePreserving_swap
  constructor
  · exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hg
  · exact hmp.integral_comp' g

/-- **Lemma 5.1.** `𝒬_θ(Γ) = ∑_j ∫_Ω |(∇ + iA) f_j|² + (1 - θ) W |f_j|²`, for orthonormal test functions `f_j` in `Ω`. -/
theorem lemma_5_1 {d n : ℕ} (Ω : Set (Mom d)) (hΩ : IsOpen Ω) (hvol : volume Ω < ⊤) (χ : Mom d → EuclideanSpace ℂ (Fin 2))
    (hχ : IsTexture Ω χ) (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω)
    (ho : ∀ i j, ∫ x, star (f i x) * f j x = if i = j then 1 else 0) (θ : ℝ) :
    timeQ (momMeasure d) θ wSq (hatMat fun x => signN (texP Ω χ x)) (fun j => hatVec (texPsi χ (f j))) =
      ∑ j, texForm Ω χ (1 - θ) (f j) := by
  obtain ⟨hP, hprojP, htrP, _, ψ, hψ, hident⟩ :=
    HubbardTexture.texture_frame Ω hΩ hvol χ hχ f hf ho
  have hframeP : HubbardTexture.IsFrame (texP Ω χ) (fun j => texPsi χ (f j)) := by
    have heq : ψ = fun j => texPsi χ (f j) := funext hident
    rw [← heq]
    exact hψ
  have hframeI : HubbardTexture.IsFrame (texI Ω) (fun j => texPsi χ (f j)) :=
    texI_frame Ω χ f hf hframeP
  let ν := HubbardTexture.momMeasure d
  let Ph := hatMat (texP Ω χ)
  let Qh := hatMat (texI Ω)
  let Nh := hatMat fun x => signN (texP Ω χ x)
  let ψh := fun j => hatVec (texPsi χ (f j))
  have hN_eq : ∀ k, Nh k = (2 : ℂ) • Ph k - Qh k := fun k =>
    (hatMat_signN_props Ω hΩ hvol χ hχ hP k).1
  have hN_tr : ∀ k, Nh k 0 0 + Nh k 1 1 = 0 := fun k =>
    (hatMat_signN_props Ω hΩ hvol χ hχ hP k).2
  obtain ⟨hsubP, hsumP, hsumP_eq, _⟩ :=
    pair_sub_weight (texP Ω χ) hP hprojP htrP (fun j => texPsi χ (f j)) hframeP
  obtain ⟨hsubI, _, _, hsubI_eq⟩ :=
    pair_sub_weight (texI Ω) (texI_measurable Ω hΩ) (texI_isProj Ω)
      (texI_trace_integrable Ω hΩ hvol) (fun j => texPsi χ (f j)) hframeI
  have hsubI_zero :
      ∫ z : Mom d × Mom d,
        HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Qh ψh z.1 z.2
        ∂(ν.prod ν) = 0 := by
    rw [hsubI_eq, texI_mixed_eq_gradient Ω hΩ hvol χ hχ f hf]
    ring
  let g : Mom d × Mom d → ℝ := fun z =>
    HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Nh ψh z.1 z.2
  have hg_eq :
      g = fun z : Mom d × Mom d =>
        2 * (HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Ph ψh z.1 z.2) -
          HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Qh ψh z.1 z.2 := by
    funext z
    dsimp only [g]
    rw [pairX_signN Nh Ph Qh hN_eq ψh z.1 z.2]
    ring
  have hg_int : Integrable g (ν.prod ν) := by
    rw [hg_eq]
    exact (hsubP.const_mul 2).sub hsubI
  have hg_val :
      ∫ z : Mom d × Mom d, g z ∂(ν.prod ν) =
        2 * ∫ z : Mom d × Mom d,
          HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Ph ψh z.1 z.2
          ∂(ν.prod ν) := by
    rw [hg_eq, integral_sub (hsubP.const_mul 2) hsubI, integral_const_mul, hsubI_zero, sub_zero]
  obtain ⟨hg_swap_int, hg_swap_val⟩ := integral_neg_swap g hg_int
  have hSN_eq :
      (fun z : Mom d × Mom d =>
        HubbardTexture.wSq (z.1 - z.2) * pairSN Nh ψh z.1 z.2) =
      (fun z : Mom d × Mom d => g z + g (-z.2, -z.1)) := by
    funext z
    dsimp only [g, pairSN]
    rw [pairX_trevHat Nh hN_tr ψh z.1 z.2]
    have hsub : -z.2 - -z.1 = z.1 - z.2 := by abel
    rw [hsub]
    ring
  have hSN_val :
      ∫ z : Mom d × Mom d,
        HubbardTexture.wSq (z.1 - z.2) * pairSN Nh ψh z.1 z.2 ∂(ν.prod ν) =
      4 * ∫ z : Mom d × Mom d,
        HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Ph ψh z.1 z.2 ∂(ν.prod ν) := by
    rw [hSN_eq, integral_add hg_int hg_swap_int, hg_swap_val, hg_val]
    ring
  have hpairQ_eq :
      HubbardTexture.pairQ ν θ HubbardTexture.wSq Ph ψh =
        (∫ p, HubbardTexture.wSq p * ∑ j, ∑ a, ‖ψh j p a‖ ^ 2 ∂ν) -
        θ / 2 * ∫ z : Mom d × Mom d,
          HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Ph ψh z.1 z.2 ∂(ν.prod ν) := by
    unfold HubbardTexture.pairQ
    have hsplit :
        (fun z : Mom d × Mom d =>
          (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2 -
            θ * HubbardTexture.wSq (z.1 - z.2)) * HubbardTexture.pairX Ph ψh z.1 z.2) =
        (fun z : Mom d × Mom d =>
          (HubbardTexture.wSq z.1 + HubbardTexture.wSq z.2) * HubbardTexture.pairX Ph ψh z.1 z.2 -
          θ * (HubbardTexture.wSq (z.1 - z.2) * HubbardTexture.pairX Ph ψh z.1 z.2)) := by
      funext z
      ring
    rw [hsplit, integral_sub hsumP (hsubP.const_mul θ), integral_const_mul, hsumP_eq]
    ring
  have htimeQ_eq :
      timeQ (momMeasure d) θ wSq Nh ψh =
        HubbardTexture.pairQ ν θ HubbardTexture.wSq Ph ψh := by
    unfold timeQ
    rw [momMeasure_eq, wSq_eq]
    change (∫ p, HubbardTexture.wSq p * ∑ j, ∑ a, ‖ψh j p a‖ ^ 2 ∂ν) -
      θ / 8 * ∫ z : Mom d × Mom d,
        HubbardTexture.wSq (z.1 - z.2) * pairSN Nh ψh z.1 z.2 ∂(ν.prod ν) = _
    rw [hSN_val, hpairQ_eq]
    ring
  rw [htimeQ_eq]
  exact HubbardTexture.lemma_5_2 Ω hΩ hvol χ hχ f hf ho θ

end HubbardPlane
