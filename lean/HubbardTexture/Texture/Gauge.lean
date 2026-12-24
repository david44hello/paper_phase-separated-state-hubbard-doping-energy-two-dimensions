-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Texture.Defs
public import HubbardTexture.Pair.Continuum
public import HubbardTexture.Texture.Fourier

/-! # Lemma 5.2: the form `𝒬_θ` in position space -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff Matrix

variable {d m n : ℕ}

/-- `dp / (2π)^d` is a Haar measure. -/
private theorem momMeasure_haar (d : ℕ) : (momMeasure d).IsAddHaarMeasure := by
  have h0 : ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ ≠ 0 := by
    have hpos : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹ := inv_pos.mpr (pow_pos Real.two_pi_pos d)
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  unfold momMeasure
  exact Measure.IsAddHaarMeasure.smul _ h0 ENNReal.ofReal_ne_top

private lemma texture_unit_sum
    (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (hχ : IsTexture Ω χ) {x : Mom d} (hx : x ∈ Ω) :
    ∑ a, star (χ x a) * χ x a = 1 := by
  have h : ⟪χ x, χ x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hχ.2 x hx]
    norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  change (∑ a, χ x a * star (χ x a)) = 1 at h
  simpa only [mul_comm] using h

private lemma test_eq_zero_of_not_mem
    {Ω : Set (Mom d)} {f : Mom d → ℂ} (hf : f ∈ testSpace Ω)
    {x : Mom d} (hx : x ∉ Ω) :
    f x = 0 := by
  by_contra h
  exact hx (hf.2.2 (subset_closure h))

private lemma texture_projection_isProj
    (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (hχ : IsTexture Ω χ) (x : Mom d) :
    IsProj (texP Ω χ x) := by
  classical
  by_cases hx : x ∈ Ω
  · have hs := texture_unit_sum Ω χ hχ hx
    constructor
    · ext a b
      change star (texP Ω χ x b a) = texP Ω χ x a b
      simp [texP, hx, mul_comm]
    · ext a b
      change (∑ c, texP Ω χ x a c * texP Ω χ x c b) =
        texP Ω χ x a b
      simp only [texP, if_pos hx, Matrix.of_apply]
      calc
        (∑ c, (χ x a * star (χ x c)) * (χ x c * star (χ x b))) =
            χ x a * (∑ c, star (χ x c) * χ x c) * star (χ x b) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro c hc
          ring
        _ = χ x a * star (χ x b) := by rw [hs]; ring
  · simp [texP, hx, IsProj]

open Classical in
private lemma texture_projection_trace
    (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (hχ : IsTexture Ω χ) (x : Mom d) :
    (texP Ω χ x).trace.re = (if x ∈ Ω then 1 else 0 : ℝ) := by
  classical
  by_cases hx : x ∈ Ω
  · have hs := texture_unit_sum Ω χ hχ hx
    have ht : (texP Ω χ x).trace = 1 := by
      unfold texP
      rw [if_pos hx]
      change (∑ a, χ x a * star (χ x a)) = 1
      simpa only [mul_comm] using hs
    simp [ht, hx]
  · simp [texP, hx]

private lemma texture_projection_measurable
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ) :
    Measurable (texP Ω χ) := by
  classical
  have hc (a : Fin m) : ContinuousOn (fun x => χ x a) Ω := by
    exact
      (contDiff_piLp_apply (p := 2) (i := a) :
        ContDiff ℝ ∞ (fun y : EuclideanSpace ℂ (Fin m) => y a)).continuous.comp_continuousOn
          hχ.1.continuousOn
  change Measurable
    (Ω.piecewise
      (fun x => Matrix.of fun a b => χ x a * star (χ x b))
      (fun _ => (0 : Matrix (Fin m) (Fin m) ℂ)))
  refine ContinuousOn.measurable_piecewise ?_ continuous_const.continuousOn hΩ.measurableSet
  apply continuousOn_pi.2
  intro a
  apply continuousOn_pi.2
  intro b
  exact (hc a).mul (hc b).star

private lemma texture_component_contDiff
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Mom d → ℂ) (hf : f ∈ testSpace Ω) (a : Fin m) :
    ContDiff ℝ ∞ (fun x => texPsi χ f x a) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport f
  · have hxo : x ∈ Ω := hf.2.2 hx
    have hc : ContDiffAt ℝ ∞ χ x :=
      (hχ.1 x hxo).contDiffAt (hΩ.mem_nhds hxo)
    have ha : ContDiffAt ℝ ∞ (fun y => χ y a) x := by
      exact
        (contDiff_piLp_apply (p := 2) (i := a) :
          ContDiff ℝ ∞ (fun y : EuclideanSpace ℂ (Fin m) => y a)).contDiffAt.comp x hc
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

private lemma texture_component_compact
    (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (f : Mom d → ℂ) (hf : HasCompactSupport f) (a : Fin m) :
    HasCompactSupport (fun x => texPsi χ f x a) := by
  apply IsCompact.of_isClosed_subset hf (isClosed_tsupport _)
  apply closure_mono
  intro x hx
  change f x ≠ 0
  intro hzero
  apply hx
  simp [texPsi, hzero]

private lemma texture_norm_sq_compact
    {E : Type*} [NormedAddCommGroup E] {g : Mom d → E}
    (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => ‖g x‖ ^ 2) := by
  apply IsCompact.of_isClosed_subset hg (isClosed_tsupport _)
  apply closure_mono
  intro x hx
  change g x ≠ 0
  intro hzero
  apply hx
  simp [hzero]

private lemma texture_schwartz_weight_bound
    (g : SchwartzMap (Mom d) ℂ) (k : ℕ) :
    ∃ C : ℝ, ∀ p : Mom d, (1 + ‖p‖) ^ k * ‖g p‖ ≤ C := by
  obtain ⟨C₀, _, hC₀⟩ := g.decay 0 0
  obtain ⟨C₁, _, hC₁⟩ := g.decay k 0
  have hzero : ∀ p : Mom d, ‖g p‖ ≤ C₀ := by
    intro p
    simpa using hC₀ p
  have hk : ∀ p : Mom d, ‖p‖ ^ k * ‖g p‖ ≤ C₁ := by
    intro p
    simpa using hC₁ p
  refine ⟨(2 : ℝ) ^ k * max C₀ C₁, ?_⟩
  intro p
  by_cases hp : ‖p‖ ≤ 1
  · calc
      (1 + ‖p‖) ^ k * ‖g p‖ ≤ (2 : ℝ) ^ k * ‖g p‖ := by
        gcongr <;> linarith [norm_nonneg p]
      _ ≤ (2 : ℝ) ^ k * max C₀ C₁ :=
        mul_le_mul_of_nonneg_left
          ((hzero p).trans (le_max_left _ _)) (by positivity)
  · have hp' : 1 ≤ ‖p‖ := by linarith
    calc
      (1 + ‖p‖) ^ k * ‖g p‖ ≤ (2 * ‖p‖) ^ k * ‖g p‖ := by
        gcongr <;> linarith [norm_nonneg p]
      _ = (2 : ℝ) ^ k * (‖p‖ ^ k * ‖g p‖) := by
        rw [mul_pow]
        ring
      _ ≤ (2 : ℝ) ^ k * max C₀ C₁ :=
        mul_le_mul_of_nonneg_left
          ((hk p).trans (le_max_right _ _)) (by positivity)

private lemma texture_schwartz_scaled_weight_bound
    (g : SchwartzMap (Mom d) ℂ) (c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    ∃ C : ℝ, ∀ p : Mom d, (1 + ‖p‖) ^ k * ‖g (c • p)‖ ≤ C := by
  obtain ⟨C, hC⟩ := texture_schwartz_weight_bound g k
  refine ⟨(1 + ‖c⁻¹‖) ^ k * C, ?_⟩
  intro p
  have hnorm : ‖p‖ = ‖c⁻¹‖ * ‖c • p‖ := by
    calc
      ‖p‖ = ‖c⁻¹ • (c • p)‖ := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = ‖c⁻¹‖ * ‖c • p‖ := norm_smul _ _
  have hbase :
      1 + ‖p‖ ≤ (1 + ‖c⁻¹‖) * (1 + ‖c • p‖) := by
    rw [hnorm]
    nlinarith [norm_nonneg (c⁻¹), norm_nonneg (c • p)]
  calc
    (1 + ‖p‖) ^ k * ‖g (c • p)‖ ≤
        ((1 + ‖c⁻¹‖) * (1 + ‖c • p‖)) ^ k * ‖g (c • p)‖ := by
      gcongr <;> first | exact hbase | positivity
    _ = (1 + ‖c⁻¹‖) ^ k * ((1 + ‖c • p‖) ^ k * ‖g (c • p)‖) := by
      rw [mul_pow]
      ring
    _ ≤ (1 + ‖c⁻¹‖) ^ k * C :=
      mul_le_mul_of_nonneg_left (hC (c • p)) (by positivity)

private lemma texture_hatC_fourier
    (g : SchwartzMap (Mom d) ℂ) (p : Mom d) :
    hatC (g : Mom d → ℂ) p =
      (FourierTransform.fourier g : SchwartzMap (Mom d) ℂ)
        ((2 * Real.pi)⁻¹ • p) := by
  change hatC (g : Mom d → ℂ) p =
    VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (Mom d)) (g : Mom d → ℂ) ((2 * Real.pi)⁻¹ • p)
  rw [hatC, Real.vector_fourierIntegral_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change Complex.exp (-(Complex.I * (⟪p, x⟫_ℝ : ℂ))) * g x =
    Complex.exp
      (((-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • p⟫_ℝ : ℝ) : ℂ) *
        Complex.I) * g x
  have htwo : (2 * Real.pi : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hphase :
      -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • p⟫_ℝ = -⟪p, x⟫_ℝ := by
    rw [inner_smul_right]
    calc
      -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, p⟫_ℝ) =
          -((2 * Real.pi) * (2 * Real.pi)⁻¹) * ⟪x, p⟫_ℝ := by ring
      _ = -⟪x, p⟫_ℝ := by
        rw [mul_inv_cancel₀ htwo]
        ring
      _ = -⟪p, x⟫_ℝ := by rw [real_inner_comm]
  rw [hphase]
  apply congrArg (fun z : ℂ => Complex.exp z * g x)
  simp only [Complex.ofReal_neg]
  ring

private lemma rapidDecay_of_contDiff_hasCompactSupport
    (ψ : Mom d → Fin m → ℂ)
    (hsmooth : ∀ a, ContDiff ℝ ∞ (fun x => ψ x a))
    (hcompact : ∀ a, HasCompactSupport (fun x => ψ x a)) :
    RapidDecay ψ := by
  classical
  let g : Fin m → SchwartzMap (Mom d) ℂ :=
    fun a => (hcompact a).toSchwartzMap (hsmooth a)
  let G : Fin m → SchwartzMap (Mom d) ℂ :=
    fun a => FourierTransform.fourier (g a)
  have hhat (p : Mom d) (a : Fin m) :
      hatVec ψ p a = G a ((2 * Real.pi)⁻¹ • p) := by
    exact texture_hatC_fourier (g a) p
  intro k
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) :=
    inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  choose C hC using
    fun a : Fin m =>
      texture_schwartz_scaled_weight_bound (G a) ((2 * Real.pi)⁻¹) hc k
  refine ⟨∑ a, max (C a) 0, ?_⟩
  intro p a
  rw [hhat p a]
  calc
    (1 + ‖p‖) ^ k * ‖G a ((2 * Real.pi)⁻¹ • p)‖ ≤ C a := hC a p
    _ ≤ max (C a) 0 := le_max_left _ _
    _ ≤ ∑ b, max (C b) 0 :=
      Finset.single_le_sum
        (fun b _ => le_max_right (C b) 0) (Finset.mem_univ a)

private lemma texture_dot
    (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (hχ : IsTexture Ω χ) (f : Fin n → Mom d → ℂ)
    (hf : ∀ j, f j ∈ testSpace Ω) (i j : Fin n) (x : Mom d) :
    star (texPsi χ (f i) x) ⬝ᵥ texPsi χ (f j) x =
      star (f i x) * f j x := by
  classical
  by_cases hx : x ∈ Ω
  · have hs := texture_unit_sum Ω χ hχ hx
    calc
      star (texPsi χ (f i) x) ⬝ᵥ texPsi χ (f j) x =
          (star (f i x) * f j x) * (∑ a, star (χ x a) * χ x a) := by
        change (∑ a, star (f i x * χ x a) * (f j x * χ x a)) =
          (star (f i x) * f j x) * (∑ a, star (χ x a) * χ x a)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [star_mul]
        ring
      _ = star (f i x) * f j x := by rw [hs]; ring
  · have hz := test_eq_zero_of_not_mem (hf j) hx
    simp [dotProduct, texPsi, hz]

private lemma texture_carried
    (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (hχ : IsTexture Ω χ) (f : Mom d → ℂ)
    (hf : f ∈ testSpace Ω) (x : Mom d) :
    texP Ω χ x *ᵥ texPsi χ f x = texPsi χ f x := by
  classical
  ext a
  by_cases hx : x ∈ Ω
  · have hs := texture_unit_sum Ω χ hχ hx
    change (∑ b, texP Ω χ x a b * texPsi χ f x b) = texPsi χ f x a
    simp only [texP, if_pos hx, Matrix.of_apply, texPsi]
    calc
      (∑ b, (χ x a * star (χ x b)) * (f x * χ x b)) =
          (f x * χ x a) * (∑ b, star (χ x b) * χ x b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = f x * χ x a := by rw [hs]; ring
  · have hz := test_eq_zero_of_not_mem hf hx
    simp [texP, hx, texPsi, hz, Matrix.mulVec, dotProduct]

/-- `χ f_1, …, χ f_n` is a frame for `P = 1_Ω |χ⟩⟨χ|`, if `f_1, …, f_n` are orthonormal test functions. -/
theorem texture_frame (Ω : Set (Mom d)) (hΩ : IsOpen Ω) (hvol : volume Ω < ⊤) (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (hχ : IsTexture Ω χ) (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω)
    (ho : ∀ i j, ∫ x, star (f i x) * f j x = if i = j then 1 else 0) :
    Measurable (texP Ω χ) ∧ (∀ x, IsProj (texP Ω χ x)) ∧ Integrable (fun x => (texP Ω χ x).trace.re) ∧
      ∫ x, (texP Ω χ x).trace.re = (volume Ω).toReal ∧
      ∃ ψ : Fin n → Mom d → Fin m → ℂ, IsFrame (texP Ω χ) ψ ∧ ∀ j, ψ j = texPsi χ (f j) := by
  classical
  have htrace : (fun x => (texP Ω χ x).trace.re) =
      Ω.indicator (fun _ => (1 : ℝ)) := by
    funext x
    rw [texture_projection_trace Ω χ hχ x]
    by_cases hx : x ∈ Ω <;> simp [hx]
  have hint : Integrable (fun x => (texP Ω χ x).trace.re) := by
    rw [htrace, integrable_indicator_iff hΩ.measurableSet]
    exact integrableOn_const (ne_of_lt hvol)
  have hvalue : (∫ x, (texP Ω χ x).trace.re) = (volume Ω).toReal := by
    rw [htrace, integral_indicator hΩ.measurableSet]
    simp [Measure.real]
  refine ⟨texture_projection_measurable Ω hΩ χ hχ,
    fun x => texture_projection_isProj Ω χ hχ x, hint, hvalue, ?_⟩
  refine ⟨fun j => texPsi χ (f j), ?_, fun _ => rfl⟩
  refine {
    measurable := ?_
    square_integrable := ?_
    orthonormal := ?_
    carried := ?_
    decay := ?_
  }
  · intro j
    apply measurable_pi_lambda
    intro a
    exact (texture_component_contDiff Ω hΩ χ hχ (f j) (hf j) a).continuous.measurable
  · intro j a
    have hs := texture_component_contDiff Ω hΩ χ hχ (f j) (hf j) a
    have hc := texture_component_compact χ (f j) (hf j).2.1 a
    exact (hs.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (texture_norm_sq_compact hc)
  · intro i j
    calc
      (∫ x, star (texPsi χ (f i) x) ⬝ᵥ texPsi χ (f j) x) =
          ∫ x, star (f i x) * f j x :=
        integral_congr_ae
          (Filter.Eventually.of_forall (texture_dot Ω χ hχ f hf i j))
      _ = if i = j then 1 else 0 := ho i j
  · intro j
    exact Filter.Eventually.of_forall
      (fun x => texture_carried Ω χ hχ (f j) (hf j) x)
  · intro j
    exact rapidDecay_of_contDiff_hasCompactSupport (texPsi χ (f j))
      (fun a => texture_component_contDiff Ω hΩ χ hχ (f j) (hf j) a)
      (fun a => texture_component_compact χ (f j) (hf j).2.1 a)

private lemma texture_unit_gauge_norm
    (c t : EuclideanSpace ℂ (Fin m)) (hc : ‖c‖ = 1)
    (u v : ℂ) (θ : ℝ) :
    (1 - θ) * ‖u • c + v • t‖ ^ 2 +
        θ * ‖⟪c, u • c + v • t⟫_ℂ‖ ^ 2 =
      ‖u + ⟪c, t⟫_ℂ * v‖ ^ 2 +
        (1 - θ) * (‖t‖ ^ 2 - ‖⟪c, t⟫_ℂ‖ ^ 2) * ‖v‖ ^ 2 := by
  have hcross :
      ⟪u • c, v • t⟫_ℂ = ⟪u, ⟪c, t⟫_ℂ * v⟫_ℂ := by
    simp only [inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring
  have hinner :
      ⟪c, u • c + v • t⟫_ℂ = u + ⟪c, t⟫_ℂ * v := by
    simp [inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hc, mul_comm]
  have hnorm :
      ‖u • c + v • t‖ ^ 2 =
        ‖u + ⟪c, t⟫_ℂ * v‖ ^ 2 +
          (‖t‖ ^ 2 - ‖⟪c, t⟫_ℂ‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hcross]
    simp only [norm_smul, norm_mul, hc, mul_one, mul_pow]
    ring
  rw [hinner, hnorm]
  ring

private lemma texture_lift_partialD
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Mom d → ℂ) (hf : f ∈ testSpace Ω)
    (a : Fin d) {x : Mom d} (hx : x ∈ Ω) :
    partialD a (fun y => f y • χ y) x =
      partialD a f x • χ x + f x • partialD a χ x := by
  have hf' : DifferentiableAt ℝ f x :=
    hf.1.contDiffAt.differentiableAt (by simp)
  have hc' : DifferentiableAt ℝ χ x :=
    ((hχ.1 x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  unfold partialD
  change (fderiv ℝ (f • χ) x) (EuclideanSpace.single a 1) = _
  rw [fderiv_smul hf' hc']
  simp [add_comm]

private lemma texture_lift_partialD_zero
    {Ω : Set (Mom d)} (χ : Mom d → EuclideanSpace ℂ (Fin m))
    {f : Mom d → ℂ} (hf : f ∈ testSpace Ω)
    (a : Fin d) {x : Mom d} (hx : x ∉ Ω) :
    partialD a (fun y => f y • χ y) x = 0 := by
  have hs : tsupport (fun y => f y • χ y) ⊆ tsupport f := by
    apply closure_mono
    intro y hy
    change f y ≠ 0
    intro hz
    apply hy
    simp [hz]
  have hn : x ∉ tsupport (fun y => f y • χ y) :=
    fun hx' => hx (hf.2.2 (hs hx'))
  have hz : fderiv ℝ (fun y => f y • χ y) x = 0 :=
    fderiv_of_notMem_tsupport ℝ hn
  simp [partialD, hz]

private lemma texture_position_form
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Mom d → ℂ) (hf : f ∈ testSpace Ω) (θ : ℝ) :
    (∫ x, ∑ a : Fin d,
      ((1 - θ) * ‖partialD a (fun y => f y • χ y) x‖ ^ 2 +
        θ * ‖⟪χ x, partialD a (fun y => f y • χ y) x⟫_ℂ‖ ^ 2)) =
      texForm Ω χ (1 - θ) f := by
  classical
  unfold texForm
  rw [← integral_indicator hΩ.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx]
    calc
      _ = ∑ a : Fin d,
          (‖partialD a f x + berry χ a x * f x‖ ^ 2 +
            (1 - θ) * (‖partialD a χ x‖ ^ 2 - ‖berry χ a x‖ ^ 2) *
              ‖f x‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [texture_lift_partialD Ω hΩ χ hχ f hf a hx]
        simpa only [berry] using
          texture_unit_gauge_norm (χ x) (partialD a χ x) (hχ.2 x hx)
            (partialD a f x) (f x) θ
      _ = _ := by
        simp only [texW, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  · rw [Set.indicator_of_notMem hx]
    apply Finset.sum_eq_zero
    intro a ha
    simp [texture_lift_partialD_zero χ hf a hx]

private lemma texture_momentum_sq_sub (p q : Mom d) :
    wSq (p - q) = wSq p + wSq q - 2 * ⟪p, q⟫_ℝ := by
  have hs (r : Mom d) : ⟪r, r⟫_ℝ = ‖r‖ ^ 2 := by
    simpa using real_inner_self_eq_norm_sq r
  have h := hs (p - q)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hs p, hs q] at h
  change ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * ⟪p, q⟫_ℝ
  linarith only [h, real_inner_comm p q]

private lemma texture_inner_weight_bound (p q : Mom d) :
    |⟪p, q⟫_ℝ| ≤ wSq p + wSq q := by
  have hm := texture_momentum_sq_sub p q
  have hp := texture_momentum_sq_sub p (-q)
  simp only [wSq, inner_neg_right, norm_neg] at hm hp
  unfold wSq
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg ‖p - q‖, sq_nonneg ‖p - (-q)‖,
      sq_nonneg ‖p‖, sq_nonneg ‖q‖]

private lemma texture_cross_integrable
    (X : Mom d × Mom d → ℝ) (μ : Measure (Mom d × Mom d))
    (hK : Integrable (fun z => (wSq z.1 + wSq z.2) * X z) μ) :
    Integrable (fun z => ⟪z.1, z.2⟫_ℝ * X z) μ := by
  let R : Mom d × Mom d → ℝ :=
    fun z => ⟪z.1, z.2⟫_ℝ / (wSq z.1 + wSq z.2)
  have hR : Measurable R := by
    dsimp [R, wSq]
    fun_prop
  have heq :
      (fun z => ⟪z.1, z.2⟫_ℝ * X z) =
        (fun z => R z * ((wSq z.1 + wSq z.2) * X z)) := by
    funext z
    dsimp only [R]
    by_cases hw : wSq z.1 + wSq z.2 = 0
    · have hi : |⟪z.1, z.2⟫_ℝ| ≤ 0 := by
        simpa only [hw] using texture_inner_weight_bound z.1 z.2
      have hz : ⟪z.1, z.2⟫_ℝ = 0 :=
        abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
      simp [hz]
    · field_simp [hw] <;> ring
  have hmeas : AEStronglyMeasurable (fun z => ⟪z.1, z.2⟫_ℝ * X z) μ := by
    rw [heq]
    exact hR.aestronglyMeasurable.mul hK.aestronglyMeasurable
  refine hK.norm.mono' hmeas ?_
  filter_upwards [] with z
  have hw : 0 ≤ wSq z.1 + wSq z.2 := by
    unfold wSq
    positivity
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw] using
    mul_le_mul_of_nonneg_right
      (texture_inner_weight_bound z.1 z.2) (abs_nonneg (X z))

private lemma texture_pairQ_split
    (θ : ℝ) (Ph : Mom d → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin n → Mom d → Fin m → ℂ)
    (hK : Integrable
      (fun z : Mom d × Mom d =>
        (wSq z.1 + wSq z.2) * pairX Ph ψ z.1 z.2)
      ((momMeasure d).prod (momMeasure d))) :
    pairQ (momMeasure d) θ wSq Ph ψ =
      (1 - θ) / 2 *
        (∫ z : Mom d × Mom d,
          (wSq z.1 + wSq z.2) * pairX Ph ψ z.1 z.2
          ∂((momMeasure d).prod (momMeasure d))) +
      θ *
        (∫ z : Mom d × Mom d,
          ⟪z.1, z.2⟫_ℝ * pairX Ph ψ z.1 z.2
          ∂((momMeasure d).prod (momMeasure d))) := by
  have hcross := texture_cross_integrable
    (fun z => pairX Ph ψ z.1 z.2)
    ((momMeasure d).prod (momMeasure d)) hK
  have heq :
      (fun z : Mom d × Mom d =>
        (wSq z.1 + wSq z.2 - θ * wSq (z.1 - z.2)) *
          pairX Ph ψ z.1 z.2) =
      (fun z : Mom d × Mom d =>
        (1 - θ) * ((wSq z.1 + wSq z.2) * pairX Ph ψ z.1 z.2) +
          (2 * θ) * (⟪z.1, z.2⟫_ℝ * pairX Ph ψ z.1 z.2)) := by
    funext z
    rw [texture_momentum_sq_sub]
    ring
  unfold pairQ
  rw [heq, integral_add (hK.const_mul (1 - θ)) (hcross.const_mul (2 * θ)),
    integral_const_mul, integral_const_mul]
  ring

private lemma texture_position_integrable
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Mom d → ℂ) (hf : f ∈ testSpace Ω) :
    Integrable (fun x => ∑ a : Fin d,
      ‖partialD a (fun y => f y • χ y) x‖ ^ 2) ∧
    Integrable (fun x => ∑ a : Fin d,
      ‖⟪χ x, partialD a (fun y => f y • χ y) x⟫_ℂ‖ ^ 2) := by
  classical
  let g : Mom d → EuclideanSpace ℂ (Fin m) := fun y => f y • χ y
  have hs : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport f
    · have hxo : x ∈ Ω := hf.2.2 hx
      have hc : ContDiffAt ℝ ∞ χ x :=
        (hχ.1 x hxo).contDiffAt (hΩ.mem_nhds hxo)
      exact hf.1.contDiffAt.smul hc
    · have hn : (tsupport f)ᶜ ∈ nhds x :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds hx
      have heq : g =ᶠ[nhds x]
          (fun _ => (0 : EuclideanSpace ℂ (Fin m))) := by
        filter_upwards [hn] with y hy
        have hz : f y = 0 := by
          by_contra h
          exact hy (subset_closure h)
        simp [g, hz]
      first
      | exact contDiffAt_const.congr_of_eventuallyEq heq
      | exact contDiffAt_const.congr_of_eventuallyEq heq.symm
  have hts : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    change f x ≠ 0
    intro hz
    apply hx
    simp [g, hz]
  have hzero (a : Fin d) {x : Mom d} (hx : x ∉ tsupport f) :
      partialD a g x = 0 := by
    have hn : x ∉ tsupport g := fun hx' => hx (hts hx')
    have hz : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ hn
    simp [partialD, hz]
  have hderiv (a : Fin d) : Continuous (partialD a g) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ g) :=
      hs.fderiv_right (by simp)
    change Continuous (fun x => fderiv ℝ g x (EuclideanSpace.single a 1))
    exact (hfd.clm_apply contDiff_const).continuous
  have hcompact (a : Fin d) : HasCompactSupport (partialD a g) := by
    apply IsCompact.of_isClosed_subset hf.2.1 (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport f)
    intro x hx
    by_contra hn
    exact hx (hzero a hn)
  have hinner (a : Fin d) :
      Continuous (fun x => ⟪χ x, partialD a g x⟫_ℂ) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport f
    · have hc : ContinuousAt χ x :=
        hχ.1.continuousOn.continuousAt (hΩ.mem_nhds (hf.2.2 hx))
      have hd : ContinuousAt (partialD a g) x := (hderiv a).continuousAt
      fun_prop
    · have hn : (tsupport f)ᶜ ∈ nhds x :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds hx
      have heq :
          (fun y => ⟪χ y, partialD a g y⟫_ℂ) =ᶠ[nhds x]
            (fun _ => (0 : ℂ)) := by
        filter_upwards [hn] with y hy
        simp [hzero a hy]
      first
      | exact continuousAt_const.congr_of_eventuallyEq heq
      | exact continuousAt_const.congr_of_eventuallyEq heq.symm
  have hinner_compact (a : Fin d) :
      HasCompactSupport (fun x => ⟪χ x, partialD a g x⟫_ℂ) := by
    apply IsCompact.of_isClosed_subset hf.2.1 (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport f)
    intro x hx
    by_contra hn
    apply hx
    simp [hzero a hn]
  constructor
  · exact integrable_finset_sum _ fun a _ =>
      ((hderiv a).norm.pow 2).integrable_of_hasCompactSupport
        (texture_norm_sq_compact (hcompact a))
  · exact integrable_finset_sum _ fun a _ =>
      ((hinner a).norm.pow 2).integrable_of_hasCompactSupport
        (texture_norm_sq_compact (hinner_compact a))

private lemma texture_pair_second_weight
    (Ph : Mom d → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin n → Mom d → Fin m → ℂ) (V : ℝ)
    (D : PairData (momMeasure d) wSq Ph ψ V) :
    Integrable
      (fun z : Mom d × Mom d =>
        (wSq z.1 + wSq z.2) * pairX Ph ψ z.1 z.2)
      ((momMeasure d).prod (momMeasure d)) ∧
    (∫ z : Mom d × Mom d,
      (wSq z.1 + wSq z.2) * pairX Ph ψ z.1 z.2
      ∂((momMeasure d).prod (momMeasure d))) =
      2 * (∫ p, wSq p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂momMeasure d) := by
  classical
  haveI : (momMeasure d).IsAddHaarMeasure := momMeasure_haar d
  have hw : Measurable (wSq : Mom d → ℝ) := by
    unfold wSq
    fun_prop
  have hw0 : ∀ p : Mom d, 0 ≤ wSq p := fun p => sq_nonneg ‖p‖
  obtain ⟨hi, _, hei, _⟩ :=
    lemma_5_1_a hw hw0 D wSq hw
      ⟨1, fun p => by rw [abs_of_nonneg (hw0 p)]; linarith⟩
  have hs (z : Mom d × Mom d) :
      pairX Ph ψ z.2 z.1 = pairX Ph ψ z.1 z.2 :=
    (pair_symm D z.2 z.1).1
  have hj' : Integrable
      (fun z : Mom d × Mom d => wSq z.2 * pairX Ph ψ z.2 z.1)
      ((momMeasure d).prod (momMeasure d)) := by
    exact (integrable_swap_iff
      (f := fun z : Mom d × Mom d => wSq z.1 * pairX Ph ψ z.1 z.2)).2 hi
  have hj : Integrable
      (fun z : Mom d × Mom d => wSq z.2 * pairX Ph ψ z.1 z.2)
      ((momMeasure d).prod (momMeasure d)) :=
    hj'.congr (Filter.Eventually.of_forall fun z =>
      congrArg (fun t : ℝ => wSq z.2 * t) (hs z))
  have hej :
      (∫ z : Mom d × Mom d,
        wSq z.2 * pairX Ph ψ z.1 z.2
        ∂((momMeasure d).prod (momMeasure d))) =
      ∫ p, wSq p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂momMeasure d := by
    calc
      _ = ∫ z : Mom d × Mom d,
          wSq z.2 * pairX Ph ψ z.2 z.1
          ∂((momMeasure d).prod (momMeasure d)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z =>
          congrArg (fun t : ℝ => wSq z.2 * t) (hs z).symm
      _ = ∫ z : Mom d × Mom d,
          wSq z.1 * pairX Ph ψ z.1 z.2
          ∂((momMeasure d).prod (momMeasure d)) := by
        first
        | exact integral_prod_swap
            (fun z : Mom d × Mom d => wSq z.1 * pairX Ph ψ z.1 z.2)
        | exact (integral_prod_swap
            (fun z : Mom d × Mom d => wSq z.1 * pairX Ph ψ z.1 z.2)).symm
      _ = _ := hei
  constructor
  · have heq :
        (fun z : Mom d × Mom d =>
          (wSq z.1 + wSq z.2) * pairX Ph ψ z.1 z.2) =
        (fun z : Mom d × Mom d => wSq z.1 * pairX Ph ψ z.1 z.2) +
          (fun z : Mom d × Mom d => wSq z.2 * pairX Ph ψ z.1 z.2) := by
      funext z
      exact add_mul (wSq z.1) (wSq z.2) (pairX Ph ψ z.1 z.2)
    rw [heq]
    exact hi.add hj
  · simp_rw [add_mul]
    rw [integral_add hi hj, hei, hej]
    ring

private lemma texture_fourier_energy_identities
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω)
    (hP : Measurable (texP Ω χ))
    (hproj : ∀ x, IsProj (texP Ω χ x))
    (htr : Integrable (fun x => (texP Ω χ x).trace.re))
    (hframe : IsFrame (texP Ω χ) (fun j => texPsi χ (f j))) :
    (∫ p, wSq p * ∑ j, ∑ b, ‖hatVec (texPsi χ (f j)) p b‖ ^ 2
      ∂momMeasure d) =
      (∑ j, ∫ x, ∑ a : Fin d,
        ‖partialD a (fun y => f j y • χ y) x‖ ^ 2) ∧
    (∫ z : Mom d × Mom d,
      ⟪z.1, z.2⟫_ℝ *
        pairX (hatMat (texP Ω χ)) (fun j => hatVec (texPsi χ (f j))) z.1 z.2
      ∂((momMeasure d).prod (momMeasure d))) =
      ∑ j, ∫ x, ∑ a : Fin d,
        ‖⟪χ x, partialD a (fun y => f j y • χ y) x⟫_ℂ‖ ^ 2 := by
  classical
  have hF : ∀ j b, ContDiff ℝ ∞ fun x => texPsi χ (f j) x b := fun j b =>
    texture_component_contDiff Ω hΩ χ hχ (f j) (hf j) b
  have hc : ∀ j b, HasCompactSupport fun x => texPsi χ (f j) x b := fun j b =>
    texture_component_compact χ (f j) (hf j).2.1 b
  have hd : ∀ (j : Fin n) (a : Fin d) (x : Mom d) (b : Fin m),
      partialD a (fun y => texPsi χ (f j) y b) x = partialD a (fun y => f j y • χ y) x b := by
    intro j a x b
    have hG : ContDiff ℝ ∞ (fun y => f j y • χ y) := (contDiff_piLp (p := 2)).mpr fun b => hF j b
    have h1 : DifferentiableAt ℝ (fun y => f j y • χ y) x := (hG.differentiable (by simp)) x
    have h2 := ((EuclideanSpace.proj b : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp x
      h1.hasFDerivAt
    have h3 : (fun y => texPsi χ (f j) y b) =
        ((EuclideanSpace.proj b : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).restrictScalars ℝ) ∘ fun y => f j y • χ y := by
      funext y
      simp [texPsi]
    unfold partialD
    rw [h3, h2.fderiv]
    rfl
  constructor
  · refine (fourier_gradient (fun j => texPsi χ (f j)) hF hc).trans ?_
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ => by rw [hd]
  · refine (fourier_mixed (texP Ω χ) hP hproj htr (fun j => texPsi χ (f j)) hF hc).trans ?_
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    have hD : (fun b => partialD a (fun y => texPsi χ (f j) y b) x) = fun b => partialD a (fun y => f j y • χ y) x b :=
      funext (hd j a x)
    rw [hD]
    by_cases hx : x ∈ Ω
    · obtain ⟨v, hv⟩ : ∃ v, v = partialD a (fun y => f j y • χ y) x := ⟨_, rfl⟩
      rw [← hv]
      have h1 : ⟪χ x, v⟫_ℂ = ∑ c, star (χ x c) * v c := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [RCLike.inner_apply, mul_comm]
        rfl
      have h2 : (star fun b => v b) ⬝ᵥ texP Ω χ x *ᵥ (fun b => v b) = star (⟪χ x, v⟫_ℂ) * ⟪χ x, v⟫_ℂ := by
        rw [h1, star_sum, Finset.sum_mul]
        simp only [texP, if_pos hx, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul', star_star, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [h2, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · have h0 := texture_lift_partialD_zero χ (hf j) a hx
      rw [h0]
      simp [texP, hx]

private lemma texture_fourier_second_moments
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω)
    (hP : Measurable (texP Ω χ))
    (hproj : ∀ x, IsProj (texP Ω χ x))
    (htr : Integrable (fun x => (texP Ω χ x).trace.re))
    (hframe : IsFrame (texP Ω χ) (fun j => texPsi χ (f j))) :
    Integrable
      (fun z : Mom d × Mom d =>
        (wSq z.1 + wSq z.2) *
          pairX (hatMat (texP Ω χ)) (fun j => hatVec (texPsi χ (f j))) z.1 z.2)
      ((momMeasure d).prod (momMeasure d)) ∧
    (∀ j : Fin n,
      Integrable (fun x => ∑ a : Fin d,
        ‖partialD a (fun y => f j y • χ y) x‖ ^ 2) ∧
      Integrable (fun x => ∑ a : Fin d,
        ‖⟪χ x, partialD a (fun y => f j y • χ y) x⟫_ℂ‖ ^ 2)) ∧
    (∫ z : Mom d × Mom d,
      (wSq z.1 + wSq z.2) *
        pairX (hatMat (texP Ω χ)) (fun j => hatVec (texPsi χ (f j))) z.1 z.2
      ∂((momMeasure d).prod (momMeasure d))) =
      2 * (∑ j, ∫ x, ∑ a : Fin d,
        ‖partialD a (fun y => f j y • χ y) x‖ ^ 2) ∧
    (∫ z : Mom d × Mom d,
      ⟪z.1, z.2⟫_ℝ *
        pairX (hatMat (texP Ω χ)) (fun j => hatVec (texPsi χ (f j))) z.1 z.2
      ∂((momMeasure d).prod (momMeasure d))) =
      ∑ j, ∫ x, ∑ a : Fin d,
        ‖⟪χ x, partialD a (fun y => f j y • χ y) x⟫_ℂ‖ ^ 2 := by
  have hw : Measurable (wSq : Mom d → ℝ) := by
    unfold wSq
    fun_prop
  have D := pairData_continuum (texP Ω χ) hP hproj htr
    (fun j => texPsi χ (f j)) hframe wSq hw
    (fun p => sq_nonneg ‖p‖)
    ⟨1, fun p => by dsimp [wSq]; linarith⟩
  obtain ⟨hK, hKm⟩ := texture_pair_second_weight
    (hatMat (texP Ω χ)) (fun j => hatVec (texPsi χ (f j)))
    (∫ x, (texP Ω χ x).trace.re) D
  obtain ⟨hkin, hcross⟩ :=
    texture_fourier_energy_identities Ω hΩ χ hχ f hf hP hproj htr hframe
  refine ⟨hK, fun j => texture_position_integrable Ω hΩ χ hχ (f j) (hf j),
    ?_, hcross⟩
  rw [hKm, hkin]

private lemma texture_pairQ_derivative_formula
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω) (θ : ℝ)
    (hP : Measurable (texP Ω χ))
    (hproj : ∀ x, IsProj (texP Ω χ x))
    (htr : Integrable (fun x => (texP Ω χ x).trace.re))
    (hframe : IsFrame (texP Ω χ) (fun j => texPsi χ (f j))) :
    pairQ (momMeasure d) θ wSq (hatMat (texP Ω χ))
        (fun j => hatVec (texPsi χ (f j))) =
      ∑ j, ∫ x, ∑ a : Fin d,
        ((1 - θ) * ‖partialD a (fun y => f j y • χ y) x‖ ^ 2 +
          θ * ‖⟪χ x, partialD a (fun y => f j y • χ y) x⟫_ℂ‖ ^ 2) := by
  classical
  obtain ⟨hK, hpos, hkin, hcross⟩ :=
    texture_fourier_second_moments Ω hΩ χ hχ f hf hP hproj htr hframe
  rw [texture_pairQ_split θ (hatMat (texP Ω χ))
    (fun j => hatVec (texPsi χ (f j))) hK, hkin, hcross]
  calc
    _ = ∑ j : Fin n,
        ((1 - θ) *
            (∫ x, ∑ a : Fin d,
              ‖partialD a (fun y => f j y • χ y) x‖ ^ 2) +
          θ *
            (∫ x, ∑ a : Fin d,
              ‖⟪χ x, partialD a (fun y => f j y • χ y) x⟫_ℂ‖ ^ 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have heq :
          (fun x => ∑ a : Fin d,
            ((1 - θ) * ‖partialD a (fun y => f j y • χ y) x‖ ^ 2 +
              θ * ‖⟪χ x, partialD a (fun y => f j y • χ y) x⟫_ℂ‖ ^ 2)) =
          (fun x =>
            (1 - θ) * (∑ a : Fin d,
              ‖partialD a (fun y => f j y • χ y) x‖ ^ 2) +
            θ * (∑ a : Fin d,
              ‖⟪χ x, partialD a (fun y => f j y • χ y) x⟫_ℂ‖ ^ 2)) := by
        funext x
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      rw [heq,
        integral_add ((hpos j).1.const_mul (1 - θ)) ((hpos j).2.const_mul θ),
        integral_const_mul, integral_const_mul]

private lemma texture_pairQ_formula
    (Ω : Set (Mom d)) (hΩ : IsOpen Ω)
    (χ : Mom d → EuclideanSpace ℂ (Fin m)) (hχ : IsTexture Ω χ)
    (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω) (θ : ℝ)
    (hP : Measurable (texP Ω χ))
    (hproj : ∀ x, IsProj (texP Ω χ x))
    (htr : Integrable (fun x => (texP Ω χ x).trace.re))
    (hframe : IsFrame (texP Ω χ) (fun j => texPsi χ (f j))) :
    pairQ (momMeasure d) θ wSq (hatMat (texP Ω χ)) (fun j => hatVec (texPsi χ (f j))) =
      ∑ j, texForm Ω χ (1 - θ) (f j) := by
  rw [texture_pairQ_derivative_formula Ω hΩ χ hχ f hf θ hP hproj htr hframe]
  apply Finset.sum_congr rfl
  intro j hj
  exact texture_position_form Ω hΩ χ hχ (f j) (hf j) θ

/-- **Lemma 5.2.** `𝒬_θ(Γ) = ∑_j ∫_Ω |(∇ + iA) f_j|² + (1 - θ) W |f_j|²`. -/
theorem lemma_5_2 (Ω : Set (Mom d)) (hΩ : IsOpen Ω) (hvol : volume Ω < ⊤) (χ : Mom d → EuclideanSpace ℂ (Fin m))
    (hχ : IsTexture Ω χ) (f : Fin n → Mom d → ℂ) (hf : ∀ j, f j ∈ testSpace Ω)
    (ho : ∀ i j, ∫ x, star (f i x) * f j x = if i = j then 1 else 0) (θ : ℝ) :
    pairQ (momMeasure d) θ wSq (hatMat (texP Ω χ)) (fun j => hatVec (texPsi χ (f j))) =
      ∑ j, texForm Ω χ (1 - θ) (f j) := by
  obtain ⟨hP, hproj, htr, _, ψ, hψ, hident⟩ :=
    texture_frame Ω hΩ hvol χ hχ f hf ho
  have heq : ψ = fun j => texPsi χ (f j) := funext hident
  have hframe : IsFrame (texP Ω χ) (fun j => texPsi χ (f j)) := by
    rw [← heq]
    exact hψ
  exact texture_pairQ_formula Ω hΩ χ hχ f hf θ hP hproj htr hframe

end HubbardTexture
