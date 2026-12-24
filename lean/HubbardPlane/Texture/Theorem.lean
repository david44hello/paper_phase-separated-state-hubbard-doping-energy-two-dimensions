-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.Theorem
public import HubbardPlane.Texture.Scaling
public import HubbardPlane.Texture.Form
public import HubbardTexture.Texture.Variational

/-! # Theorem 1.3: an inequality for textures in the plane -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (IsTexture texForm texLambda testSpace texP texPsi hatMat hatVec)
open HubbardTexture (partialD berry texW minMax variational_sum IsProj texture_frame)
open scoped ENNReal ComplexConjugate

private lemma texP_trace_re_le (Ω : Set (Mom 2))
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ) (x : Mom 2) :
    (texP Ω χ x).trace.re ≤ 1 := by
  by_cases hx : x ∈ Ω
  · have hterm (a : Fin 2) : (χ x a * star (χ x a)).re = ‖χ x a‖ ^ 2 := by
      rw [mul_comm]
      change (conj (χ x a) * χ x a).re = ‖χ x a‖ ^ 2
      rw [← Complex.normSq_eq_conj_mul_self]
      exact Complex.normSq_eq_norm_sq _
    have h1 : (texP Ω χ x).trace = ∑ a : Fin 2, χ x a * star (χ x a) := by
      rw [texP, if_pos hx]
      rfl
    have htr : (texP Ω χ x).trace.re = ∑ a : Fin 2, ‖χ x a‖ ^ 2 := by
      rw [h1]
      simp only [Fin.sum_univ_two, Complex.add_re]
      rw [hterm 0, hterm 1]
    have hsq : ∑ a : Fin 2, ‖χ x a‖ ^ 2 = ‖χ x‖ ^ 2 := by
      have hn : ‖χ x‖ = Real.sqrt (∑ a : Fin 2, ‖χ x a‖ ^ 2) :=
        EuclideanSpace.norm_eq (χ x)
      rw [hn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [htr, hsq, hχ.2 x hx]
    norm_num
  · rw [texP, if_neg hx]
    simp

/-- The inequality for orthonormal test functions, at `α = 1 - θ = 0.466`. -/
private lemma texture_family_bound (Ω : Set (Mom 2)) (hΩ : IsOpen Ω) (hvol : volume Ω < ⊤)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ) (μ : ℝ) (hμ : 0 < μ)
    (n : ℕ) (f : Fin n → Mom 2 → ℂ) (hf : ∀ j, f j ∈ testSpace Ω)
    (ho : ∀ i j, ∫ x, star (f i x) * f j x = if i = j then 1 else 0) :
    -(L12 * μ ^ 2 * (volume Ω).toReal) ≤ ∑ j, texForm Ω χ 0.466 (f j) - μ * n := by
  obtain ⟨hP, hproj0, htr, htrace, ψ, hψ, heq⟩ :=
    texture_frame Ω hΩ hvol χ hχ f hf ho
  have hproj : ∀ x, IsProj (texP Ω χ x) ∧ (texP Ω χ x).trace.re ≤ 1 :=
    fun x => ⟨hproj0 x, texP_trace_re_le Ω χ hχ x⟩
  obtain ⟨hΦ, hΦ1, hKfacts⟩ := phiMu_facts μ hμ
  have hqw : IsMomentumMap (fun p : Mom 2 => p) wSq :=
    ⟨rfl, fun _ _ => rfl⟩
  have hw1 : ∃ C : ℝ, ∀ p : Mom 2, wSq p ≤ C * (1 + ‖p‖ ^ 2) := by
    refine ⟨1, ?_⟩
    intro p
    dsimp only [wSq]
    nlinarith
  have hne : ∀ᵐ K ∂momMeasure 2, K ≠ (0 : Mom 2) := by
    rw [ae_iff]
    simp [momMeasure, Measure.smul_apply]
  have hJ : ∀ᵐ K ∂momMeasure 2,
      0 ≤ pairJ (momMeasure 2) theta0 wSq μ (PhiMu μ) K := by
    filter_upwards [hne] with K hK
    exact (hKfacts K hK).2
  have hbound :=
    (theorem_5_3_continuum (by norm_num : 0 < 2) (fun p : Mom 2 => p) wSq continuous_id hqw hw1
      (texP Ω χ) hP hproj htr ψ hψ (PhiMu μ) hΦ hΦ1 theta0 μ
      (by norm_num [theta0]) (by norm_num [theta0]) hμ
      (integral_negE μ hμ).1 (fun K hK => (hKfacts K hK).1)).2 hJ
  have hψeq : ψ = fun j => texPsi χ (f j) := funext heq
  rw [hψeq, htrace, (integral_negE μ hμ).2,
    lemma_5_1 Ω hΩ hvol χ hχ f hf ho theta0] at hbound
  have htheta : 1 - theta0 = (0.466 : ℝ) := by
    norm_num [theta0]
  rw [htheta] at hbound
  simpa only [mul_comm (volume Ω).toReal (L12 * μ ^ 2)] using hbound

private lemma texture_W_nonneg (Ω : Set (Mom 2))
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (x : Mom 2) (hx : x ∈ Ω) :
    0 ≤ texW χ x := by
  unfold texW
  refine Finset.sum_nonneg ?_
  intro a ha
  have hb : ‖berry χ a x‖ ≤ ‖partialD a χ x‖ := by
    calc
      ‖berry χ a x‖ ≤ ‖χ x‖ * ‖partialD a χ x‖ := by
        unfold berry
        exact norm_inner_le_norm _ _
      _ = ‖partialD a χ x‖ := by
        rw [hχ.2 x hx, one_mul]
  have hh := mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg (norm_nonneg (partialD a χ x)) (norm_nonneg (berry χ a x)))
  nlinarith

private lemma texture_form_nonneg (Ω : Set (Mom 2)) (hΩ : IsOpen Ω)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (α : ℝ) (hα : 0 ≤ α) (f : Mom 2 → ℂ) :
    0 ≤ texForm Ω χ α f := by
  unfold texForm
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg hα (texture_W_nonneg Ω χ hχ x hx)) (sq_nonneg _))

private lemma texture_form_integrable (Ω : Set (Mom 2)) (hΩ : IsOpen Ω)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (α : ℝ) (f : Mom 2 → ℂ) (hf : f ∈ testSpace Ω) :
    Integrable
      (fun x => (∑ a, ‖partialD a f x + berry χ a x * f x‖ ^ 2) +
        α * texW χ x * ‖f x‖ ^ 2)
      (volume.restrict Ω) := by
  have hdf (a : Fin 2) : Continuous (partialD a f) := by
    unfold partialD
    exact (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχ (a : Fin 2) : ContinuousOn (partialD a χ) Ω := by
    unfold partialD
    exact (hχ.1.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply
      continuousOn_const
  have hb (a : Fin 2) : ContinuousOn (berry χ a) Ω := by
    unfold berry
    exact hχ.1.continuousOn.inner (hdχ a)
  have hw : ContinuousOn (texW χ) Ω := by
    unfold texW
    exact continuousOn_finset_sum _ fun a _ =>
      ((hdχ a).norm.pow 2).sub ((hb a).norm.pow 2)
  let F : Mom 2 → ℝ := fun x =>
    (∑ a, ‖partialD a f x + berry χ a x * f x‖ ^ 2) +
      α * texW χ x * ‖f x‖ ^ 2
  have hF : ContinuousOn F Ω := by
    dsimp only [F]
    exact
      (continuousOn_finset_sum _ fun a _ =>
        (((hdf a).continuousOn.add
          ((hb a).mul hf.1.continuous.continuousOn)).norm.pow 2)).add
        ((continuousOn_const.mul hw).mul
          (hf.1.continuous.continuousOn.norm.pow 2))
  have hz : ∀ x ∉ tsupport f, F x = 0 := by
    intro x hx
    have hfx : f x = 0 := by
      by_contra h
      exact hx (subset_closure h)
    have hdfx : fderiv ℝ f x = 0 := by
      by_contra h
      exact hx (support_fderiv_subset ℝ h)
    simp [F, partialD, hfx, hdfx]
  have hK : IntegrableOn F (tsupport f) :=
    (hF.mono hf.2.2).integrableOn_compact hf.2.1
  have hi : Integrable ((tsupport f).indicator F) :=
    hK.integrable_indicator (isClosed_tsupport f).measurableSet
  have heq : (tsupport f).indicator F = F := by
    funext x
    by_cases hx : x ∈ tsupport f
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, hz x hx]
  rw [heq] at hi
  exact hi.integrableOn

private lemma texture_form_mono (Ω : Set (Mom 2)) (hΩ : IsOpen Ω)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (α β : ℝ) (hab : α ≤ β) (f : Mom 2 → ℂ) (hf : f ∈ testSpace Ω) :
    texForm Ω χ α f ≤ texForm Ω χ β f := by
  unfold texForm
  apply integral_mono_ae
    (texture_form_integrable Ω hΩ χ hχ α f hf)
    (texture_form_integrable Ω hΩ χ hχ β f hf)
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hw : 0 ≤ texW χ x * ‖f x‖ ^ 2 :=
    mul_nonneg (texture_W_nonneg Ω χ hχ x hx) (sq_nonneg _)
  simpa only [mul_assoc] using
    (add_le_add
      (le_refl (∑ a : Fin 2, ‖partialD a f x + berry χ a x * f x‖ ^ 2))
      (mul_le_mul_of_nonneg_right hab hw))

private lemma texture_lambda_mono (Ω : Set (Mom 2)) (hΩ : IsOpen Ω)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ)
    (α β : ℝ) (hab : α ≤ β) (j : ℕ) :
    texLambda Ω χ α j ≤ texLambda Ω χ β j := by
  unfold texLambda
  refine le_sInf ?_
  intro Λ hΛ
  obtain ⟨V, hV, hfd, hd, hbound⟩ := hΛ
  refine sInf_le ⟨V, hV, hfd, hd, ?_⟩
  intro f hf
  exact
    (ENNReal.ofReal_le_ofReal
      (texture_form_mono Ω hΩ χ hχ α β hab f (hV hf))).trans
      (hbound f hf)

private lemma texture_test_hasCompactSupport {F : Type*} [Zero F]
    (Ω : Set (Mom 2)) (f : testSpace Ω) (g : Mom 2 → F)
    (hg : ∀ x, (f : Mom 2 → ℂ) x = 0 → g x = 0) :
    HasCompactSupport g := by
  refine f.property.2.1.of_isClosed_subset (isClosed_tsupport g) ?_
  apply closure_mono
  intro x hx
  change (f : Mom 2 → ℂ) x ≠ 0
  intro hfx
  exact hx (hg x hfx)

private lemma texture_mass_sesquilinear_form (Ω : Set (Mom 2)) :
    ∃ s : (testSpace Ω) →ₗ⋆[ℂ] (testSpace Ω) →ₗ[ℂ] ℂ,
      (∀ f g, s f g =
        ∫ x, star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x) ∧
      (∀ f g, s g f = conj (s f g)) ∧
      (∀ f, f ≠ 0 → 0 < (s f f).re) ∧
      (∀ f, (s f f).re = ∫ x, ‖(f : Mom 2 → ℂ) x‖ ^ 2) := by
  classical
  let S : testSpace Ω → testSpace Ω → ℂ :=
    fun f g => ∫ x, star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x
  have hSint (f g : testSpace Ω) :
      Integrable (fun x => star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x) := by
    apply ((f.property.1.continuous.star).mul
      g.property.1.continuous).integrable_of_hasCompactSupport
    exact texture_test_hasCompactSupport Ω f _ (by
      intro x hx
      simp [hx])
  let s : (testSpace Ω) →ₗ⋆[ℂ] (testSpace Ω) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) S
      (by
        intro f g h
        change (∫ x, star ((f : Mom 2 → ℂ) x + (g : Mom 2 → ℂ) x) *
          (h : Mom 2 → ℂ) x) = S f h + S g h
        simp only [star_add, add_mul]
        exact integral_add (hSint f h) (hSint g h))
      (by
        intro c f g
        change (∫ x, star (c * (f : Mom 2 → ℂ) x) *
          (g : Mom 2 → ℂ) x) = star c * S f g
        calc
          _ = ∫ x, star c *
              (star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x) := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [star_mul] <;> ring
          _ = _ := integral_const_mul (star c) _)
      (by
        intro f g h
        change (∫ x, star ((f : Mom 2 → ℂ) x) *
          ((g : Mom 2 → ℂ) x + (h : Mom 2 → ℂ) x)) = S f g + S f h
        simp only [mul_add]
        exact integral_add (hSint f g) (hSint f h))
      (by
        intro c f g
        change (∫ x, star ((f : Mom 2 → ℂ) x) *
          (c * (g : Mom 2 → ℂ) x)) = c * S f g
        calc
          _ = ∫ x, c *
              (star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x) := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = _ := integral_const_mul c _)
  have hsdiag (f : testSpace Ω) :
      (s f f).re = ∫ x, ‖(f : Mom 2 → ℂ) x‖ ^ 2 := by
    change (∫ x, star ((f : Mom 2 → ℂ) x) *
      (f : Mom 2 → ℂ) x).re = _
    calc
      _ = ∫ x, (star ((f : Mom 2 → ℂ) x) *
          (f : Mom 2 → ℂ) x).re := (integral_re (hSint f f)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        change (conj ((f : Mom 2 → ℂ) x) * (f : Mom 2 → ℂ) x).re =
          ‖(f : Mom 2 → ℂ) x‖ ^ 2
        rw [← Complex.normSq_eq_conj_mul_self]
        exact Complex.normSq_eq_norm_sq _
  refine ⟨s, (fun _ _ => rfl), ?_, ?_, hsdiag⟩
  · intro f g
    change (∫ x, star ((g : Mom 2 → ℂ) x) * (f : Mom 2 → ℂ) x) =
      conj (∫ x, star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x)
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with x
    change star ((g : Mom 2 → ℂ) x) * (f : Mom 2 → ℂ) x =
      star (star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x)
    simp only [star_mul, star_star] <;> ring
  · intro f hf
    obtain ⟨x, hx⟩ : ∃ x, (f : Mom 2 → ℂ) x ≠ 0 := by
      by_contra h
      push_neg at h
      apply hf
      apply Subtype.ext
      exact funext h
    rw [hsdiag f]
    refine (f.property.1.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := x) ?_ (fun y => sq_nonneg _) ?_
    · exact texture_test_hasCompactSupport Ω f _ (by
        intro y hy
        simp [hy])
    · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)

private lemma texture_energy_sesquilinear_form (Ω : Set (Mom 2)) (hΩ : IsOpen Ω)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ) :
    ∃ q : (testSpace Ω) →ₗ⋆[ℂ] (testSpace Ω) →ₗ[ℂ] ℂ,
      (∀ f g, q g f = conj (q f g)) ∧
      (∀ f, (q f f).re = texForm Ω χ 0.466 (f : Mom 2 → ℂ)) := by
  classical
  let ev (x : Mom 2) : testSpace Ω →ₗ[ℂ] ℂ :=
    { toFun := fun f => (f : Mom 2 → ℂ) x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let δ (a : Fin 2) (x : Mom 2) : testSpace Ω →ₗ[ℂ] ℂ :=
    { toFun := fun f => partialD a (f : Mom 2 → ℂ) x
      map_add' := by
        intro f g
        change
          fderiv ℝ ((f : Mom 2 → ℂ) + (g : Mom 2 → ℂ)) x
              (EuclideanSpace.single a 1) =
            fderiv ℝ (f : Mom 2 → ℂ) x (EuclideanSpace.single a 1) +
              fderiv ℝ (g : Mom 2 → ℂ) x (EuclideanSpace.single a 1)
        rw [fderiv_add
          (f.property.1.differentiable (by simp)).differentiableAt
          (g.property.1.differentiable (by simp)).differentiableAt]
        rfl
      map_smul' := by
        intro c f
        change
          fderiv ℝ (c • (f : Mom 2 → ℂ)) x (EuclideanSpace.single a 1) =
            c • (fderiv ℝ (f : Mom 2 → ℂ) x (EuclideanSpace.single a 1))
        rw [fderiv_const_smul
          (f.property.1.differentiable (by simp)).differentiableAt c]
        rfl }
  let D (a : Fin 2) (x : Mom 2) : testSpace Ω →ₗ[ℂ] ℂ :=
    δ a x + berry χ a x • ev x
  let Q (x : Mom 2) (f g : testSpace Ω) : ℂ :=
    (∑ a, star (D a x f) * D a x g) +
      ((0.466 * texW χ x : ℝ) : ℂ) * star (ev x f) * ev x g
  have hdχ (a : Fin 2) : ContinuousOn (partialD a χ) Ω := by
    unfold partialD
    exact (hχ.1.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply
      continuousOn_const
  have hb (a : Fin 2) : ContinuousOn (berry χ a) Ω := by
    unfold berry
    exact hχ.1.continuousOn.inner (hdχ a)
  have hw : ContinuousOn (texW χ) Ω := by
    unfold texW
    exact continuousOn_finset_sum _ fun a _ =>
      ((hdχ a).norm.pow 2).sub ((hb a).norm.pow 2)
  have hD (a : Fin 2) (f : testSpace Ω) :
      ContinuousOn (fun x => D a x f) Ω := by
    have hdf : Continuous (partialD a (f : Mom 2 → ℂ)) := by
      unfold partialD
      exact (f.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
    change ContinuousOn
      (fun x => partialD a (f : Mom 2 → ℂ) x +
        berry χ a x * (f : Mom 2 → ℂ) x) Ω
    exact hdf.continuousOn.add
      ((hb a).mul f.property.1.continuous.continuousOn)
  have hQcont (f g : testSpace Ω) :
      ContinuousOn (fun x => Q x f g) Ω := by
    dsimp only [Q]
    exact
      (continuousOn_finset_sum _ fun a _ =>
        ((hD a f).star.mul (hD a g))).add
        (((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul hw)).mul
          f.property.1.continuous.continuousOn.star).mul
          g.property.1.continuous.continuousOn)
  have hQzero (f g : testSpace Ω) (x : Mom 2)
      (hx : x ∉ tsupport (f : Mom 2 → ℂ)) : Q x f g = 0 := by
    have hfx : (f : Mom 2 → ℂ) x = 0 := by
      by_contra h
      exact hx (subset_closure h)
    have hdfx : fderiv ℝ (f : Mom 2 → ℂ) x = 0 := by
      by_contra h
      exact hx (support_fderiv_subset ℝ h)
    have hev : ev x f = 0 := hfx
    have hDz (a : Fin 2) : D a x f = 0 := by
      change partialD a (f : Mom 2 → ℂ) x +
        berry χ a x * (f : Mom 2 → ℂ) x = 0
      simp [partialD, hdfx, hfx]
    simp [Q, hDz, hev]
  have hQint (f g : testSpace Ω) :
      Integrable (fun x => Q x f g) (volume.restrict Ω) := by
    have hK : IntegrableOn (fun x => Q x f g)
        (tsupport (f : Mom 2 → ℂ)) :=
      ((hQcont f g).mono f.property.2.2).integrableOn_compact f.property.2.1
    have hi : Integrable
        ((tsupport (f : Mom 2 → ℂ)).indicator (fun x => Q x f g)) :=
      hK.integrable_indicator (isClosed_tsupport (f : Mom 2 → ℂ)).measurableSet
    have heq :
        (tsupport (f : Mom 2 → ℂ)).indicator (fun x => Q x f g) =
          (fun x => Q x f g) := by
      funext x
      by_cases hx : x ∈ tsupport (f : Mom 2 → ℂ)
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, hQzero f g x hx]
    rw [heq] at hi
    exact hi.integrableOn
  let T : testSpace Ω → testSpace Ω → ℂ :=
    fun f g => ∫ x in Ω, Q x f g
  let q : (testSpace Ω) →ₗ⋆[ℂ] (testSpace Ω) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) T
      (by
        intro f g h
        change (∫ x in Ω, Q x (f + g) h) = T f h + T g h
        calc
          _ = ∫ x in Ω, Q x f h + Q x g h := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [Q, map_add, star_add, add_mul, mul_add,
              Finset.sum_add_distrib] <;> ring
          _ = _ := integral_add (hQint f h) (hQint g h))
      (by
        intro c f g
        change (∫ x in Ω, Q x (c • f) g) = star c * T f g
        calc
          _ = ∫ x in Ω, star c * Q x f g := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [Q, map_smul, smul_eq_mul, star_mul]
            rw [mul_add, Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl
              intro a ha
              ring
            · ring
          _ = _ := integral_const_mul (star c) _)
      (by
        intro f g h
        change (∫ x in Ω, Q x f (g + h)) = T f g + T f h
        calc
          _ = ∫ x in Ω, Q x f g + Q x f h := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [Q, map_add, mul_add, Finset.sum_add_distrib] <;> ring
          _ = _ := integral_add (hQint f g) (hQint f h))
      (by
        intro c f g
        change (∫ x in Ω, Q x f (c • g)) = c * T f g
        calc
          _ = ∫ x in Ω, c * Q x f g := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [Q, map_smul, smul_eq_mul]
            rw [mul_add, Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl
              intro a ha
              ring
            · ring
          _ = _ := integral_const_mul c _)
  have hstarself (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    change conj z * z = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hQdiag (f : testSpace Ω) (x : Mom 2) :
      Q x f f =
        (((∑ a, ‖D a x f‖ ^ 2) +
          0.466 * texW χ x * ‖ev x f‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = (∑ a, ((‖D a x f‖ ^ 2 : ℝ) : ℂ)) +
          ((0.466 * texW χ x : ℝ) : ℂ) *
            ((‖ev x f‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Q, mul_assoc, hstarself]
      _ = _ := by
        push_cast <;> rfl
  refine ⟨q, ?_, ?_⟩
  · intro f g
    change (∫ x in Ω, Q x g f) = conj (∫ x in Ω, Q x f g)
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with x
    change Q x g f = star (Q x f g)
    have hc : star ((0.466 * texW χ x : ℝ) : ℂ) =
        ((0.466 * texW χ x : ℝ) : ℂ) := by
      change conj ((0.466 * texW χ x : ℝ) : ℂ) = _
      exact Complex.conj_ofReal _
    dsimp only [Q]
    rw [star_add, star_sum]
    refine congrArg₂ (fun z w : ℂ => z + w) ?_ ?_
    · apply Finset.sum_congr rfl
      intro a ha
      simp only [star_mul, star_star] <;> ring
    · simp only [star_mul, star_star, hc]
      ring
  · intro f
    change (∫ x in Ω, Q x f f).re =
      texForm Ω χ 0.466 (f : Mom 2 → ℂ)
    calc
      _ = ∫ x in Ω, (Q x f f).re := (integral_re (hQint f f)).symm
      _ = _ := by
        unfold texForm
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hQdiag f x]
        rfl

private lemma texture_sesquilinear_forms (Ω : Set (Mom 2)) (hΩ : IsOpen Ω)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ) :
    ∃ s q : (testSpace Ω) →ₗ⋆[ℂ] (testSpace Ω) →ₗ[ℂ] ℂ,
      (∀ f g, s f g =
        ∫ x, star ((f : Mom 2 → ℂ) x) * (g : Mom 2 → ℂ) x) ∧
      (∀ f g, s g f = conj (s f g)) ∧
      (∀ f, f ≠ 0 → 0 < (s f f).re) ∧
      (∀ f g, q g f = conj (q f g)) ∧
      (∀ f, (s f f).re = ∫ x, ‖(f : Mom 2 → ℂ) x‖ ^ 2) ∧
      (∀ f, (q f f).re = texForm Ω χ 0.466 (f : Mom 2 → ℂ)) := by
  obtain ⟨s, hsint, hs, hs0, hsdiag⟩ := texture_mass_sesquilinear_form Ω
  obtain ⟨q, hq, hqdiag⟩ := texture_energy_sesquilinear_form Ω hΩ χ hχ
  exact ⟨s, q, hsint, hs, hs0, hq, hsdiag, hqdiag⟩

private lemma texture_minMax_le (Ω : Set (Mom 2))
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (α : ℝ)
    (s q : testSpace Ω → ℝ)
    (hs : ∀ f, s f = ∫ x, ‖(f : Mom 2 → ℂ) x‖ ^ 2)
    (hq : ∀ f, q f = texForm Ω χ α (f : Mom 2 → ℂ))
    (j : ℕ) :
    minMax s q j ≤ texLambda Ω χ α j := by
  unfold minMax texLambda
  refine le_sInf ?_
  intro Λ hΛ
  obtain ⟨V, hV, hfd, hd, hbound⟩ := hΛ
  let W : Submodule ℂ (testSpace Ω) :=
    Submodule.comap (testSpace Ω).subtype V
  let e : W ≃ₗ[ℂ] V :=
    { toFun := fun f => ⟨f.1.1, f.2⟩
      invFun := fun f => ⟨⟨f.1, hV f.2⟩, f.2⟩
      left_inv := by
        intro f
        rfl
      right_inv := by
        intro f
        rfl
      map_add' := by
        intro f g
        rfl
      map_smul' := by
        intro c f
        rfl }
  letI : FiniteDimensional ℂ V := hfd
  letI : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  refine sInf_le ⟨W, inferInstance, e.finrank_eq.trans hd, ?_⟩
  intro f hf
  rw [hq f, hs f]
  exact hbound (f : Mom 2 → ℂ) hf

/-- **Theorem 1.3.** For `α ≥ 0.466`, every open `Ω ⊂ ℝ²` of finite area, every smooth `χ : Ω → ℂ²` with `|χ| = 1`,
and every `μ > 0`, `∑_j (μ - λ_j)_+ ≤ L_{1,2} μ² |Ω|` with `L_{1,2} = 1 / (8π)`. The `λ_j` are the values of the
variational principle for `-(∇ + iA)² + α W` in `Ω` with Dirichlet conditions. (The subtraction in `[0, ∞]` gives the
positive part.) -/
theorem theorem_1_3 (α : ℝ) (hα : 0.466 ≤ α) (Ω : Set (Mom 2)) (hΩ : IsOpen Ω) (hvol : volume Ω < ⊤)
    (χ : Mom 2 → EuclideanSpace ℂ (Fin 2)) (hχ : IsTexture Ω χ) (μ : ℝ) (hμ : 0 < μ) :
    ∑' j : ℕ, (ENNReal.ofReal μ - texLambda Ω χ α (j + 1)) ≤ ENNReal.ofReal (L12 * μ ^ 2 * (volume Ω).toReal) := by
  obtain ⟨s, q, hsint, hs, hs0, hq, hsdiag, hqdiag⟩ :=
    texture_sesquilinear_forms Ω hΩ χ hχ
  have hq0 : ∀ f : testSpace Ω, 0 ≤ (q f f).re := by
    intro f
    rw [hqdiag f]
    exact texture_form_nonneg Ω hΩ χ hχ 0.466 (by norm_num) (f : Mom 2 → ℂ)
  let B : ℝ := L12 * μ ^ 2 * (volume Ω).toReal
  have hB : 0 ≤ B := by
    change 0 ≤ L12 * μ ^ 2 * (volume Ω).toReal
    exact mul_nonneg
      (mul_nonneg (by unfold L12; positivity) (sq_nonneg μ))
      ENNReal.toReal_nonneg
  have H : ∀ (n : ℕ) (f : Fin n → testSpace Ω),
      (∀ i j, s (f i) (f j) = if i = j then 1 else 0) →
        -B ≤ ∑ i, (q (f i) (f i)).re - μ * n := by
    intro n f ho
    have ho' : ∀ i j,
        ∫ x, star ((f i : Mom 2 → ℂ) x) * (f j : Mom 2 → ℂ) x =
          if i = j then 1 else 0 := by
      intro i j
      rw [← hsint (f i) (f j)]
      exact ho i j
    simpa only [hqdiag] using
      (texture_family_bound Ω hΩ hvol χ hχ μ hμ n
        (fun i => (f i : Mom 2 → ℂ)) (fun i => (f i).property) ho')
  have hv := variational_sum s q hs hs0 hq hq0 μ B hμ hB H
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) hv
  exact tsub_le_tsub_left
    ((texture_minMax_le Ω χ 0.466
      (fun f => (s f f).re) (fun f => (q f f).re)
      hsdiag hqdiag (j + 1)).trans
      (texture_lambda_mono Ω hΩ χ hχ 0.466 α hα (j + 1)))
    (ENNReal.ofReal μ)

end HubbardPlane
