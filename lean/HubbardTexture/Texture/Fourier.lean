-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Texture.Defs
public import HubbardTexture.Pair.Continuum
import all HubbardTexture.Pair.Continuum

/-! # Derivatives and Fourier transforms of smooth functions with compact support -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff Matrix ComplexConjugate FourierTransform

variable {d m n : ℕ}

/-- The Fourier transform of `∂_a g` is `i p_a ĝ(p)`. -/
theorem hatC_partialD (g : Mom d → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a : Fin d) (p : Mom d) :
    hatC (partialD a g) p = Complex.I * (p a : ℂ) * hatC g p := by
  obtain ⟨e, he⟩ : ∃ e : Mom d → ℂ, e = fun x => Complex.exp (-(Complex.I * (⟪p, x⟫_ℝ : ℂ))) := ⟨_, rfl⟩
  have hder : ∀ x, HasFDerivAt e (e x • -(Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ p)))) x := by
    intro x
    have h1 : HasFDerivAt (fun x : Mom d => ((⟪p, x⟫_ℝ : ℝ) : ℂ)) (Complex.ofRealCLM.comp (innerSL ℝ p)) x :=
      (Complex.ofRealCLM.comp (innerSL ℝ p)).hasFDerivAt
    rw [he]
    exact ((h1.const_mul Complex.I).neg).cexp
  have hval : ∀ x, fderiv ℝ e x (EuclideanSpace.single a 1) = -(Complex.I * (p a : ℂ)) * e x := by
    intro x
    have h4 : ⟪p, EuclideanSpace.single a (1 : ℝ)⟫_ℝ = p a := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [(hder x).fderiv]
    simp [mul_comm, h4]
  have hec : Continuous e := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (partialD a g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport (partialD a g) := hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single a 1)
  have i1 : Integrable fun x => e x * partialD a g x := (hec.mul hdc).integrable_of_hasCompactSupport hds.mul_left
  have i2 : Integrable fun x => e x * g x := (hec.mul hgc).integrable_of_hasCompactSupport hc.mul_left
  have i3 : Integrable fun x => fderiv ℝ e x (EuclideanSpace.single a 1) * g x := by
    simp_rw [hval, mul_assoc]
    exact i2.const_mul _
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (f := e) (g := g)
    (v := EuclideanSpace.single a 1) i3 i1 i2
    (fun x _ => (hder x).differentiableAt) (fun x _ => (hg.differentiable (by simp)) x)
  have h1 : hatC (partialD a g) p = ∫ x, e x * fderiv ℝ g x (EuclideanSpace.single a 1) := by rw [he]; rfl
  have h2 : hatC g p = ∫ x, e x * g x := by rw [he]; rfl
  rw [h1, key, h2]
  simp_rw [hval, mul_assoc]
  rw [integral_const_mul]
  ring

/-- `∂_a g` is continuous, integrable and square integrable. -/
private lemma partialD_class (g : Mom d → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a : Fin d) :
    Continuous (partialD a g) ∧ Integrable (partialD a g) ∧ MemLp (partialD a g) 2 := by
  have hdc : Continuous (partialD a g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport (partialD a g) := hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single a 1)
  exact ⟨hdc, hdc.integrable_of_hasCompactSupport hds, hdc.memLp_of_hasCompactSupport hds⟩

/-- Plancherel for the derivatives. -/
theorem fourier_gradient (F : Fin n → Mom d → Fin m → ℂ) (hF : ∀ j b, ContDiff ℝ ∞ fun x => F j x b)
    (hc : ∀ j b, HasCompactSupport fun x => F j x b) :
    ∫ p, wSq p * ∑ j, ∑ b, ‖hatVec (F j) p b‖ ^ 2 ∂momMeasure d =
      ∑ j, ∫ x, ∑ a : Fin d, ∑ b, ‖partialD a (fun y => F j y b) x‖ ^ 2 := by
  have hn : ∀ (j : Fin n) (a : Fin d) (b : Fin m),
      Integrable (fun p => ‖hatC (partialD a fun y => F j y b) p‖ ^ 2) (momMeasure d) ∧
        ∫ p, ‖hatC (partialD a fun y => F j y b) p‖ ^ 2 ∂momMeasure d = ∫ x, ‖partialD a (fun y => F j y b) x‖ ^ 2 :=
    fun j a b => nsq (partialD_class _ (hF j b) (hc j b) a).2.1 (partialD_class _ (hF j b) (hc j b) a).2.2
  have hx : ∀ (j : Fin n) (a : Fin d) (b : Fin m), Integrable fun x => ‖partialD a (fun y => F j y b) x‖ ^ 2 :=
    fun j a b => ((memLp_two_iff_integrable_sq_norm (partialD_class _ (hF j b) (hc j b) a).1.aestronglyMeasurable).mp
      (partialD_class _ (hF j b) (hc j b) a).2.2)
  have h1 : ∀ p, wSq p * ∑ j, ∑ b, ‖hatVec (F j) p b‖ ^ 2 =
      ∑ j, ∑ a : Fin d, ∑ b, ‖hatC (partialD a fun y => F j y b) p‖ ^ 2 := by
    intro p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wSq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hatC_partialD _ (hF j b) (hc j b)]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow]
    rfl
  simp_rw [h1]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hn j a b).1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hn j a b).1,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hx j a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hn j a b).1, integral_finsetSum _ fun b _ => hx j a b]
  exact Finset.sum_congr rfl fun b _ => (hn j a b).2

/-- The Fourier transform of a smooth function with compact support is integrable. -/
private lemma hat_integrable (g : Mom d → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (hatC g) (momMeasure d) := by
  have h : Integrable (𝓕 g) := by
    have h1 := (𝓕 (hc.toSchwartzMap hg) : SchwartzMap (Mom d) ℂ).integrable (μ := volume)
    rw [SchwartzMap.fourier_coe] at h1
    exact h1
  have h2 := ((mp d).integrable_comp_emb (emb d) (g := 𝓕 g)).mpr h
  exact h2.congr (Filter.Eventually.of_forall fun p => (hat_eq g p).symm)

/-- One term of the mixed form. -/
private lemma mixed_term {K u v : Mom d → ℂ} (K1 : Integrable K) (K2 : MemLp K 2) (u1 : Integrable u) (u2 : MemLp u 2)
    (u3 : Integrable (hatC u) (momMeasure d)) (v1 : Integrable v) (v2 : MemLp v 2)
    (v3 : Integrable (hatC v) (momMeasure d)) (hv : ∃ C, ∀ x, ‖v x‖ ≤ C) :
    Integrable (fun z : Mom d × Mom d => conj (hatC u z.2) * hatC K (z.2 - z.1) * hatC v z.1)
        ((momMeasure d).prod (momMeasure d)) ∧
      Integrable (fun x => conj (u x) * (K x * v x)) ∧
      ∫ z : Mom d × Mom d, conj (hatC u z.2) * hatC K (z.2 - z.1) * hatC v z.1
        ∂((momMeasure d).prod (momMeasure d)) = ∫ x, conj (u x) * (K x * v x) := by
  haveI := sf d
  obtain ⟨C, hC⟩ := hv
  have w1 : Integrable fun x => K x * v x := l2mul K2 v2
  have w2 : MemLp (fun x => K x * v x) 2 := by
    refine MemLp.of_le_mul (c := C) K2 w1.1 (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have T := (triple K1 u3 v3).1
  refine ⟨T.swap, l2mul (cM u2) w2, ?_⟩
  have h1 := integral_prod_swap (μ := momMeasure d) (ν := momMeasure d)
    (fun z : Mom d × Mom d => conj (hatC u z.1) * hatC K (z.1 - z.2) * hatC v z.2)
  refine h1.trans ?_
  rw [integral_prod _ T]
  have h2 : ∀ p, ∫ q, conj (hatC u p) * hatC K (p - q) * hatC v q ∂momMeasure d =
      conj (hatC u p) * hatC (fun x => K x * v x) p := by
    intro p
    simp_rw [mul_assoc]
    rw [integral_const_mul, (rep K1 K2 v1 v2 p).2]
    rfl
  simp_rw [h2]
  exact (parsC u1 u2 w1 w2).2

/-- The mixed term with the kernel of `P`. -/
theorem fourier_mixed (P : Mom d → Matrix (Fin m) (Fin m) ℂ) (hP : Measurable P) (hproj : ∀ x, IsProj (P x))
    (htr : Integrable fun x => (P x).trace.re) (F : Fin n → Mom d → Fin m → ℂ)
    (hF : ∀ j b, ContDiff ℝ ∞ fun x => F j x b) (hc : ∀ j b, HasCompactSupport fun x => F j x b) :
    ∫ z : Mom d × Mom d, ⟪z.1, z.2⟫_ℝ * pairX (hatMat P) (fun j => hatVec (F j)) z.1 z.2
        ∂((momMeasure d).prod (momMeasure d)) =
      ∑ j, ∫ x, ∑ a : Fin d, (star (fun b => partialD a (fun y => F j y b) x) ⬝ᵥ
        P x *ᵥ fun b => partialD a (fun y => F j y b) x).re := by
  haveI := sf d
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Fin d → Fin m → Mom d → ℂ, D = fun j a b => partialD a fun y => F j y b := ⟨_, rfl⟩
  have hs : ∀ j a b, ContDiff ℝ ∞ (D j a b) := fun j a b => by
    rw [hD]
    exact ((hF j b).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hk : ∀ j a b, HasCompactSupport (D j a b) := fun j a b => by
    rw [hD]
    exact (hc j b).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single a 1)
  have hPm : ∀ b c, Measurable fun x => P x b c := fun b c => (measurable_pi_apply c).comp ((measurable_pi_apply b).comp hP)
  have K1 : ∀ b c, Integrable fun x => P x b c := fun b c =>
    htr.mono' (hPm b c).aestronglyMeasurable (Filter.Eventually.of_forall fun x => pr_le (hproj x) b c)
  have K2 : ∀ b c, MemLp (fun x => P x b c) 2 := fun b c => by
    refine (memLp_two_iff_integrable_sq_norm (hPm b c).aestronglyMeasurable).mpr ?_
    refine htr.mono' ((hPm b c).norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (pr_row (hproj x) b)
    exact Finset.single_le_sum (f := fun c => ‖P x b c‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ c)
  have M : ∀ j a b c, _ := fun j a b c => mixed_term (K1 b c) (K2 b c)
    ((hs j a b).continuous.integrable_of_hasCompactSupport (hk j a b))
    ((hs j a b).continuous.memLp_of_hasCompactSupport (hk j a b)) (hat_integrable _ (hs j a b) (hk j a b))
    ((hs j a c).continuous.integrable_of_hasCompactSupport (hk j a c))
    ((hs j a c).continuous.memLp_of_hasCompactSupport (hk j a c)) (hat_integrable _ (hs j a c) (hk j a c))
    ((hk j a c).exists_bound_of_continuous (hs j a c).continuous)
  have h1 : ∀ z : Mom d × Mom d, ⟪z.1, z.2⟫_ℝ * pairX (hatMat P) (fun j => hatVec (F j)) z.1 z.2 =
      (∑ j, ∑ a, ∑ b, ∑ c, conj (hatC (D j a b) z.2) * hatC (fun x => P x b c) (z.2 - z.1) * hatC (D j a c) z.1).re := by
    intro z
    have e1 : ⟪z.1, z.2⟫_ℝ = ∑ a, z.1 a * z.2 a := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
    have e2 : pairX (hatMat P) (fun j => hatVec (F j)) z.1 z.2 = (∑ j, ∑ b, ∑ c, conj (hatC (fun y => F j y b) z.2) *
        hatC (fun x => P x b c) (z.2 - z.1) * hatC (fun y => F j y c) z.1).re := by
      unfold pairX
      congr 1
      exact Finset.sum_congr rfl fun j _ => dot2 _ _ _
    rw [e1, e2, ← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD]
    simp only [hatC_partialD _ (hF j b) (hc j b), hatC_partialD _ (hF j c) (hc j c), map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination ((z.1 a : ℂ) * (z.2 a : ℂ) * conj (hatC (fun y => F j y b) z.2) *
      hatC (fun x => P x b c) (z.2 - z.1) * hatC (fun y => F j y c) z.1) * Complex.I_mul_I
  have h2 : ∀ x (j : Fin n) (a : Fin d), (star (fun b => partialD a (fun y => F j y b) x) ⬝ᵥ
      P x *ᵥ fun b => partialD a (fun y => F j y b) x).re = (∑ b, ∑ c, conj (D j a b x) * (P x b c * D j a c x)).re := by
    intro x j a
    congr 1
    rw [dot2, hD]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
  simp_rw [h1, h2]
  have I4 : ∀ j a b, Integrable (fun z : Mom d × Mom d => ∑ c, conj (hatC (D j a b) z.2) *
      hatC (fun x => P x b c) (z.2 - z.1) * hatC (D j a c) z.1) ((momMeasure d).prod (momMeasure d)) :=
    fun j a b => integrable_finsetSum _ fun c _ => (M j a b c).1
  have I3 := fun j a => integrable_finsetSum Finset.univ fun b _ => I4 j a b
  have I2 := fun j => integrable_finsetSum Finset.univ fun a _ => I3 j a
  have I1 := integrable_finsetSum Finset.univ fun j _ => I2 j
  have J4 : ∀ j a b, Integrable fun x => ∑ c, conj (D j a b x) * (P x b c * D j a c x) :=
    fun j a b => integrable_finsetSum _ fun c _ => (M j a b c).2.1
  have J3 := fun j a => integrable_finsetSum Finset.univ fun b _ => J4 j a b
  have J3r : ∀ j a, Integrable fun x => (∑ b, ∑ c, conj (D j a b x) * (P x b c * D j a c x)).re := fun j a => (J3 j a).re
  have hre : ∀ {α : Type} [MeasurableSpace α] {ν : Measure α} {G : α → ℂ}, Integrable G ν →
      ∫ z, (G z).re ∂ν = (∫ z, G z ∂ν).re := fun h => integral_re h
  rw [hre I1, integral_finsetSum _ fun j _ => I2 j, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun a _ => I3 j a, integral_finsetSum _ fun a _ => J3r j a, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (hre (J3 j a)).symm
  congr 1
  rw [integral_finsetSum _ fun b _ => I4 j a b, integral_finsetSum _ fun b _ => J4 j a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => (M j a b c).1, integral_finsetSum _ fun c _ => (M j a b c).2.1]
  exact Finset.sum_congr rfl fun c _ => (M j a b c).2.2

end HubbardTexture
