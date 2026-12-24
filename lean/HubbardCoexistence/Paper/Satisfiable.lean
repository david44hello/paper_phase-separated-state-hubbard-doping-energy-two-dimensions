-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.TheoremOne
import HubbardCoexistence.Phys.TheoremThree
import Mathlib

/-!
# The exchange density exists, and the hypotheses of the main theorems can be satisfied

The first statement says that the limit that defines the exchange density `a` in Section 1.1 exists and is
positive. The others are not in the paper. They show that Theorem 1.1 and the pinned part of Theorem 1.3 do
not hold for the empty reason that no ground state or no limit exists.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

open Filter Phys
open scoped BigOperators InnerProductSpace

/-! ### Ground states exist -/

section Existence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- On a nonzero subspace the lowest expectation is attained. -/
private lemma exists_groundVector (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (hK : ∃ χ ∈ K, χ ≠ 0) : ∃ ψ, IsGroundVector A K ψ := by
  have hcont : Continuous fun ψ : Fock ι => expect A ψ := by
    have hA : Continuous A := A.continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (continuous_id.inner hA)
  have hcomp : IsCompact (Metric.sphere (0 : Fock ι) 1 ∩ K) :=
    (isCompact_sphere _ _).inter_right K.closed_of_finiteDimensional
  have hne : (Metric.sphere (0 : Fock ι) 1 ∩ K).Nonempty := by
    obtain ⟨χ, hχ, h0⟩ := hK
    have hn : ‖χ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    refine ⟨((‖χ‖⁻¹ : ℝ) : ℂ) • χ, ?_, K.smul_mem _ hχ⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hn]
  obtain ⟨ψ, ⟨h1, h2⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have h1' : ‖ψ‖ = 1 := mem_sphere_zero_iff_norm.mp h1
  have hleast : IsLeast {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re} (expect A ψ) := by
    refine ⟨⟨ψ, h2, h1', rfl⟩, ?_⟩
    rintro r ⟨χ, hχ, hχ1, rfl⟩
    exact hmin ⟨mem_sphere_zero_iff_norm.mpr hχ1, hχ⟩
  exact ⟨ψ, h2, h1', hleast.csInf_eq.symm⟩

/-- The density operator of a ground vector is a ground state. -/
private lemma isGroundState_pureOp {A : Module.End ℂ (Fock ι)} {K : Submodule ℂ (Fock ι)}
    {ψ : Fock ι} (h : IsGroundVector A K ψ) : IsGroundState A K (pureOp ψ) := by
  obtain ⟨hK, h1, hE⟩ := h
  have happ : ∀ χ, pureOp ψ χ = ⟪ψ, χ⟫_ℂ • ψ := fun _ => rfl
  refine ⟨⟨fun χ χ' => ?_, fun χ => ?_⟩, ?_, ?_, ?_⟩
  · rw [happ, happ, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  · rw [happ, inner_smul_left, inner_conj_symm, inner_mul_symm_re_eq_norm]
    exact norm_nonneg _
  · rw [← one_mul (pureOp ψ), trace_mul_pureOp, Module.End.one_apply, inner_self_eq_norm_sq_to_K, h1]
    simp
  · rintro _ ⟨χ, rfl⟩
    exact K.smul_mem _ hK
  · rw [stateExpect, trace_mul_pureOp]
    exact hE

/-- The projected sectors with at most one electron per site are nonzero. -/
private lemma exists_projected_vector (V : Type*) [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : n ≤ Fintype.card V) :
    ∃ χ ∈ projectedSpace V ⊓ electronSector (V × Fin 2) n, χ ≠ 0 := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := n)
    (by simpa using hn)
  obtain ⟨S₀, hdouble, hcard⟩ : ∃ S₀ : Finset (V × Fin 2), NoDouble S₀ ∧ S₀.card = n :=
    ⟨T ×ˢ {0}, fun x hx => absurd (Finset.mem_product.mp hx.2).2 (by simp), by simp [hT]⟩
  refine ⟨EuclideanSpace.single S₀ 1, ⟨fun S hS => ?_, fun S hS => ?_⟩, ?_⟩
  · have : S ≠ S₀ := fun h => hS (h ▸ hdouble)
    simp [this]
  · have : S ≠ S₀ := fun h => hS (h ▸ hcard)
    simp [this]
  · intro h
    have := congrArg (fun ψ : Fock (V × Fin 2) => ψ S₀) h
    simp at this

end Existence

set_option linter.unusedVariables false in
/-- Both pinned models have ground states on every even torus with `L ≥ 4`. The theorem covers all real `U`, `r` and
`lam`, for the operators that the same formulas give. The physical pin is the case `U > 0`, `r > 0` and `lam > 0`. -/
theorem pinned_ground_state_exists (d : Dim) (m : Model) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L)
    (U r lam : ℝ) : ∃ ρ, IsPinnedGroundState d L U m r lam ρ := by
  have hn : torusSites d L - 1 ≤ Fintype.card (Site d.toNat L) := by
    rw [card_site]; exact Nat.sub_le _ _
  obtain ⟨χ, hχ, h0⟩ := exists_projected_vector (Site d.toNat L) hn
  cases m with
  | hubbard =>
    obtain ⟨ψ, hψ⟩ := exists_groundVector
      (hubbardOp (torusGraph d.toNat L) U + pinOp d L U r lam) _ ⟨χ, hχ.2, h0⟩
    exact ⟨pureOp ψ, isGroundState_pureOp hψ⟩
  | tJ =>
    obtain ⟨ψ, hψ⟩ := exists_groundVector
      (tJOp (torusGraph d.toNat L) (exchangeJ U) + pinOp d L U r lam) _ ⟨χ, hχ, h0⟩
    exact ⟨pureOp ψ, isGroundState_pureOp hψ⟩

/-- Every sector of either model on the torus has a pure ground state. -/
private lemma exists_torusGround (d : Dim) (m : Model) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) :
    ∃ ψ : Fock (Site d.toNat L × Fin 2), ‖ψ‖ = 1 ∧ IsTorusGround d L m U h (pureOp ψ) := by
  have hn : torusSites d L - h ≤ Fintype.card (Site d.toNat L) := by
    rw [card_site]; exact Nat.sub_le _ _
  obtain ⟨χ, hχ, h0⟩ := exists_projected_vector (Site d.toNat L) hn
  cases m with
  | hubbard =>
    obtain ⟨ψ, hψ⟩ := exists_groundVector (hubbardOp (torusGraph d.toNat L) U) _ ⟨χ, hχ.2, h0⟩
    exact ⟨ψ, hψ.2.1, isGroundState_pureOp hψ⟩
  | tJ =>
    obtain ⟨ψ, hψ⟩ := exists_groundVector (tJOp (torusGraph d.toNat L) (exchangeJ U)) _ ⟨χ, hχ, h0⟩
    exact ⟨ψ, hψ.2.1, isGroundState_pureOp hψ⟩

/-! ### The averaged spin matrices are bounded -/

/-- Spin matrix units are contractions: in the occupation basis they are signed partial injections. -/
private lemma norm_spinUnit_le {V : Type*} [Fintype V] [DecidableEq V] (x : V) (s t : Fin 2)
    (ψ : Fock (V × Fin 2)) : ‖spinUnit x s t ψ‖ ≤ ‖ψ‖ := by
  classical
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  set P : Finset (V × Fin 2) → Prop := fun S => (x, s) ∈ S ∧ (x, 1 - s) ∉ S with hP
  set f : Finset (V × Fin 2) → Finset (V × Fin 2) := fun S => hopTo (x, t) (x, s) S with hf
  have hamp : ∀ S, |hopAmp (stdSign (V × Fin 2)) (x, t) (x, s) S| = 1 := by
    intro S
    unfold hopAmp
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun k _ => ?_
    have h1 : ∀ i, |(stdSign (V × Fin 2)).sgn k i| = 1 := fun i => by
      have := (stdSign (V × Fin 2)).sq_one k i
      rw [← abs_mul_abs_self] at this
      nlinarith [abs_nonneg ((stdSign (V × Fin 2)).sgn k i)]
    rw [abs_mul, h1, h1, one_mul]
  have hterm : ∀ S, ‖spinUnit x s t ψ S‖ ^ 2 = if P S then ‖ψ (f S)‖ ^ 2 else 0 := by
    intro S
    rw [LocalGauge.spinUnit_apply]
    by_cases h : P S
    · rw [ite_eq_left h, ite_eq_left h, norm_mul, Complex.norm_real, Real.norm_eq_abs, hamp, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, norm_zero]; norm_num
  have hinj : Set.InjOn f {S | P S} := by
    have key : ∀ S, P S → hopTo (x, s) (x, t) (f S) = S := by
      rintro S ⟨h1, h2⟩
      ext ⟨y, u⟩
      simp only [hf, hopTo, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, ne_eq]
      by_cases hy : y = x
      · subst hy
        have hu : u = s ∨ u = 1 - s := (by decide : ∀ a b : Fin 2, a = b ∨ a = 1 - b) u s
        have ht : t = s ∨ t = 1 - s := (by decide : ∀ a b : Fin 2, a = b ∨ a = 1 - b) t s
        have hne : (1 - s : Fin 2) ≠ s := (by decide : ∀ b : Fin 2, 1 - b ≠ b) s
        rcases hu with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [h1, h2, hne]
      · simp [hy]
    intro S hS S' hS' h
    rw [← key S hS, ← key S' hS', h]
  calc ∑ S, ‖spinUnit x s t ψ S‖ ^ 2 = ∑ S ∈ Finset.univ.filter P, ‖ψ (f S)‖ ^ 2 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => hterm S
    _ = ∑ S ∈ (Finset.univ.filter P).image f, ‖ψ S‖ ^ 2 := by
        rw [Finset.sum_image]
        intro S hS S' hS'
        exact hinj (by simpa using hS) (by simpa using hS')
    _ ≤ ∑ S, ‖ψ S‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- Products of contractions are contractions. -/
private lemma norm_list_prod_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (B : α → Module.End ℂ (Fock ι)) (hB : ∀ i ψ, ‖B i ψ‖ ≤ ‖ψ‖) (l : List α) (ψ : Fock ι) :
    ‖(l.map B).prod ψ‖ ≤ ‖ψ‖ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact (hB i _).trans ih

/-- The averaged spin matrices of a unit vector have entries of modulus at most one. -/
private lemma norm_torusFamily_le {d L : ℕ} [NeZero L] {ψ : Fock (Site d L × Fin 2)} (h1 : ‖ψ‖ = 1)
    (W : Window d) (σ τ : W → Fin 2) : ‖torusFamily (pureOp ψ) W σ τ‖ ≤ 1 := by
  refine norm_average_le _ 1 fun x => ?_
  rw [trace_mul_pureOp]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h1, one_mul, ← h1]
  exact norm_list_prod_le _ (fun i χ => norm_spinUnit_le _ _ _ χ) _ ψ

/-! ### Convergent sequences of ground states -/

/-- For given sizes, couplings and hole numbers, ground states can be chosen so that their averaged spin
matrices converge along a subsequence. -/
private lemma exists_convergent_groundSequence (d : Dim) (m : Model) (L : ℕ → ℕ) (U : ℕ → ℝ) (h : ℕ → ℕ)
    (hL : ∀ n, IsEvenTorusSize (L n)) (hU : ∀ n, 0 < U n) (hh : ∀ n, h n ≤ torusSites d (L n)) :
    ∃ (φ : ℕ → ℕ) (S : GroundSequence d m) (ω : LocalFamily d.toNat), StrictMono φ ∧
      (∀ n, S.L n = L (φ n)) ∧ (∀ n, S.U n = U (φ n)) ∧ (∀ n, S.h n = h (φ n)) ∧
      LocalTendsto S.family ω ∧ ∀ W σ τ, ‖ω W σ τ‖ ≤ 1 := by
  have hne : ∀ n, NeZero (L n) := fun n => ⟨by have := (hL n).1; omega⟩
  choose ψ hψ1 hψ using fun n => exists_torusGround d m (L n) (U n) (h n)
  let S₀ : GroundSequence d m :=
    { L := L, ne := hne, even_size := hL, U := U, U_pos := hU, h := h, h_le := hh
      ρ := fun n => pureOp (ψ n), ground := hψ }
  have hbound : ∀ n W σ τ, ‖S₀.family n W σ τ‖ ≤ 1 := fun n W σ τ => norm_torusFamily_le (hψ1 n) W σ τ
  obtain ⟨φ, ω, hφ, hω⟩ := exists_local_subsequence S₀.family 1
    fun W => Eventually.of_forall fun n σ τ => hbound n W σ τ
  refine ⟨φ, { L := fun n => L (φ n), ne := fun n => hne _, even_size := fun n => hL _
               U := fun n => U (φ n), U_pos := fun n => hU _, h := fun n => h (φ n)
               h_le := fun n => hh _, ρ := fun n => pureOp (ψ (φ n)), ground := fun n => hψ _ },
    ω, hφ, fun _ => rfl, fun _ => rfl, fun _ => rfl, hω, fun W σ τ => ?_⟩
  exact le_of_tendsto (hω W σ τ).norm (Eventually.of_forall fun n => hbound (φ n) W σ τ)

/-! ### Choice of the parameters -/

/-- The coupling with polaron length `R`. -/
private lemma polaronR_coupling (d : Dim) {R : ℝ} (hR : 0 < R) :
    polaronR d (4 * R ^ (d.toNat + 2)) = R := by
  have e : exchangeJ (4 * R ^ (d.toNat + 2)) = R ^ (-(d.toReal + 2)) := by
    rw [exchangeJ, Real.rpow_neg hR.le, ← dim_cast, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_add,
      Real.rpow_natCast]
    field_simp
  have hd : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
  rw [polaronR, e, ← Real.rpow_mul hR.le]
  have : -(d.toReal + 2) * (-1 / (d.toReal + 2)) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- Hole numbers `⌊δ N⌋` have density `δ` up to `1 / N`. -/
private lemma abs_holeDensity_floor_sub_le (d : Dim) {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 ≤ δ) :
    |holeDensity d L ⌊δ * torusSites d L⌋₊ - δ| ≤ 1 / torusSites d L := by
  have hN : (0 : ℝ) < torusSites d L := by unfold torusSites; positivity
  have h1 := Nat.floor_le (mul_nonneg hδ hN.le)
  have h2 := Nat.lt_floor_add_one (δ * torusSites d L)
  have e : holeDensity d L ⌊δ * torusSites d L⌋₊ - δ =
      ((⌊δ * torusSites d L⌋₊ : ℝ) - δ * torusSites d L) / torusSites d L := by
    unfold holeDensity; field_simp
  rw [e, abs_div, abs_of_pos hN]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- Hole numbers `⌊δ N⌋` with `δ ≤ 1` are admissible. -/
private lemma floor_le_torusSites (d : Dim) (L : ℕ) {δ : ℝ} (hδ : δ ≤ 1) :
    ⌊δ * torusSites d L⌋₊ ≤ torusSites d L := by
  refine Nat.floor_le_of_le ?_
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hδ

/-- The length `n + n₀` with `n₀ ≥ 2` and `n₀ ≥ c`. -/
private def lengthSeq (c : ℝ) (n : ℕ) : ℕ := n + (⌈c⌉₊ + 2)

private lemma lengthSeq_two_le (c : ℝ) (n : ℕ) : 2 ≤ lengthSeq c n := by unfold lengthSeq; omega

private lemma lengthSeq_pos (c : ℝ) (n : ℕ) : (0 : ℝ) < lengthSeq c n := by
  have := lengthSeq_two_le c n
  exact_mod_cast (by omega : 0 < lengthSeq c n)

private lemma lengthSeq_tendsto (c : ℝ) : Tendsto (fun n => (lengthSeq c n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)

/-- The density `c / R^d` is at most one. -/
private lemma density_le_one (d : Dim) (c : ℝ) (n : ℕ) : c / (lengthSeq c n : ℝ) ^ d.toNat ≤ 1 := by
  have h1 : (1 : ℝ) ≤ lengthSeq c n := by
    have := lengthSeq_two_le c n
    exact_mod_cast (by omega : 1 ≤ lengthSeq c n)
  have h2 : c ≤ lengthSeq c n := by
    refine (Nat.le_ceil c).trans ?_
    unfold lengthSeq
    exact_mod_cast (by omega : ⌈c⌉₊ ≤ n + (⌈c⌉₊ + 2))
  rw [div_le_one (pow_pos (lengthSeq_pos c n) _)]
  exact h2.trans (le_self_pow₀ h1 (by have := dim_two_le d; omega))

private lemma isEvenTorusSize_two_mul {k : ℕ} (hk : 2 ≤ k) : IsEvenTorusSize (2 * k) :=
  ⟨by omega, even_two_mul k⟩

/-! ### Limits exist -/

/-- For both models and every scaled density `c > 0` there are ground states along a joint limit with a
translation-averaged local spin limit. -/
theorem joint_limits_exist (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) :
    ∃ (S : GroundSequence d m) (ω : LocalFamily d.toNat),
      Tendsto (fun n => polaronR d (S.U n)) atTop atTop ∧
      Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop ∧
      Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop
        (nhds c) ∧
      LocalTendsto S.family ω := by
  let R : ℕ → ℕ := lengthSeq c
  let L : ℕ → ℕ := fun n => 2 * R n ^ 2
  let U : ℕ → ℝ := fun n => 4 * (R n : ℝ) ^ (d.toNat + 2)
  let δ : ℕ → ℝ := fun n => c / (R n : ℝ) ^ d.toNat
  have hRpos : ∀ n, (0 : ℝ) < R n := lengthSeq_pos c
  have hRtop : Tendsto (fun n => (R n : ℝ)) atTop atTop := lengthSeq_tendsto c
  have hpol : ∀ n, polaronR d (U n) = R n := fun n => polaronR_coupling d (hRpos n)
  have hL : ∀ n, IsEvenTorusSize (L n) := fun n => isEvenTorusSize_two_mul <| by
    have := lengthSeq_two_le c n
    exact this.trans (Nat.le_self_pow two_ne_zero _)
  obtain ⟨φ, S, ω, hφ, hSL, hSU, hSh, hω, -⟩ := exists_convergent_groundSequence d m L U
    (fun n => ⌊δ n * torusSites d (L n)⌋₊) hL (fun n => by have := hRpos n; positivity)
    fun n => floor_le_torusSites d (L n) (density_le_one d c n)
  refine ⟨S, ω, ?_, ?_, ?_, hω⟩
  · simp only [hSU, hpol]
    exact hRtop.comp hφ.tendsto_atTop
  · simp only [hSU, hSL, hpol]
    refine Tendsto.comp (g := fun n => (L n : ℝ) / R n) ?_ hφ.tendsto_atTop
    refine (hRtop.const_mul_atTop (two_pos : (0 : ℝ) < 2)).congr fun n => ?_
    have := (hRpos n).ne'
    simp only [L]
    push_cast
    field_simp
  · simp only [hSU, hSL, hSh, hpol]
    refine Tendsto.comp (g := fun n => holeDensity d (L n) ⌊δ n * torusSites d (L n)⌋₊ *
      (R n : ℝ) ^ d.toReal) ?_ hφ.tendsto_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hRtop.inv_tendsto_atTop
    have hR := hRpos n
    have hLpos : 0 < L n := by have := (hL n).1; omega
    have hP : (0 : ℝ) < (R n : ℝ) ^ d.toNat := by positivity
    have h1 := abs_holeDensity_floor_sub_le d hLpos (div_nonneg hc.le hP.le : 0 ≤ δ n)
    have hc' : c = δ n * (R n : ℝ) ^ d.toNat := by simp only [δ]; field_simp
    have hN : (torusSites d (L n) : ℝ) = (2 * (R n : ℝ)) ^ d.toNat * (R n : ℝ) ^ d.toNat := by
      simp only [torusSites, L]
      push_cast
      rw [← mul_pow]
      ring
    have h2R : (R n : ℝ) ≤ (2 * (R n : ℝ)) ^ d.toNat := by
      have h2 : (1 : ℝ) ≤ R n := by
        have := lengthSeq_two_le c n
        exact_mod_cast (by omega : 1 ≤ lengthSeq c n)
      calc (R n : ℝ) ≤ 2 * R n := by linarith
        _ ≤ _ := le_self_pow₀ (by linarith) (by have := dim_two_le d; omega)
    rw [← dim_cast, Real.rpow_natCast]
    conv_lhs => rw [hc']
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hP.le]
    calc _ ≤ 1 / (torusSites d (L n) : ℝ) * (R n : ℝ) ^ d.toNat := by gcongr
      _ = ((2 * (R n : ℝ)) ^ d.toNat)⁻¹ := by rw [hN]; field_simp
      _ ≤ (R n : ℝ)⁻¹ := by gcongr

/-- At every density `δ ∈ [0, 1]` and coupling there is a thermodynamic limit with bounded entries. -/
private lemma exists_thermoLimit (d : Dim) (m : Model) {δ U : ℝ} (hU : 0 < U) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ ω : LocalFamily d.toNat, IsThermoLimit d m δ U ω ∧ ∀ W σ τ, ‖ω W σ τ‖ ≤ 1 := by
  let L : ℕ → ℕ := fun n => 2 * (n + 2)
  have hL : ∀ n, IsEvenTorusSize (L n) := fun n => isEvenTorusSize_two_mul (by omega)
  have hLtop : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => by simp only [L, id]; omega) tendsto_id
  obtain ⟨φ, S, ω, hφ, hSL, hSU, hSh, hω, hb⟩ := exists_convergent_groundSequence d m L (fun _ => U)
    (fun n => ⌊δ * torusSites d (L n)⌋₊) hL (fun _ => hU) fun n => floor_le_torusSites d (L n) h1
  refine ⟨ω, ⟨S, hSU, ?_, ?_, hω⟩, hb⟩
  · rw [show S.L = L ∘ φ from funext hSL]
    exact hLtop.comp hφ.tendsto_atTop
  · simp only [hSL, hSh]
    refine Tendsto.comp (g := fun n => holeDensity d (L n) ⌊δ * torusSites d (L n)⌋₊) ?_ hφ.tendsto_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hLtop).inv_tendsto_atTop
    have hLpos : 0 < L n := by have := (hL n).1; omega
    refine (abs_holeDensity_floor_sub_le d hLpos h0).trans ?_
    rw [one_div]
    simp only [Pi.inv_apply, Function.comp_apply]
    gcongr
    exact Nat.le_self_pow (by have := dim_two_le d; omega) _

/-- For both models and every scaled density `c > 0` there are limits of ground states with the thermodynamic limit
first: translation-averaged local spin limits `ω_k` at fixed `δ_k` and `U_k`, and then a limit `ω'` along `R_k → ∞`,
`δ_k R_k^d → c`. -/
theorem iterated_limits_exist (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) :
    ∃ (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat),
      (∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k)) ∧
      Tendsto (fun k => polaronR d (U k)) atTop atTop ∧
      Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (nhds c) ∧
      LocalTendsto ω ω' := by
  let R : ℕ → ℕ := lengthSeq c
  let U : ℕ → ℝ := fun k => 4 * (R k : ℝ) ^ (d.toNat + 2)
  let δ : ℕ → ℝ := fun k => c / (R k : ℝ) ^ d.toNat
  have hRpos : ∀ k, (0 : ℝ) < R k := lengthSeq_pos c
  have hpol : ∀ k, polaronR d (U k) = R k := fun k => polaronR_coupling d (hRpos k)
  have hU : ∀ k, 0 < U k := fun k => by have := hRpos k; positivity
  have hδ : ∀ k, 0 < δ k := fun k => by have := hRpos k; positivity
  choose ω hω hb using fun k => exists_thermoLimit d m (hU k) (hδ k).le (density_le_one d c k)
  obtain ⟨φ, ω', hφ, hω'⟩ := exists_local_subsequence ω 1
    fun W => Eventually.of_forall fun k σ τ => hb k W σ τ
  refine ⟨δ ∘ φ, U ∘ φ, fun k => ω (φ k), ω', fun k => ⟨hU _, hδ _, hω _⟩, ?_, ?_, hω'⟩
  · simp only [Function.comp_apply, hpol]
    exact (lengthSeq_tendsto c).comp hφ.tendsto_atTop
  · refine tendsto_const_nhds.congr fun k => ?_
    have := (hRpos (φ k)).ne'
    simp only [Function.comp_apply, hpol, δ]
    rw [← dim_cast, Real.rpow_natCast]
    field_simp

/-- The integrands in the pinned part of Theorem 1.3 are integrable on the cube, so the bounds there are bounds
on genuine integrals. -/
theorem pinned_integrand_integrable {d L : ℕ} [NeZero L] {r : ℝ} {φ : Space d → ℝ}
    (hφ : IsGroundMode r φ) (M R : ℝ) (f : Site d L → ℝ) :
    MeasureTheory.IntegrableOn (fun y => |rescaled R f y - φ y ^ 2|) (spaceCube d M) := by
  have hcomp : IsCompact (spaceCube d M) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h : spaceCube d M = ⋂ j : Fin d, {y : Space d | |y j| ≤ M} := by
        ext y; simp [spaceCube]
      rw [h]
      exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Space d)) (r := √(d * M ^ 2))).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j, ‖y j‖ ^ 2 ≤ ∑ _j : Fin d, M ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
        _ = d * M ^ 2 := by simp
  have hmeas : Measurable (rescaled (d := d) R f) := by
    have h1 : Measurable fun y : Space d => fun j : Fin d => ⌊R * y j⌋ :=
      measurable_pi_iff.mpr fun j =>
        Int.measurable_floor.comp ((by fun_prop : Continuous fun y : Space d => R * y j).measurable)
    exact (measurable_of_countable fun z : Fin d → ℤ => R ^ d * f (toTorus L z)).comp h1
  have hbound : ∀ y : Space d, ‖rescaled R f y‖ ≤ |R ^ d| * ∑ x, |f x| := fun y => by
    rw [rescaled, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
      (abs_nonneg _)
  have h1 : MeasureTheory.IntegrableOn (rescaled (d := d) R f) (spaceCube d M) :=
    MeasureTheory.Measure.integrableOn_of_bounded hcomp.measure_lt_top.ne hmeas.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ hbound)
  exact (h1.sub ((hφ.1.pow 2).continuousOn.integrableOn_compact hcomp)).abs

/-- The exchange density `a = lim A(Λ) / N` of the undoped model: the limit along even tori exists and is positive. -/
theorem section_1_1_exchange_density (d : Dim) :
    Tendsto (fun n : ℕ => undopedMax (torusGraph d.toNat (2 * n + 4)) /
      ((2 * n + 4 : ℕ) : ℝ) ^ d.toNat) atTop (nhds (exchangeDensity d.toNat)) ∧
      0 < exchangeDensity d.toNat :=
  Phys.exchange_density_tendsto d.toNat (by cases d <;> simp [Dim.toNat])

end HubbardCoexistence
