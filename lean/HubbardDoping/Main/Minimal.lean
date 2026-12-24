-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.All
import HubbardCoexistence.Paper.Statements
import HubbardCoexistence.Paper.Satisfiable
import HubbardCoexistence.Phys.LocalStates
import HubbardCoexistence.Phys.ExchangeDensity
import HubbardCoexistence.Phys.Crossover.Singlet
import Mathlib

/-! # The exchange density is the largest singlet density of translation invariant spin states -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open HubbardCoexistence HubbardCoexistence.Phys

namespace Minimal

open HubbardCoexistence.Phys.LocalStates
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace

/-! ### Density matrices as ensembles of spin functions -/

/-- For `M = B* B` and a permutation `e`, the squared differences of the columns sum to `2 tr M - 2 Re ∑ M (e i) i`. -/
private lemma sum_norm_sub {κ ι : Type*} [Fintype κ] [Fintype ι] (B : Matrix κ ι ℂ) (e : Equiv.Perm ι) :
    ∑ i, ∑ k, ‖B k (e i) - B k i‖ ^ 2 =
      2 * (B.conjTranspose * B).trace.re - 2 * (∑ i, (B.conjTranspose * B) (e i) i).re := by
  have hent : ∀ i j, (B.conjTranspose * B) i j = ∑ k, starRingEnd ℂ (B k i) * B k j := by
    intro i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hpt : ∀ i k, ‖B k (e i) - B k i‖ ^ 2 =
      (starRingEnd ℂ (B k (e i)) * B k (e i)).re + (starRingEnd ℂ (B k i) * B k i).re -
        2 * (starRingEnd ℂ (B k (e i)) * B k i).re := by
    intro i k
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    ring
  have h1 : ∑ i, ∑ k, (starRingEnd ℂ (B k (e i)) * B k (e i)).re =
      (B.conjTranspose * B).trace.re := by
    rw [Equiv.sum_comp e fun i => ∑ k, (starRingEnd ℂ (B k i) * B k i).re]
    simp only [Matrix.trace, Matrix.diag, hent, Complex.re_sum]
  have h2 : ∑ i, ∑ k, (starRingEnd ℂ (B k i) * B k i).re = (B.conjTranspose * B).trace.re := by
    simp only [Matrix.trace, Matrix.diag, hent, Complex.re_sum]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, hent, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma sum_norm_sq {κ ι : Type*} [Fintype κ] [Fintype ι] (B : Matrix κ ι ℂ) :
    ∑ i, ∑ k, ‖B k i‖ ^ 2 = (B.conjTranspose * B).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

section Columns

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]

/-- The columns of `B` as a vector-valued function on the configurations without vacancies. -/
private def colState (B : Matrix κ (V → Fin 2) ℂ) (η : TJConf V) : EuclideanSpace ℂ κ :=
  if (holes η).card = 0 then WithLp.toLp 2 fun k => B k fun x => (η x).getD 0 else 0

/-- A spin configuration as a configuration without vacancies. -/
private def full (σ : V → Fin 2) : TJConf V := fun x => some (σ x)

omit [Fintype V] [DecidableEq V] in
private lemma full_injective : Function.Injective (full (V := V)) := fun _ _ h =>
  funext fun x => Option.some.inj (congrFun h x)

omit [DecidableEq V] in
private lemma holes_full (σ : V → Fin 2) : (holes (full σ)).card = 0 := by simp [holes, full]

omit [DecidableEq V] in
private lemma mem_range_full {η : TJConf V} (h : (holes η).card = 0) : η ∈ Set.range (full (V := V)) := by
  refine ⟨fun x => (η x).getD 0, funext fun x => ?_⟩
  have hx : η x ≠ none := by
    intro hx
    have hmem : x ∈ holes η := by simp [holes, hx]
    rw [Finset.card_eq_zero.mp h] at hmem
    simp at hmem
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hx
  simp [full, hs]

omit [DecidableEq V] [Fintype κ] in
private lemma colState_full (B : Matrix κ (V → Fin 2) ℂ) (σ : V → Fin 2) :
    colState B (full σ) = WithLp.toLp 2 fun k => B k σ := by
  unfold colState
  rw [ite_eq_left (holes_full σ)]
  simp [full]

omit [DecidableEq V] in
private lemma colState_supp (B : Matrix κ (V → Fin 2) ℂ) :
    SuppOn (fun η => (holes η).card = 0) (colState B) := fun _ hη => ite_eq_right hη

private lemma nsq_colState (B : Matrix κ (V → Fin 2) ℂ) :
    nsq (colState B) = (B.conjTranspose * B).trace.re := by
  rw [← sum_norm_sq]
  unfold nsq
  symm
  refine Fintype.sum_of_injective full full_injective _ _ (fun η hη => ?_) fun σ => ?_
  · rw [colState_supp B η fun h => hη (mem_range_full h)]
    simp
  · rw [colState_full, EuclideanSpace.norm_sq_eq]

private lemma sngl_colState (B : Matrix κ (V → Fin 2) ℂ) (x y : V) :
    Crossover.sngl x y (colState B) =
      (2 * (B.conjTranspose * B).trace.re -
        2 * (∑ σ, (B.conjTranspose * B) (σ ∘ Equiv.swap x y) σ).re) / 4 := by
  have h := sum_norm_sub B (confPerm (Equiv.swap x y))
  simp only [confPerm_apply] at h
  rw [← h, Finset.sum_div]
  unfold Crossover.sngl
  symm
  refine Fintype.sum_of_injective full full_injective _ _ (fun η hη => ?_) fun σ => ?_
  · split_ifs with hocc
    · have h0 : ¬(holes η).card = 0 := fun h => hη (mem_range_full h)
      have h1 : ¬(holes (swapAt x y η)).card = 0 := by rwa [Crossover.holes_swapAt hocc.1 hocc.2]
      rw [colState_supp B _ h0, colState_supp B _ h1]
      simp
    · rfl
  · have hsw : swapAt x y (full σ) = full (σ ∘ Equiv.swap x y) := rfl
    have hocc : full σ x ≠ none ∧ full σ y ≠ none := by simp [full]
    rw [ite_eq_left hocc, hsw, colState_full, colState_full, EuclideanSpace.norm_sq_eq]
    simp

end Columns

variable {d : ℕ}

/-- The singlet expectations of the bonds of a window sum to at most the exchange maximum. -/
private lemma window_bound {ω : LocalFamily d} (hω : IsSpinState ω) (W : Window d) :
    (1 / 2) * ∑ x : {x // x ∈ W}, ∑ y : {x // x ∈ W}, (if (regionGraph W).Adj x y then
      (1 - (∑ σ, ω W (σ ∘ Equiv.swap x y) σ).re) / 2 else 0) ≤ ExDensity.regMax W := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hω.1 W).1.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have htr : (B.conjTranspose * B).trace.re = 1 := by rw [← hB, (hω.1 W).2, Complex.one_re]
  have h1 := bot_mul_nsq_le (fun η' η => -exchangeMat (regionGraph W) η' η)
    (fun η => (holes η).card = 0) (colState_supp B)
  have hneg : qf (fun η' η => -exchangeMat (regionGraph W) η' η) (colState B) =
      -qf (exchangeMat (regionGraph W)) (colState B) := by simp [qf]
  rw [nsq_colState, htr, mul_one, hneg, Crossover.qf_exchangeMat] at h1
  have h2 : ∀ x y : {x // x ∈ W}, Crossover.sngl x y (colState B) =
      (1 - (∑ σ, ω W (σ ∘ Equiv.swap x y) σ).re) / 2 := by
    intro x y
    rw [sngl_colState, htr, ← hB]
    ring
  simp_rw [h2] at h1
  unfold ExDensity.regMax exMax
  linarith

/-! ### The value of one bond -/

/-- The singlet expectation of a bond in the direction `j` does not depend on the window or the place. -/
private lemma bond_value {ω : LocalFamily d} (hω : IsSpinState ω) (ht : IsTranslationInvariant ω)
    {W : Window d} {x y : {x // x ∈ W}} {j : Fin d} (h : y.1 = x.1 + Pi.single j 1) :
    (1 - (∑ σ, ω W (σ ∘ Equiv.swap x y) σ).re) / 2 = bondSinglet ω j := by
  obtain ⟨v, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  dsimp only at h
  subst h
  have hW : shiftWindow v (unitBond j) ⊆ W := by
    intro z hz
    simp only [shiftWindow, unitBond, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
    obtain ⟨u, rfl | rfl, rfl⟩ := hz
    · simpa using hx
    · simpa [add_comm] using hy
  have hperm : (shiftEquiv v (unitBond j)).permCongr (bondFlip j) =
      Equiv.swap (shiftEquiv v _ ⟨0, by simp [unitBond]⟩)
        (shiftEquiv v _ ⟨Pi.single j 1, by simp [unitBond]⟩) := by
    rw [bondFlip, Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
  have he := extends_swap hW (shiftEquiv v _ ⟨0, by simp [unitBond]⟩)
    (shiftEquiv v _ ⟨Pi.single j 1, by simp [unitBond]⟩)
  rw [← hperm] at he
  have hsum := sum_perm_eq hω hW he
  rw [sum_perm_shift ht] at hsum
  rw [bondSinglet_eq, hsum]
  have e1 : (⟨(shiftEquiv v (unitBond j) ⟨0, by simp [unitBond]⟩).1, hW (Subtype.prop _)⟩ : {x // x ∈ W}) =
      ⟨v, hx⟩ := Subtype.ext (by simp [shiftEquiv])
  have e2 : (⟨(shiftEquiv v (unitBond j) ⟨Pi.single j 1, by simp [unitBond]⟩).1, hW (Subtype.prop _)⟩ :
      {x // x ∈ W}) = ⟨v + Pi.single j 1, hy⟩ := Subtype.ext (by simp [shiftEquiv, add_comm])
  rw [e1, e2]

/-! ### Counting the bonds -/

private lemma single_add_single_ne (j j' : Fin d) :
    (Pi.single j 1 : Fin d → ℤ) + Pi.single j' 1 ≠ 0 := by
  intro h
  have h1 := congrFun h j
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, Pi.single_apply] at h1
  split_ifs at h1 <;> omega

/-- For neighbours `x`, `y` exactly one direction contributes. -/
private lemma dir_sum (b : Fin d → ℝ) {x y : Fin d → ℤ} {j : Fin d} (h : y = x + Pi.single j 1) :
    ∑ i, ((if y = x + Pi.single i 1 then b i else 0) + if x = y + Pi.single i 1 then b i else 0) = b j := by
  subst h
  have h2 : ∀ i, ¬x = x + Pi.single j 1 + Pi.single i 1 := by
    intro i hi
    rw [add_assoc] at hi
    exact single_add_single_ne j i (left_eq_add.mp hi)
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, ite_eq_right (h2 j), add_zero]
  · intro i _ hij
    rw [ite_eq_right (h2 i), add_zero]
    refine ite_eq_right fun hi => hij ?_
    have h3 := congrFun (add_left_cancel hi) j
    by_contra hne
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h3
    exact one_ne_zero h3
  · simp

private lemma sum_site (W : Window d) (z : Fin d → ℤ) (r : ℝ) :
    ∑ y : {x // x ∈ W}, (if y.1 = z then r else 0) = if z ∈ W then r else 0 := by
  rw [Finset.sum_coe_sort W fun y => if y = z then r else 0, Finset.sum_ite_eq']

/-- All sites that are not at the boundary carry a full set of bonds. -/
private lemma box_sum_le {ω : LocalFamily d} (hω : IsSpinState ω) (ht : IsTranslationInvariant ω)
    (W : Window d) :
    ((W.card : ℝ) - latBoundary W) * ∑ j, bondSinglet ω j ≤ ExDensity.regMax W := by
  set b : Fin d → ℝ := fun j => bondSinglet ω j with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => bondSinglet_nonneg hω j
  have h1 : ∀ x y : {x // x ∈ W},
      ∑ i, ((if y.1 = x.1 + Pi.single i 1 then b i else 0) +
        if x.1 = y.1 + Pi.single i 1 then b i else 0) ≤
      if (regionGraph W).Adj x y then (1 - (∑ σ, ω W (σ ∘ Equiv.swap x y) σ).re) / 2 else 0 := by
    intro x y
    by_cases hxy : (regionGraph W).Adj x y
    · rw [ite_eq_left hxy]
      obtain ⟨j, hj | hj⟩ := hxy
      · rw [bond_value hω ht hj, dir_sum b hj]
      · rw [Equiv.swap_comm, bond_value hω ht hj]
        exact ((Finset.sum_congr rfl fun i _ => add_comm _ _).trans (dir_sum b hj)).le
    · rw [ite_eq_right hxy]
      refine (Finset.sum_eq_zero fun i _ => ?_).le
      rw [ite_eq_right fun h => hxy ⟨i, Or.inl h⟩, ite_eq_right fun h => hxy ⟨i, Or.inr h⟩, add_zero]
  set T : ℝ := ∑ x : {x // x ∈ W}, ∑ y : {x // x ∈ W}, ∑ i,
    (if y.1 = x.1 + Pi.single i 1 then b i else 0) with hT
  have h2 : T + T ≤ ∑ x : {x // x ∈ W}, ∑ y : {x // x ∈ W}, (if (regionGraph W).Adj x y then
      (1 - (∑ σ, ω W (σ ∘ Equiv.swap x y) σ).re) / 2 else 0) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y)
    simp_rw [Finset.sum_add_distrib]
    congr 1
    rw [hT, Finset.sum_comm]
  have h3 := window_bound hω W
  have h4 : T = ∑ x ∈ W, ∑ i, if x + Pi.single i 1 ∈ W then b i else 0 := by
    rw [hT, ← Finset.sum_coe_sort W]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_site W _ _
  have h5 : ∀ (x : Fin d → ℤ) (i : Fin d), b i - (if x + Pi.single i 1 ∉ W then (1 : ℝ) else 0) * ∑ j, b j ≤
      if x + Pi.single i 1 ∈ W then b i else 0 := by
    intro x i
    have h6 := Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i)
    by_cases hm : x + Pi.single i 1 ∈ W
    · simp [hm]
    · simp only [hm, not_false_eq_true, ite_true, ite_false, one_mul]
      linarith
  have h7 : ∑ x ∈ W, ∑ i, (b i - (if x + Pi.single i 1 ∉ W then (1 : ℝ) else 0) * ∑ j, b j) ≤ T := by
    rw [h4]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => h5 x i
  have h8 : ∑ x ∈ W, ∑ i, (if x + Pi.single i 1 ∉ W then (1 : ℝ) else 0) ≤ latBoundary W := by
    rw [ExDensity.latBoundary_eq]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    have : (0 : ℝ) ≤ if x - Pi.single i 1 ∉ W then 1 else 0 := by split_ifs <;> norm_num
    linarith
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h7
  rw [Finset.sum_const, nsmul_eq_mul] at h7
  have h9 := mul_le_mul_of_nonneg_right h8 (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hb0 j)
  rw [sub_mul]
  linarith

/-- The bound in every dimension. -/
theorem singlet_density_le_nat {ω : LocalFamily d} (hω : IsSpinState ω) (ht : IsTranslationInvariant ω) :
    ∑ j, bondSinglet ω j ≤ exchangeDensity d := by
  rw [exchangeDensity_eq]
  set s := ∑ j, bondSinglet ω j with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => bondSinglet_nonneg hω j
  have key : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (s - ExDensity.boxDensity d) ≤ 2 * d * s := by
    intro n hn
    have hpos := ExDensity.card_latBox_pos (0 : Fin d → ℤ) fun _ : Fin d => hn
    have h1 := box_sum_le hω ht (latBox (0 : Fin d → ℤ) fun _ => n)
    have h2 := ExDensity.regMax_box_le (0 : Fin d → ℤ) fun _ : Fin d => hn
    have h3 := ExDensity.latBoundary_box_le (0 : Fin d → ℤ) fun _ : Fin d => le_refl n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← hs] at h1
    refine le_of_mul_le_mul_right ?_ hpos
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hn0
    have h5 := mul_le_mul_of_nonneg_right h3 hs0
    nlinarith
  by_contra hlt
  have hgap : 0 < s - ExDensity.boxDensity d := by linarith [not_le.mp hlt]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * d * s / (s - ExDensity.boxDensity d))
  rw [div_lt_iff₀ hgap] at hn
  have h1 := key (n + 1) (Nat.le_add_left 1 n)
  push_cast at h1
  linarith

end Minimal

/-- No translation invariant spin state on `ℤ^d` has a larger singlet density than `a`. -/
theorem singlet_density_le (d : Dim) (ω : LocalFamily d.toNat) (hω : IsSpinState ω) (ht : IsTranslationInvariant ω) :
    ∑ j, bondSinglet ω j ≤ exchangeDensity d.toNat :=
  Minimal.singlet_density_le_nat hω ht

/-- The value `a` is attained. -/
theorem exists_afMinimizer (d : Dim) : ∃ ω : LocalFamily d.toNat, IsSpinState ω ∧ IsAFMinimizer ω := by
  obtain ⟨c₀, cl, Ch, hc₀, -, -, h⟩ := theorem_1_1_local_coexistence_joint d
  obtain ⟨S, ω, h1, h2, h3, h4⟩ := joint_limits_exist d .tJ (c₀ / 2) (by linarith)
  obtain ⟨p, -, -, -, ωsat, ωAF, -, hAF, -, -, hmin, -⟩ :=
    h .tJ (c₀ / 2) S ω (by linarith) (by linarith) h1 h2 h3 h4
  exact ⟨ωAF, hAF, hmin⟩

end HubbardDoping
