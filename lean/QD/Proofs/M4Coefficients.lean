module

public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M3.M3HdruleClaim
public import QD.Statements.M4.M4FamiliesClaim
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proof of Lemma 8.16: coefficients of the product rule

A three-factor coefficient is the product of two two-factor coefficients. Vandermonde's identity reduces the sums of two-factor
coefficients to sums over `|k₁|`.
-/

public section

open Polynomial

namespace QD.M4Coefficients

variable (k j : Fin 3 → ℕ)

/-- The product of the coordinatewise binomial coefficients. -/
def coordChoose : ℕ :=
  ∏ i, (k i).choose (j i)

/-- Vandermonde's identity in each coordinate, summed against an arbitrary function of `|j|`. -/
lemma sum_coordChoose_mul (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Iic k, (coordChoose k j : ℝ) * F (multiIndexAbs j) =
      ∑ a ∈ Finset.range (multiIndexAbs k + 1), ((multiIndexAbs k).choose a : ℝ) * F a := by
  have hpoly : ∑ j ∈ Finset.Iic k, monomial (multiIndexAbs j) (coordChoose k j : ℝ) =
      (X + 1 : ℝ[X]) ^ multiIndexAbs k := by
    have h1 : ∀ i, (X + 1 : ℝ[X]) ^ k i = ∑ m ∈ Finset.Iic (k i), monomial m (((k i).choose m : ℕ) : ℝ) := by
      intro i
      rw [add_pow, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow, mul_one, ← C_mul_X_pow_eq_monomial, map_natCast, mul_comm]
    have h2 : (X + 1 : ℝ[X]) ^ multiIndexAbs k = ∏ i, (X + 1 : ℝ[X]) ^ k i := by
      rw [multiIndexAbs, Finset.prod_pow_eq_pow_sum]
    rw [h2]
    simp_rw [h1]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← C_mul_X_pow_eq_monomial]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, coordChoose, Nat.cast_prod, map_prod]
    rfl
  have h := congrArg (fun p : ℝ[X] => p.sum fun a c => c * F a) hpoly
  have hadd : ∀ p q : ℝ[X], (p + q).sum (fun a c => c * F a) =
      p.sum (fun a c => c * F a) + q.sum (fun a c => c * F a) := fun p q =>
    sum_add_index p q _ (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  let Φ : ℝ[X] →+ ℝ := AddMonoidHom.mk' (fun p => p.sum fun a c => c * F a) hadd
  have hΦ : ∀ (a : ℕ) (c : ℝ), Φ (monomial a c) = c * F a := fun a c =>
    sum_monomial_index c (fun a c => c * F a) (zero_mul _)
  change Φ _ = Φ _ at h
  have hbin : (X + 1 : ℝ[X]) ^ multiIndexAbs k =
      ∑ a ∈ Finset.range (multiIndexAbs k + 1), monomial a (((multiIndexAbs k).choose a : ℕ) : ℝ) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, ← C_mul_X_pow_eq_monomial, map_natCast, mul_comm]
  rw [hbin, map_sum, map_sum] at h
  simpa only [hΦ] using h

lemma sum_coordChoose : ∑ j ∈ Finset.Iic k, (coordChoose k j : ℝ) = 2 ^ multiIndexAbs k := by
  have h := sum_coordChoose_mul k fun _ => 1
  simp only [mul_one] at h
  rw [h, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

lemma multiIndexAbs_sub_add {k j : Fin 3 → ℕ} (h : j ≤ k) :
    multiIndexAbs (k - j) + multiIndexAbs j = multiIndexAbs k := by
  unfold multiIndexAbs
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)

/-- The two-factor coefficient of the split `k = j + (k - j)`. -/
noncomputable def pairCoeff (γ : ℕ → ℝ) (k j : Fin 3 → ℕ) : ℝ :=
  coordChoose k j * (γ (multiIndexAbs j) * γ (multiIndexAbs (k - j)) / γ (multiIndexAbs k))

lemma multiIndexFact_split {k j : Fin 3 → ℕ} (h : j ≤ k) :
    (multiIndexFact k : ℝ) = coordChoose k j * multiIndexFact j * multiIndexFact (k - j) := by
  have : multiIndexFact k = coordChoose k j * multiIndexFact j * multiIndexFact (k - j) := by
    unfold multiIndexFact coordChoose
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (Nat.choose_mul_factorial_mul_factorial (h i)).symm
  exact_mod_cast this

lemma multiIndexFact_ne_zero : (multiIndexFact k : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (k i).factorial_ne_zero)

lemma splitCoeff_three {γ : ℕ → ℝ} (hγ : ∀ n, γ n ≠ 0) {k k₁ k₂ : Fin 3 → ℕ} (h₁ : k₁ ≤ k) (h₂ : k₂ ≤ k - k₁) :
    splitCoeff γ k₁ k₂ (k - k₁ - k₂) = pairCoeff γ k k₁ * pairCoeff γ (k - k₁) k₂ := by
  have e : k₁ + k₂ + (k - k₁ - k₂) = k := by
    rw [add_assoc, add_tsub_cancel_of_le h₂, add_tsub_cancel_of_le h₁]
  unfold splitCoeff pairCoeff
  rw [e, multiIndexFact_split h₁, multiIndexFact_split h₂]
  have := multiIndexFact_ne_zero k₁
  have := multiIndexFact_ne_zero k₂
  have := multiIndexFact_ne_zero (k - k₁ - k₂)
  have := hγ (multiIndexAbs k)
  have := hγ (multiIndexAbs (k - k₁))
  field_simp

lemma splitCoeff_pair {γ : ℕ → ℝ} (h0 : γ 0 = 1) {k k₁ : Fin 3 → ℕ} (h₁ : k₁ ≤ k) :
    splitCoeff γ k₁ (k - k₁) 0 = pairCoeff γ k k₁ := by
  have e : k₁ + (k - k₁) + 0 = k := by rw [add_zero, add_tsub_cancel_of_le h₁]
  have hz : multiIndexFact 0 = 1 := by simp [multiIndexFact]
  have hz' : multiIndexAbs 0 = 0 := by simp [multiIndexAbs]
  unfold splitCoeff pairCoeff
  rw [e, multiIndexFact_split h₁, hz, hz', h0]
  have := multiIndexFact_ne_zero k₁
  have := multiIndexFact_ne_zero (k - k₁)
  field_simp
  ring

/-- If `γ_n = g^n` through the order `|k|`, the two-factor coefficients are the binomial ones. -/
lemma pairCoeff_geometric {γ : ℕ → ℝ} {g : ℝ} (hg : g ≠ 0) {k j : Fin 3 → ℕ} (hγ : ∀ n ≤ multiIndexAbs k, γ n = g ^ n)
    (hj : j ≤ k) : pairCoeff γ k j = coordChoose k j := by
  have h := multiIndexAbs_sub_add hj
  rw [pairCoeff, hγ _ (by omega), hγ _ (by omega), hγ _ le_rfl, ← pow_add, add_comm, h, div_self (pow_ne_zero _ hg),
    mul_one]

lemma sum_pairCoeff_geometric {γ : ℕ → ℝ} {g : ℝ} (hg : g ≠ 0) {k : Fin 3 → ℕ}
    (hγ : ∀ n ≤ multiIndexAbs k, γ n = g ^ n) : ∑ j ∈ Finset.Iic k, pairCoeff γ k j = 2 ^ multiIndexAbs k := by
  rw [← sum_coordChoose k]
  exact Finset.sum_congr rfl fun j hj => pairCoeff_geometric hg hγ (Finset.mem_Iic.1 hj)

/-- `∑_{0<a<m} binom(m, a)⁻¹ ≤ 1`. -/
lemma sum_inv_choose_le (m : ℕ) : ∑ a ∈ Finset.Ioo 0 m, ((m.choose a : ℝ))⁻¹ ≤ 1 := by
  rcases lt_or_ge m 3 with hm | hm
  · interval_cases m
    · simp
    · rw [show Finset.Ioo 0 1 = ∅ by decide, Finset.sum_empty]
      exact zero_le_one
    · rw [show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton, Nat.choose_one_right]
      norm_num
  have hsplit : Finset.Ioo 0 m = insert 1 (insert (m - 1) (Finset.Ico 2 (m - 1))) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Ico]
    omega
  have hmid : ∀ a ∈ Finset.Ico 2 (m - 1), ((m.choose a : ℝ))⁻¹ ≤ ((m.choose 2 : ℝ))⁻¹ := by
    have low : ∀ a, 2 ≤ a → 2 * a ≤ m → m.choose 2 ≤ m.choose a := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ a _ ih =>
        intro h
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    intro a ha
    rw [Finset.mem_Ico] at ha
    have h : m.choose 2 ≤ m.choose a := by
      rcases le_or_gt (2 * a) m with h | h
      · exact low a ha.1 h
      · rw [← Nat.choose_symm (show a ≤ m by omega)]
        exact low (m - a) (by omega) (by omega)
    exact inv_anti₀ (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (Nat.cast_le.2 h)
  have h1 : (m.choose (m - 1) : ℝ) = m := by
    rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
    Finset.sum_insert (by simp), Nat.choose_one_right, h1]
  refine (add_le_add le_rfl (add_le_add le_rfl (Finset.sum_le_sum hmid))).trans ?_
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hcard : (((Finset.Ico 2 (m - 1)).card : ℕ) : ℝ) = m - 3 := by
    rw [Nat.card_Ico, show m - 1 - 2 = m - 3 by omega, Nat.cast_sub hm, Nat.cast_ofNat]
  rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_choose_two]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < m - 1 := by linarith
    exact this.ne'
  have e : (m : ℝ)⁻¹ + ((m : ℝ)⁻¹ + (m - 3) * (m * (m - 1) / 2 : ℝ)⁻¹) = (4 * m - 8) / (m * (m - 1)) := by
    field_simp
    ring
  rw [e, div_le_one (mul_pos (by linarith) (by linarith))]
  nlinarith [sq_nonneg ((m : ℝ) - 3)]

/-- The exponent of `L` in a mixed coefficient with jumps is at most `-1`. -/
lemma jump_exponent {a b m q : ℕ} (hq : 1 ≤ q) (ha : 0 < a) (hb : 0 < b) (hab : b + a = m) (hm : q < m) :
    (a - q) + (b - q) + 1 ≤ m - q := by
  omega

lemma pairCoeff_jump_le {L ht : ℝ} (hL : 1 ≤ L) (hht : 0 < ht) {q : ℕ} (hq : 1 ≤ q) {k j : Fin 3 → ℕ} (hj : j ≤ k)
    (hm : q < multiIndexAbs k) (ha : 0 < multiIndexAbs j) (ham : multiIndexAbs j < multiIndexAbs k) :
    pairCoeff (M3.jumpDenominators L ht q) k j ≤ coordChoose k j *
      (L ^ (-10 : ℤ) * (((multiIndexAbs k).choose (multiIndexAbs j) : ℝ)⁻¹) ^ 2) := by
  have hab := multiIndexAbs_sub_add hj
  set a := multiIndexAbs j with hadef
  set b := multiIndexAbs (k - j) with hbdef
  set m := multiIndexAbs k with hmdef
  have hL0 : 0 < L := one_pos.trans_le hL
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← hadef, ← hbdef, ← hmdef]
  set f : ℕ → ℝ := fun n => (n.factorial : ℝ) ^ (if q < n then 2 else 0) with hf
  set P : ℕ → ℝ := fun n => L ^ (2 / 10 ^ 8 * (n : ℝ) + 10 * ((n - q : ℕ) : ℝ)) with hP
  have hγ : ∀ n, M3.jumpDenominators L ht q n = ht ^ n * P n * f n := fun n => rfl
  have hP0 : ∀ n, 0 < P n := fun n => Real.rpow_pos_of_pos hL0 _
  have hfm : f m = (m.factorial : ℝ) ^ 2 := by
    simp only [hf, ite_eq_left hm]
  have hfle : ∀ n, f n ≤ (n.factorial : ℝ) ^ 2 := fun n => by
    refine pow_le_pow_right₀ (Nat.one_le_cast.2 n.factorial_pos) ?_
    split_ifs <;> omega
  have hf0 : ∀ n, 0 ≤ f n := fun n => pow_nonneg (Nat.cast_nonneg _) _
  have hPle : P a * P b ≤ L ^ (-10 : ℤ) * P m := by
    have hex := jump_exponent hq ha (show 0 < b by omega) hab hm
    have hex' : ((a - q : ℕ) : ℝ) + ((b - q : ℕ) : ℝ) + 1 ≤ ((m - q : ℕ) : ℝ) := by exact_mod_cast hex
    have habr : (b : ℝ) + a = m := by exact_mod_cast hab
    simp only [hP]
    rw [← Real.rpow_intCast L (-10), ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    push_cast
    linarith
  have hchoose : ((m.choose a : ℝ))⁻¹ = (a.factorial : ℝ) * b.factorial / m.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ m by omega)
    rw [show m - a = b by omega] at h
    have h' : (m.choose a : ℝ) * a.factorial * b.factorial = m.factorial := by exact_mod_cast h
    have hc : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hm' : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    field_simp
    linear_combination -h'
  have hpow : ht ^ a * ht ^ b = ht ^ m := by rw [← pow_add, add_comm, hab]
  have hfm0 : 0 < f m := by
    rw [hfm]
    exact pow_pos (Nat.cast_pos.2 m.factorial_pos) 2
  rw [hγ, hγ, hγ, div_le_iff₀ (mul_pos (mul_pos (pow_pos hht m) (hP0 m)) hfm0), hchoose, hfm]
  have hfab : f a * f b ≤ (a.factorial : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2 :=
    mul_le_mul (hfle a) (hfle b) (hf0 b) (sq_nonneg _)
  calc ht ^ a * P a * f a * (ht ^ b * P b * f b) = ht ^ m * ((P a * P b) * (f a * f b)) := by
        rw [← hpow]
        ring
    _ ≤ ht ^ m * ((L ^ (-10 : ℤ) * P m) * ((a.factorial : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hht.le _)
        exact mul_le_mul hPle hfab (mul_nonneg (hf0 a) (hf0 b))
          (mul_nonneg (zpow_nonneg hL0.le _) (hP0 m).le)
    _ = _ := by
        have hm' : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
        field_simp

lemma sum_mixed_jump_le {L ht : ℝ} (hL : 1 ≤ L) (hht : 0 < ht) {q : ℕ} (hq : 1 ≤ q) {k : Fin 3 → ℕ}
    (hm : q < multiIndexAbs k) :
    (∑ j ∈ Finset.Iic k, if j = k ∨ j = 0 then 0 else pairCoeff (M3.jumpDenominators L ht q) k j) ≤
      L ^ (-10 : ℤ) := by
  set m := multiIndexAbs k with hmdef
  have hL10 : 0 ≤ L ^ (-10 : ℤ) := zpow_nonneg (zero_le_one.trans hL) _
  set F : ℕ → ℝ := fun a => if a ∈ Finset.Ioo 0 m then L ^ (-10 : ℤ) * ((m.choose a : ℝ)⁻¹) ^ 2 else 0 with hF
  have hF0 : ∀ a, 0 ≤ F a := fun a => by
    simp only [hF]
    split_ifs
    exacts [mul_nonneg hL10 (sq_nonneg _), le_rfl]
  have hle : (∑ j ∈ Finset.Iic k, if j = k ∨ j = 0 then 0 else pairCoeff (M3.jumpDenominators L ht q) k j) ≤
      ∑ j ∈ Finset.Iic k, (coordChoose k j : ℝ) * F (multiIndexAbs j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Iic] at hj
    split_ifs with h
    · exact mul_nonneg (Nat.cast_nonneg _) (hF0 _)
    · rw [not_or] at h
      have hab := multiIndexAbs_sub_add hj
      have ha : 0 < multiIndexAbs j := by
        refine Nat.pos_of_ne_zero fun h0 => h.2 (funext fun i => ?_)
        exact Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ _)
      have hb : multiIndexAbs (k - j) ≠ 0 := fun h0 => by
        refine h.1 (le_antisymm hj fun i => ?_)
        have := Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ _)
        rw [Pi.sub_apply] at this
        exact Nat.le_of_sub_eq_zero this
      have ham : multiIndexAbs j < m := by
        rw [← hmdef] at hab
        omega
      have e : F (multiIndexAbs j) = L ^ (-10 : ℤ) * ((m.choose (multiIndexAbs j) : ℝ)⁻¹) ^ 2 :=
        ite_eq_left (Finset.mem_Ioo.2 ⟨ha, ham⟩)
      rw [e]
      exact pairCoeff_jump_le hL hht hq hj hm ha ham
  refine hle.trans ?_
  rw [sum_coordChoose_mul k F, ← hmdef]
  have hsum : ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * F a =
      L ^ (-10 : ℤ) * ∑ a ∈ Finset.Ioo 0 m, ((m.choose a : ℝ))⁻¹ := by
    have hsub : Finset.Ioo 0 m ⊆ Finset.range (m + 1) := fun a ha => by
      rw [Finset.mem_Ioo] at ha
      rw [Finset.mem_range]
      omega
    simp only [hF, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hc : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Finset.mem_Ioo.1 ha).2.le).ne'
    field_simp
  rw [hsum]
  exact mul_le_of_le_one_right hL10 (sum_inv_choose_le m)

/-- The continuation, and the tests with jumps through the order `q_*`: both sums are bounded. -/
lemma geometric_bounds {γ : ℕ → ℝ} {g : ℝ} (hg : g ≠ 0) (h0 : γ 0 = 1) (hne : ∀ n, γ n ≠ 0) {k : Fin 3 → ℕ} {q : ℕ}
    (hk : multiIndexAbs k ≤ q) (hγ : ∀ n ≤ multiIndexAbs k, γ n = g ^ n) :
    ∑ k₁ ∈ Finset.Iic k, ∑ k₂ ∈ Finset.Iic (k - k₁), splitCoeff γ k₁ k₂ (k - k₁ - k₂) ≤ 2 ^ q * 2 ^ q ∧
      ∑ k₁ ∈ Finset.Iic k, splitCoeff γ k₁ (k - k₁) 0 ≤ 2 ^ q := by
  have htwo : ∑ j ∈ Finset.Iic k, pairCoeff γ k j ≤ 2 ^ q := by
    rw [sum_pairCoeff_geometric hg hγ]
    exact pow_le_pow_right₀ one_le_two hk
  constructor
  · have hinner : ∀ k₁ ∈ Finset.Iic k, ∑ k₂ ∈ Finset.Iic (k - k₁), splitCoeff γ k₁ k₂ (k - k₁ - k₂) ≤
        coordChoose k k₁ * 2 ^ q := by
      intro k₁ hk₁
      rw [Finset.mem_Iic] at hk₁
      have hab := multiIndexAbs_sub_add hk₁
      rw [Finset.sum_congr rfl fun k₂ hk₂ => splitCoeff_three hne hk₁ (Finset.mem_Iic.1 hk₂), ← Finset.mul_sum,
        pairCoeff_geometric hg hγ hk₁, sum_pairCoeff_geometric hg fun n hn => hγ n (by omega)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.sum_mul, sum_coordChoose]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (by positivity)
  · rw [Finset.sum_congr rfl fun k₁ hk₁ => splitCoeff_pair h0 (Finset.mem_Iic.1 hk₁)]
    exact htwo

theorem proof : QD.M3HdruleClaim.Stmt → QD.M4FamiliesClaim.Stmt → QD.M4Coefficients.Stmt := by
  intro _ _
  refine ⟨fun q => 2 ^ q * 2 ^ q + (2 ^ q + 3) * 3 + 2 ^ q + 3, fun q => by positivity, ?_⟩
  intro three two threeMixed twoMixed
  have hC : ∀ q : ℕ, (2 : ℝ) ^ q * 2 ^ q ≤ 2 ^ q * 2 ^ q + (2 ^ q + 3) * 3 + 2 ^ q + 3 ∧
      (2 : ℝ) ^ q ≤ 2 ^ q * 2 ^ q + (2 ^ q + 3) * 3 + 2 ^ q + 3 ∧
      (2 ^ q + 3) * 3 ≤ (2 : ℝ) ^ q * 2 ^ q + (2 ^ q + 3) * 3 + 2 ^ q + 3 ∧
      (3 : ℝ) ≤ 2 ^ q * 2 ^ q + (2 ^ q + 3) * 3 + 2 ^ q + 3 ∧
      (2 : ℝ) ^ q + 3 + 1 ≤ 2 ^ q * 2 ^ q + (2 ^ q + 3) * 3 + 2 ^ q + 3 ∧
      (1 : ℝ) ≤ 2 ^ q * 2 ^ q + (2 ^ q + 3) * 3 + 2 ^ q + 3 := by
    intro q
    have h1 : (0 : ℝ) < 2 ^ q := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ q * 2 ^ q := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨fun hd hhd q k hk => ?_, fun L hL ht hht qstar qmax hq k _ => ?_⟩
  · have h := geometric_bounds (γ := M3.familyDenominators hd) hhd.ne' (pow_zero hd)
      (fun n => pow_ne_zero n hhd.ne') hk fun _ _ => rfl
    exact ⟨h.1.trans (hC q).1, h.2.trans (hC q).2.1⟩
  intro γ
  have hL1 : 1 ≤ L := one_le_two.trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hγpos : ∀ n, 0 < γ n := fun n =>
    mul_pos (mul_pos (pow_pos hht n) (Real.rpow_pos_of_pos hL0 _)) (pow_pos (Nat.cast_pos.2 n.factorial_pos) _)
  have hne : ∀ n, γ n ≠ 0 := fun n => (hγpos n).ne'
  set g := ht * L ^ (2 / 10 ^ 8 : ℝ) with hgdef
  have hg : g ≠ 0 := (mul_pos hht (Real.rpow_pos_of_pos hL0 _)).ne'
  have hgeo : ∀ n ≤ qstar, γ n = g ^ n := by
    intro n hn
    change M3.jumpDenominators L ht qstar n = _
    rw [M3.jumpDenominators, Nat.sub_eq_zero_of_le hn, ite_eq_right (not_lt.2 hn), Nat.cast_zero, mul_zero, add_zero,
      pow_zero, mul_one, hgdef, mul_pow, ← Real.rpow_mul_natCast hL0.le]
  have h0 : γ 0 = 1 := by rw [hgeo 0 (Nat.zero_le _), pow_zero]
  rcases le_or_gt (multiIndexAbs k) qstar with hm | hm
  · have h := geometric_bounds hg h0 hne hm fun n hn => hgeo n (hn.trans hm)
    exact ⟨h.1.trans (hC qstar).1, h.2.trans (hC qstar).2.1, fun h' => absurd h' (not_lt.2 hm)⟩
  have hL10 : 0 ≤ L ^ (-10 : ℤ) := zpow_nonneg hL0.le _
  have hL10' : L ^ (-10 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hL1 (by norm_num)
  have hpos : ∀ k' j : Fin 3 → ℕ, 0 ≤ pairCoeff γ k' j := fun k' j =>
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (hγpos _).le (hγpos _).le) (hγpos _).le)
  -- the two end terms of a two-factor sum equal one
  have hends : ∀ k' : Fin 3 → ℕ, pairCoeff γ k' 0 = 1 ∧ pairCoeff γ k' k' = 1 := by
    intro k'
    have hz : multiIndexAbs 0 = 0 := by simp [multiIndexAbs]
    have c0 : coordChoose k' 0 = 1 := by simp [coordChoose]
    have c1 : coordChoose k' k' = 1 := by simp [coordChoose]
    constructor
    · rw [pairCoeff, c0, tsub_zero, hz, h0, one_mul, div_self (hne _), Nat.cast_one, one_mul]
    · rw [pairCoeff, c1, tsub_self, hz, h0, mul_one, div_self (hne _), Nat.cast_one, one_mul]
  -- the two-factor bounds
  have htwobig : ∀ k' : Fin 3 → ℕ, qstar < multiIndexAbs k' → ∑ j ∈ Finset.Iic k', pairCoeff γ k' j ≤ 3 := by
    intro k' hk'
    have hsplit : ∀ j ∈ Finset.Iic k', pairCoeff γ k' j ≤ (if j = k' ∨ j = 0 then 0 else pairCoeff γ k' j) +
        ((if j = 0 then 1 else 0) + (if j = k' then 1 else 0)) := by
      intro j _
      by_cases hj0 : j = 0
      · subst hj0
        rw [(hends k').1, ite_eq_left (Or.inr rfl), ite_eq_left rfl, zero_add]
        exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
      by_cases hjk : j = k'
      · subst hjk
        rw [(hends j).2, ite_eq_left (Or.inl rfl), ite_eq_right hj0, ite_eq_left rfl, zero_add, zero_add]
      rw [ite_eq_right (not_or.2 ⟨hjk, hj0⟩), ite_eq_right hj0, ite_eq_right hjk, add_zero, add_zero]
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_Iic.2 (show (0 : Fin 3 → ℕ) ≤ k' from fun _ => Nat.zero_le _)),
      ite_eq_left (Finset.mem_Iic.2 le_rfl)]
    have h := (sum_mixed_jump_le hL1 hht hq hk').trans hL10'
    change (∑ j ∈ Finset.Iic k', if j = k' ∨ j = 0 then 0 else pairCoeff γ k' j) ≤ 1 at h
    linarith
  have htwo : ∀ k' : Fin 3 → ℕ, ∑ j ∈ Finset.Iic k', pairCoeff γ k' j ≤ 2 ^ qstar + 3 := by
    intro k'
    have h2 : (0 : ℝ) ≤ 2 ^ qstar := by positivity
    rcases le_or_gt (multiIndexAbs k') qstar with h | h
    · rw [sum_pairCoeff_geometric hg fun n hn => hgeo n (hn.trans h)]
      exact (pow_le_pow_right₀ one_le_two h).trans (le_add_of_nonneg_right zero_le_three)
    · exact (htwobig k' h).trans (le_add_of_nonneg_left h2)
  have hthree : ∀ k₁ ∈ Finset.Iic k, ∀ k₂ ∈ Finset.Iic (k - k₁),
      splitCoeff γ k₁ k₂ (k - k₁ - k₂) = pairCoeff γ k k₁ * pairCoeff γ (k - k₁) k₂ := fun k₁ hk₁ k₂ hk₂ =>
    splitCoeff_three hne (Finset.mem_Iic.1 hk₁) (Finset.mem_Iic.1 hk₂)
  have htwoeq : two γ k = ∑ j ∈ Finset.Iic k, pairCoeff γ k j :=
    Finset.sum_congr rfl fun k₁ hk₁ => splitCoeff_pair h0 (Finset.mem_Iic.1 hk₁)
  have hmixeq : twoMixed γ k = ∑ j ∈ Finset.Iic k, if j = k ∨ j = 0 then 0 else pairCoeff γ k j := by
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [splitCoeff_pair h0 (Finset.mem_Iic.1 hk₁)]
  have hmix := sum_mixed_jump_le hL1 hht hq hm
  change (∑ j ∈ Finset.Iic k, if j = k ∨ j = 0 then 0 else pairCoeff γ k j) ≤ L ^ (-10 : ℤ) at hmix
  have hCq := hC qstar
  refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ hCq.2.2.1
    have h1 : three γ k ≤ ∑ k₁ ∈ Finset.Iic k, pairCoeff γ k k₁ * (2 ^ qstar + 3) := by
      refine Finset.sum_le_sum fun k₁ hk₁ => ?_
      rw [Finset.sum_congr rfl (hthree k₁ hk₁), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (htwo _) (hpos _ _)
    refine h1.trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (htwobig k hm) (by positivity)
  · rw [htwoeq]
    exact (htwobig k hm).trans hCq.2.2.2.1
  · have h1 : threeMixed γ k ≤ ∑ k₁ ∈ Finset.Iic k,
        ((if k₁ = k ∨ k₁ = 0 then 0 else pairCoeff γ k k₁) * (2 ^ qstar + 3) +
          if k₁ = 0 then L ^ (-10 : ℤ) else 0) := by
      refine Finset.sum_le_sum fun k₁ hk₁ => ?_
      by_cases hk0 : k₁ = 0
      · subst hk0
        rw [ite_eq_left (Or.inr rfl), ite_eq_left rfl, zero_mul, zero_add]
        refine le_trans (Finset.sum_le_sum fun k₂ hk₂ => ?_) hmix
        have hk₂' := hk₂
        rw [tsub_zero, Finset.mem_Iic] at hk₂'
        have e : splitCoeff γ 0 k₂ (k - 0 - k₂) = pairCoeff γ k k₂ := by
          rw [hthree 0 hk₁ k₂ hk₂, (hends k).1, one_mul, tsub_zero]
        rw [e, tsub_zero]
        by_cases h2 : k₂ = k ∨ k₂ = 0
        · have : (0 : Fin 3 → ℕ) = k ∨ k₂ = k ∨ k - k₂ = k := by
            rcases h2 with h2 | h2
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by rw [h2, tsub_zero]))
          rw [ite_eq_left this, ite_eq_left h2]
        · rw [ite_eq_right h2]
          split_ifs
          exacts [hpos _ _, le_rfl]
      by_cases hkk : k₁ = k
      · rw [ite_eq_left (Or.inl hkk), ite_eq_right hk0, zero_mul, zero_add]
        exact (Finset.sum_eq_zero fun k₂ _ => ite_eq_left (Or.inl hkk)).le
      rw [ite_eq_right (not_or.2 ⟨hkk, hk0⟩), ite_eq_right hk0, add_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (htwo (k - k₁)) (hpos k k₁))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k₂ hk₂ => ?_
      rw [hthree k₁ hk₁ k₂ hk₂]
      split_ifs
      exacts [mul_nonneg (hpos _ _) (hpos _ _), le_rfl]
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_Iic.2 (show (0 : Fin 3 → ℕ) ≤ k from fun _ => Nat.zero_le _))]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hmix (by positivity)) le_rfl) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hCq.2.2.2.2.1 hL10)
    ring
  · rw [hmixeq]
    exact hmix.trans (le_mul_of_one_le_left hL10 hCq.2.2.2.2.2)

end QD.M4Coefficients
