module

public import QD.Lib.BlockTools
public import QD.Lib.Split

/-!
# Lemma 8.19: the splits of a displacement, and Minkowski's inequality with a bound for each split

Source: proof of Lemma 8.19 ((8.30)).
-/

public section

open scoped Matrix

namespace QD.Column

/-- Minkowski's inequality in the form used for the splits: a bound `λ_t` in amplitude for each term. -/
lemma sum_norm_sum_le_sq {β κ : Type*} [Fintype κ] (s : Finset β) (c lam : β → ℝ) (hc : ∀ t ∈ s, 0 ≤ c t)
    (hlam : ∀ t ∈ s, 0 < lam t) (T : β → κ → ℂ) (hT : ∀ t ∈ s, ∑ i, ‖T t i‖ ^ 2 ≤ lam t ^ 2) :
    ∑ i, ‖∑ t ∈ s, (c t : ℂ) * T t i‖ ^ 2 ≤ (∑ t ∈ s, c t * lam t) ^ 2 := by
  have h := QD.Lib.sum_norm_sum_sq_le s (fun t => c t * lam t) (fun t ht => mul_nonneg (hc t ht) (hlam t ht).le)
    (fun t i => ((lam t)⁻¹ : ℂ) * T t i) (fun _ => 1) (fun t ht => by
      have e : ∑ i, ‖((lam t)⁻¹ : ℂ) * T t i‖ ^ 2 = (lam t ^ 2)⁻¹ * ∑ i, ‖T t i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hlam t ht).le, mul_pow, inv_pow]
      rw [e, inv_mul_le_iff₀ (pow_pos (hlam t ht) 2), mul_one]
      exact hT t ht)
  have e : ∀ i, ∑ t ∈ s, ((c t * lam t : ℝ) : ℂ) * (((lam t)⁻¹ : ℂ) * T t i) = ∑ t ∈ s, (c t : ℂ) * T t i := by
    intro i
    refine Finset.sum_congr rfl fun t ht => ?_
    have : (lam t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam t ht).ne'
    push_cast
    field_simp
  simp only [e, mul_one] at h
  rwa [← sq] at h

/-- The product rule (6.13) for the displacement monomials divided by their denominators. -/
lemma monomial_split {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin 3 → ℕ) (a b c : Fin 3 → ℤ) :
    (displacementMonomial k (a + b + c) : ℝ) / γ (multiIndexAbs k) =
      ∑ t ∈ (Finset.Iic k).sigma fun j => Finset.Iic (k - j),
        splitCoeff γ t.1 t.2 (k - t.1 - t.2) *
          (((displacementMonomial t.1 a : ℝ) / γ (multiIndexAbs t.1)) *
            ((displacementMonomial t.2 b : ℝ) / γ (multiIndexAbs t.2)) *
            ((displacementMonomial (k - t.1 - t.2) c : ℝ) / γ (multiIndexAbs (k - t.1 - t.2)))) := by
  rw [Finset.sum_sigma, add_assoc, QD.Lib.displacementMonomial_add]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j₁ h₁ => ?_
  rw [QD.Lib.displacementMonomial_add]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j₂ h₂ => ?_
  rw [QD.Lib.splitCoeff_eq (Finset.mem_Iic.1 h₁) (Finset.mem_Iic.1 h₂)]
  have := (hγ (multiIndexAbs j₁)).ne'
  have := (hγ (multiIndexAbs j₂)).ne'
  have := (hγ (multiIndexAbs (k - j₁ - j₂))).ne'
  field_simp

lemma multiIndexAbs_split {k j₁ j₂ : Fin 3 → ℕ} (h₁ : j₁ ≤ k) (h₂ : j₂ ≤ k - j₁) :
    multiIndexAbs j₁ + multiIndexAbs j₂ + multiIndexAbs (k - j₁ - j₂) = multiIndexAbs k := by
  unfold multiIndexAbs
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : j₁ i ≤ k i := h₁ i
  have b : j₂ i ≤ k i - j₁ i := h₂ i
  simp only [Pi.sub_apply]
  omega

/-- When the denominators are the powers of one number through the order `|k|`, the coefficients are the multinomial ones,
and they sum to `3^{|k|}`. -/
lemma sum_splitCoeff_pow {γ : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (k : Fin 3 → ℕ) (hγ : ∀ j ≤ multiIndexAbs k, γ j = r ^ j) :
    (∑ t ∈ (Finset.Iic k).sigma fun j => Finset.Iic (k - j), splitCoeff γ t.1 t.2 (k - t.1 - t.2)) =
      3 ^ multiIndexAbs k := by
  have h := monomial_split (γ := fun _ => 1) (fun _ => one_pos) k (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have h1 : ∀ j : Fin 3 → ℕ, displacementMonomial j (fun _ => 1) = 1 := fun j => by simp [displacementMonomial]
  have h3 : displacementMonomial k ((fun _ => 1) + (fun _ => 1) + fun _ => 1) = 3 ^ multiIndexAbs k := by
    simp only [displacementMonomial, multiIndexAbs, Pi.add_apply, ← Finset.prod_pow_eq_pow_sum]
    norm_num
  simp only [h1, h3, Int.cast_one, div_one, mul_one] at h
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_sigma, Finset.mem_Iic, Finset.mem_Iic] at ht
  have e := multiIndexAbs_split ht.1 ht.2
  have ek : t.1 + t.2 + (k - t.1 - t.2) = k := by
    rw [add_assoc, add_tsub_cancel_of_le ht.2, add_tsub_cancel_of_le ht.1]
  unfold splitCoeff
  rw [ek, hγ _ (by omega), hγ _ (by omega), hγ _ (by omega), hγ _ le_rfl, ← pow_add, ← pow_add, e,
    div_self (pow_pos hr _).ne']
  norm_num

end QD.Column
