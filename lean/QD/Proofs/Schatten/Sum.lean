module

public import QD.Proofs.Schatten.Splits
public import QD.Lib.OrbitalNorms

/-!
# Summing the splits (Step 3)

The bounds of the splits are summed with the coefficients `c(k₁, k₂, k₃)` (proof of Lemma 8.18): the leading pure split, the
splits
whose bound is small, and the mixed splits whose coefficients are small.
-/

@[expose] public section

namespace QD.Schatten

/-- The sum of the coefficients of the splits. -/
noncomputable def threeS (γ : ℕ → ℝ) (k : Fin 3 → ℕ) : ℝ :=
  ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2)

/-- A split is pure if one of its parts is `k`. -/
def IsPure (k : Fin 3 → ℕ) (x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) : Prop :=
  x.1 = k ∨ x.2 = k ∨ k - x.1 - x.2 = k

instance (k : Fin 3 → ℕ) (x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) : Decidable (IsPure k x) := by
  unfold IsPure
  infer_instance

/-- The sum of the coefficients of the mixed splits. -/
noncomputable def threeM (γ : ℕ → ℝ) (k : Fin 3 → ℕ) : ℝ :=
  ∑ x ∈ splits k, if IsPure k x then 0 else splitCoeff γ x.1 x.2 (k - x.1 - x.2)

lemma threeS_eq (γ : ℕ → ℝ) (k : Fin 3 → ℕ) :
    threeS γ k = ∑ k₁ ∈ Finset.Iic k, ∑ k₂ ∈ Finset.Iic (k - k₁), splitCoeff γ k₁ k₂ (k - k₁ - k₂) := by
  rw [threeS, splits, Finset.sum_sigma]

lemma threeM_eq (γ : ℕ → ℝ) (k : Fin 3 → ℕ) :
    threeM γ k = ∑ k₁ ∈ Finset.Iic k, ∑ k₂ ∈ Finset.Iic (k - k₁),
      if k₁ = k ∨ k₂ = k ∨ k - k₁ - k₂ = k then 0 else splitCoeff γ k₁ k₂ (k - k₁ - k₂) := by
  rw [threeM, splits, Finset.sum_sigma]
  rfl

/-- **Summing pointwise bounds.** -/
lemma sum_split_le {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (k : Fin 3 → ℕ) (e : (Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) → ℝ)
    {δ K : ℝ} (he : ∀ x ∈ splits k, e x ≤ δ + if IsPure k x then 0 else K) :
    ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * e x ≤ δ * threeS γ k + K * threeM γ k := by
  rw [threeS, threeM, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hc := QD.Lib.splitCoeff_nonneg hγ x.1 x.2 (k - x.1 - x.2)
  refine (mul_le_mul_of_nonneg_left (he x hx) hc).trans (le_of_eq ?_)
  split_ifs <;> ring

/-- **Summing with a leading split.** -/
lemma sum_split_le_lead {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (k : Fin 3 → ℕ) (e : (Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) → ℝ)
    (x₀ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) (hx₀ : x₀ ∈ splits k) (hc₀ : splitCoeff γ x₀.1 x₀.2 (k - x₀.1 - x₀.2) = 1)
    {ℓ δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hℓ : e x₀ ≤ ℓ)
    (he : ∀ x ∈ splits k, x ≠ x₀ → e x ≤ δ + if IsPure k x then 0 else K) :
    ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * e x ≤ ℓ + (δ * threeS γ k + K * threeM γ k) := by
  rw [threeS, threeM, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hl : ℓ = ∑ x ∈ splits k, if x = x₀ then ℓ else 0 := by
    rw [Finset.sum_ite_eq' (splits k) x₀ (fun _ => ℓ), ite_eq_left hx₀]
  rw [hl, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hc := QD.Lib.splitCoeff_nonneg hγ x.1 x.2 (k - x.1 - x.2)
  by_cases hxx : x = x₀
  · subst hxx
    rw [hc₀, one_mul, ite_eq_left rfl]
    have : 0 ≤ δ * 1 + K * (if IsPure k x then 0 else 1) := by split_ifs <;> positivity
    split_ifs <;> linarith
  · rw [ite_eq_right hxx, zero_add]
    refine (mul_le_mul_of_nonneg_left (he x hx hxx) hc).trans (le_of_eq ?_)
    split_ifs <;> ring

/-! ### Multi-indices -/

lemma mia_le {j k : Fin 3 → ℕ} (h : j ≤ k) : multiIndexAbs j ≤ multiIndexAbs k :=
  Finset.sum_le_sum fun i _ => h i

lemma mia_lt {j k : Fin 3 → ℕ} (h : j ≤ k) (hne : j ≠ k) : multiIndexAbs j < multiIndexAbs k := by
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  exact Finset.sum_lt_sum (fun i _ => h i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hi⟩

lemma mia_eq_zero {j : Fin 3 → ℕ} : multiIndexAbs j = 0 ↔ j = 0 := by
  unfold multiIndexAbs
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact h i (Finset.mem_univ _)
  · intro h i _
    rw [h]
    rfl

lemma multiIndexFact_zero : multiIndexFact 0 = 1 := by
  simp [multiIndexFact]

lemma splitCoeff_lead {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : γ 0 = 1) (k : Fin 3 → ℕ) :
    splitCoeff γ k 0 0 = 1 := by
  have h0 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := mia_eq_zero.2 rfl
  unfold splitCoeff
  rw [add_zero, add_zero, multiIndexFact_zero, h0, hγ0]
  have := (hγ (multiIndexAbs k)).ne'
  have := (Nat.cast_pos.2 (QD.Lib.multiIndexFact_pos k)).ne' (α := ℝ)
  field_simp
  push_cast
  ring

lemma splitCoeff_lead' {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : γ 0 = 1) (k : Fin 3 → ℕ) :
    splitCoeff γ 0 0 k = 1 := by
  have h0 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := mia_eq_zero.2 rfl
  unfold splitCoeff
  rw [zero_add, zero_add, multiIndexFact_zero, h0, hγ0]
  have := (hγ (multiIndexAbs k)).ne'
  have := (Nat.cast_pos.2 (QD.Lib.multiIndexFact_pos k)).ne' (α := ℝ)
  field_simp
  push_cast
  ring

lemma splits_parts {k : Fin 3 → ℕ} {x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ} (hx : x ∈ splits k) :
    x.1 + x.2 + (k - x.1 - x.2) = k := by
  obtain ⟨h1, h2⟩ := mem_splits.1 hx
  rw [add_assoc, add_tsub_cancel_of_le h2, add_tsub_cancel_of_le h1]

lemma splits_le {k : Fin 3 → ℕ} {x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ} (hx : x ∈ splits k) :
    x.1 ≤ k ∧ x.2 ≤ k ∧ k - x.1 - x.2 ≤ k := by
  obtain ⟨h1, h2⟩ := mem_splits.1 hx
  exact ⟨h1, h2.trans tsub_le_self, tsub_le_self.trans tsub_le_self⟩

end QD.Schatten
