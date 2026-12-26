module

public import QD.Lib.M9FullCore.Loc
public import QD.Defs.M1.Walk

/-!
# Lemma 14.20: resolvents of the walk through their series in `S`

Source: ("The reference kernels agree there to every polynomial precision by their series in `S`, since
contributing walks must reach the cut for a difference to occur") and ("in its series in `S` a walk reaching the cut has
length at least `J^{80}/6`"). For `‖S‖ ≤ 1` and `|c| < |a|`, `(a - cS)⁻¹ = ∑_k c^k a^{-k-1} S^k`; the partial sum of length `L`
has range `L` and differs from the inverse by at most `(|c|/|a|)^L / (|a| - |c|)`. A polynomial in `S` of degree `< L` has the
same rows on a cube and on a subcube at the sites whose `L`-neighbourhood the two walk matrices share.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- The partial sum `∑_{k < L} c^k a^{-k-1} S^k` of the series of `(a - cS)⁻¹`. -/
noncomputable def serS (a c : ℂ) (S : Matrix Λ Λ ℂ) (L : ℕ) : Matrix Λ Λ ℂ :=
  ∑ k ∈ Finset.range L, (c ^ k / a ^ (k + 1)) • S ^ k

lemma rng_pow {S : Matrix Λ Λ ℂ} {r : ℝ} (hS : Rng id r S) (k : ℕ) : Rng id (k * r) (S ^ k) := by
  induction k with
  | zero => simpa using (Rng.one (Λ := Λ) (pos := id) le_rfl : Rng id 0 (1 : Matrix Λ Λ ℂ))
  | succ k ih =>
    rw [pow_succ]
    exact Rng.mul ih hS (by push_cast; ring_nf; exact le_rfl)

lemma rng_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix Λ Λ ℂ} {r : ℝ}
    (h : ∀ i ∈ s, Rng id r (f i)) : Rng id r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro y w h0; simp at h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma rng_serS (a c : ℂ) {S : Matrix Λ Λ ℂ} (hS : Rng id 1 S) (L : ℕ) : Rng id L (serS a c S L) := by
  refine rng_sum _ fun k hk => ?_
  refine ((rng_pow hS k).smul _).mono ?_
  have := Finset.mem_range.1 hk
  rw [mul_one]
  exact_mod_cast this.le

/-- The remainder of the series. -/
lemma norm_inv_sub_serS_le {a c : ℂ} {S : Matrix Λ Λ ℂ} (hS : ‖S‖ ≤ 1) (hca : ‖c‖ < ‖a‖) (L : ℕ) :
    IsUnit (a • (1 : Matrix Λ Λ ℂ) - c • S) ∧
      ‖(a • (1 : Matrix Λ Λ ℂ) - c • S)⁻¹ - serS a c S L‖ ≤ (‖c‖ / ‖a‖) ^ L / (‖a‖ - ‖c‖) := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hca
    exact absurd (norm_nonneg c) (not_le.2 hca)
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  set A : Matrix Λ Λ ℂ := (c / a) • S with hA
  have hAn : ‖A‖ ≤ ‖c‖ / ‖a‖ := by
    rw [hA]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_div]
    exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hna.le) hS
  have hq : ‖c‖ / ‖a‖ < 1 := (div_lt_one hna).2 hca
  obtain ⟨hU, hinv⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := (1 : ℂ)) hAn (by rw [norm_one]; exact hq)
  rw [one_smul] at hU hinv
  rw [norm_one] at hinv
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have e1 : a • (1 : Matrix Λ Λ ℂ) - c • S = Matrix.scalar Λ a * (1 - A) := by
    rw [hA, Matrix.scalar_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.smul_eq_diagonal_mul,
      smul_smul, div_mul_cancel₀ _ ha, ← Matrix.smul_one_eq_diagonal]
  have hsc : IsUnit (Matrix.scalar Λ a) := (isUnit_iff_ne_zero.2 ha).map (Matrix.scalar Λ)
  have hU' : IsUnit (a • (1 : Matrix Λ Λ ℂ) - c • S) := by
    rw [e1]
    exact hsc.mul hU
  refine ⟨hU', ?_⟩
  have e2 : serS a c S L = a⁻¹ • ∑ k ∈ Finset.range L, A ^ k := by
    rw [serS, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA, smul_pow, smul_smul, div_pow, pow_succ]
    congr 1
    field_simp
  have e3 : (1 - A) * ∑ k ∈ Finset.range L, A ^ k = 1 - A ^ L := mul_neg_geom_sum A L
  have e4 : (Matrix.scalar Λ a * (1 - A))⁻¹ = a⁻¹ • (1 - A)⁻¹ := by
    rw [Matrix.mul_inv_rev]
    have hsi : (Matrix.scalar Λ a)⁻¹ = Matrix.scalar Λ a⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    rw [hsi, Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]
  have e5 : ∑ k ∈ Finset.range L, A ^ k = (1 - A)⁻¹ * (1 - A ^ L) := by
    rw [← e3, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have e6 : (a • (1 : Matrix Λ Λ ℂ) - c • S)⁻¹ - serS a c S L = a⁻¹ • ((1 - A)⁻¹ * A ^ L) := by
    rw [e1, e4, e2, e5, ← smul_sub, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  rw [e6]
  refine (norm_smul_le _ _).trans ?_
  have hpow : ‖A ^ L‖ ≤ (‖c‖ / ‖a‖) ^ L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [pow_zero, pow_zero]
      exact norm_one_le
    · exact (norm_pow_le' A hL).trans (pow_le_pow_left₀ (norm_nonneg _) hAn L)
  have h1 : ‖(1 - A)⁻¹ * A ^ L‖ ≤ (1 - ‖c‖ / ‖a‖)⁻¹ * (‖c‖ / ‖a‖) ^ L :=
    (norm_mul_le _ _).trans (mul_le_mul hinv hpow (norm_nonneg _) (inv_nonneg.2 (by linarith)))
  rw [norm_inv]
  calc ‖a‖⁻¹ * ‖(1 - A)⁻¹ * A ^ L‖ ≤ ‖a‖⁻¹ * ((1 - ‖c‖ / ‖a‖)⁻¹ * (‖c‖ / ‖a‖) ^ L) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hna.le)
    _ = (‖c‖ / ‖a‖) ^ L / (‖a‖ - ‖c‖) := by
        have : ‖a‖ - ‖c‖ ≠ 0 := by linarith
        field_simp

/-! ### Exact agreement of polynomials in the walk -/

/-- If the rows of `S` and of the extended subcube walk agree on a ball, so do the rows of their powers on a smaller ball. -/
lemma cut_pow_sub_eq_zero (h : Λ₂ ⊆ Λ) {S : Matrix Λ Λ ℂ} {S₂ : Matrix Λ₂ Λ₂ ℂ} (hS₂ : Rng id 1 S₂) (x : Fin 3 → ℤ)
    {ρ₀ : ℝ} (hrow : cut (ball x ρ₀) * (S - ext h S₂) = 0)
    (hone : ∀ y : Λ, y.1 ∈ ball x ρ₀ → y.1 ∈ Λ₂) :
    ∀ k : ℕ, ∀ ρ : ℝ, ρ + k ≤ ρ₀ → cut (ball x ρ) * (S ^ k - ext h (S₂ ^ k)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro ρ hρ
    rw [pow_zero, pow_zero, Matrix.mul_sub, Matrix.mul_one, cut_mul_ext_one h fun y hy => hone y (ball_mono
      (by push_cast at hρ; linarith) hy), sub_self]
  | succ k ih =>
    intro ρ hρ
    rw [pow_succ', pow_succ', ext_mul]
    have h1 := norm_cut_mul_sub_le (B := S ^ k) (B' := ext h (S₂ ^ k)) (A := S) (rng_ext h hS₂) x ρ
    have h2 : ‖(cut (ball x ρ) : Matrix Λ Λ ℂ) * (S - ext h S₂)‖ = 0 := by
      have := norm_cut_mono x (show ρ ≤ ρ₀ by push_cast at hρ; linarith) (S - ext h S₂)
      rw [hrow, norm_zero] at this
      exact le_antisymm this (norm_nonneg _)
    have h3 : ‖(cut (ball x (ρ + 1)) : Matrix Λ Λ ℂ) * (S ^ k - ext h (S₂ ^ k))‖ = 0 := by
      rw [ih (ρ + 1) (by push_cast at hρ ⊢; linarith), norm_zero]
    rw [h2, h3, zero_mul, mul_zero, add_zero] at h1
    exact norm_le_zero_iff.1 h1

lemma ext_serS (h : Λ₂ ⊆ Λ) (a c : ℂ) (S₂ : Matrix Λ₂ Λ₂ ℂ) (L : ℕ) :
    ext h (serS a c S₂ L) = ∑ k ∈ Finset.range L, (c ^ k / a ^ (k + 1)) • ext h (S₂ ^ k) := by
  rw [serS]
  induction L with
  | zero => simp [ext_zero]
  | succ L ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ext_add, ih, ext_smul]

/-- The partial sums of the series agree on a ball. -/
lemma cut_serS_sub_eq_zero (h : Λ₂ ⊆ Λ) {S : Matrix Λ Λ ℂ} {S₂ : Matrix Λ₂ Λ₂ ℂ} (hS₂ : Rng id 1 S₂) (x : Fin 3 → ℤ)
    {ρ₀ : ℝ} (hrow : cut (ball x ρ₀) * (S - ext h S₂) = 0) (hone : ∀ y : Λ, y.1 ∈ ball x ρ₀ → y.1 ∈ Λ₂)
    (a c : ℂ) (L : ℕ) {ρ : ℝ} (hρ : ρ + L ≤ ρ₀) :
    cut (ball x ρ) * (serS a c S L - ext h (serS a c S₂ L)) = 0 := by
  have hext := ext_serS h a c S₂ L
  rw [hext, serS, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← smul_sub, Matrix.mul_smul, cut_pow_sub_eq_zero h hS₂ x hrow hone k ρ ?_, smul_zero]
  have := Finset.mem_range.1 hk
  have : (k : ℝ) ≤ L := by exact_mod_cast this.le
  linarith

/-- **Locality of the resolvent of the walk**: the rows on a ball of `(a - cS)⁻¹` on the cube and on the subcube differ by twice
the remainder of the series. -/
lemma norm_cut_res_sub_le (h : Λ₂ ⊆ Λ) {S : Matrix Λ Λ ℂ} {S₂ : Matrix Λ₂ Λ₂ ℂ} (hS : ‖S‖ ≤ 1) (hS₂n : ‖S₂‖ ≤ 1)
    (hS₂ : Rng id 1 S₂) (x : Fin 3 → ℤ) {ρ₀ : ℝ} (hrow : cut (ball x ρ₀) * (S - ext h S₂) = 0)
    (hone : ∀ y : Λ, y.1 ∈ ball x ρ₀ → y.1 ∈ Λ₂) {a c : ℂ} (hca : ‖c‖ < ‖a‖) (L : ℕ) {ρ : ℝ} (hρ : ρ + L ≤ ρ₀) :
    ‖cut (ball x ρ) * ((a • (1 : Matrix Λ Λ ℂ) - c • S)⁻¹ - ext h ((a • (1 : Matrix Λ₂ Λ₂ ℂ) - c • S₂)⁻¹))‖ ≤
      2 * ((‖c‖ / ‖a‖) ^ L / (‖a‖ - ‖c‖)) := by
  have e : cut (ball x ρ) * ((a • (1 : Matrix Λ Λ ℂ) - c • S)⁻¹ - ext h ((a • (1 : Matrix Λ₂ Λ₂ ℂ) - c • S₂)⁻¹)) =
      cut (ball x ρ) * ((a • (1 : Matrix Λ Λ ℂ) - c • S)⁻¹ - serS a c S L) +
        cut (ball x ρ) * (serS a c S L - ext h (serS a c S₂ L)) +
        cut (ball x ρ) * ext h (serS a c S₂ L - (a • (1 : Matrix Λ₂ Λ₂ ℂ) - c • S₂)⁻¹) := by
    rw [ext_sub]
    noncomm_ring
  rw [e, cut_serS_sub_eq_zero h hS₂ x hrow hone a c L hρ, add_zero]
  refine (norm_add_le _ _).trans ?_
  have h1 := (norm_cut_mul_le (ball x ρ) _).trans (norm_inv_sub_serS_le (a := a) hS hca L).2
  have h2 : ‖(cut (ball x ρ) : Matrix Λ Λ ℂ) * ext h (serS a c S₂ L - (a • (1 : Matrix Λ₂ Λ₂ ℂ) - c • S₂)⁻¹)‖ ≤
      (‖c‖ / ‖a‖) ^ L / (‖a‖ - ‖c‖) := by
    refine (norm_cut_mul_le _ _).trans ((norm_ext_le h _).trans ?_)
    rw [← norm_neg, neg_sub]
    exact (norm_inv_sub_serS_le (a := a) hS₂n hca L).2
  linarith

end QD.Lib.M9FullCore
