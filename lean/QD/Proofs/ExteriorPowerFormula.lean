module

public import QD.Statements.Background.ExteriorPowerFormula
public import QD.Proofs.ExteriorPowerFormula.Minors

/-!
# Proof of `QD.ExteriorPowerFormula.Stmt` from Cauchy–Binet

With `σ_k(Z) = ∏_{j<k} s_j(Z)` and `gramSum X = ∑_f |det X_{f,·}|² = k! det(Xᴴ X)` (Cauchy–Binet):
* Horn: for the leading eigenvectors `V` of `(AB)ᴴ(AB)`, `k! σ_k(AB)² = gramSum (A (B V)) ≤ σ_k(A)² σ_k(B)² gramSum V`, and
  `gramSum V = k!`;
* isometries: `(k! |det(Uᴴ (Z V))|)² ≤ gramSum U · gramSum (Z V) ≤ k! · σ_k(Z)² k!` (Cauchy–Schwarz);
* minors: `∑_{f,g} |det Z_{f,g}|² = k! ∑_f ∏_i λ_{f i}(Zᴴ Z) ≥ (k!)² σ_k(Z)²`;
* `ς`: `ς(Z) = ∏_{j < card} max(1, s_j)`, cut at the first `s_j < 1`.
-/

public section

open scoped Matrix

namespace QD.ExteriorPowerFormula

/-- **The exterior power formula and its consequences**, from Cauchy–Binet. -/
theorem proof : QD.CauchyBinet.Stmt → QD.ExteriorPowerFormula.Stmt := by
  intro hCB l m n _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A B
    change svProd (A * B) k ≤ svProd A k * svProd B k
    rcases le_or_gt k (Fintype.card n) with hk | hk
    · obtain ⟨V, hV, hAB⟩ := exists_isometry_gramSum_eq hCB (A * B) hk
      have hf : (0 : ℝ) < k.factorial := by positivity
      have h1 : gramSum (A * B * V) ≤ svProd A k ^ 2 * (svProd B k ^ 2 * k.factorial) := by
        rw [Matrix.mul_assoc]
        refine (gramSum_mul_le hCB A (B * V)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        rw [← gramSum_of_isometry hCB hV]
        exact gramSum_mul_le hCB B V
      rw [hAB] at h1
      have h2 : (k.factorial : ℝ) * svProd (A * B) k ^ 2 ≤ k.factorial * (svProd A k * svProd B k) ^ 2 :=
        h1.trans_eq (by ring)
      exact (pow_le_pow_iff_left₀ (svProd_nonneg _ _)
        (mul_nonneg (svProd_nonneg _ _) (svProd_nonneg _ _)) two_ne_zero).1 (le_of_mul_le_mul_left h2 hf)
    · rw [svProd_eq_zero (A * B) hk]
      exact mul_nonneg (svProd_nonneg _ _) (svProd_nonneg _ _)
  · intro k Z U V hU hV
    change ‖(Uᴴ * Z * V).det‖ ≤ svProd Z k
    have hf : (0 : ℝ) < k.factorial := by positivity
    have h1 := sq_factorial_mul_norm_det_le hCB U (Z * V)
    rw [gramSum_of_isometry hCB hU] at h1
    have h2 := gramSum_mul_le hCB Z V
    rw [gramSum_of_isometry hCB hV] at h2
    rw [Matrix.mul_assoc]
    have h3 : (k.factorial : ℝ) * (k.factorial * ‖(Uᴴ * (Z * V)).det‖ ^ 2) ≤
        k.factorial * (k.factorial * svProd Z k ^ 2) :=
      calc (k.factorial : ℝ) * (k.factorial * ‖(Uᴴ * (Z * V)).det‖ ^ 2)
          = ((k.factorial : ℝ) * ‖(Uᴴ * (Z * V)).det‖) ^ 2 := by ring
        _ ≤ k.factorial * gramSum (Z * V) := h1
        _ ≤ k.factorial * (svProd Z k ^ 2 * k.factorial) := mul_le_mul_of_nonneg_left h2 hf.le
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (svProd_nonneg _ _) two_ne_zero).1
      (le_of_mul_le_mul_left (le_of_mul_le_mul_left h3 hf) hf)
  · intro k Z
    change ((k.factorial : ℝ) * svProd Z k) ^ 2 ≤ ∑ f : Fin k ↪ m, ∑ g : Fin k ↪ n, ‖(Z.submatrix f g).det‖ ^ 2
    rw [sum_sum_norm_det_sq hCB]
    rcases le_or_gt k (Fintype.card n) with hk | hk
    · calc ((k.factorial : ℝ) * svProd Z k) ^ 2 = k.factorial * (k.factorial * svProd Z k ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_mul_le_sum_prod_eig Z hk) (by positivity)
    · rw [svProd_eq_zero Z hk, mul_zero, sq, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => Finset.prod_nonneg fun i _ => eig_nonneg Z _)
  · intro Z
    rw [varsigma_eq]
    have hnn := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Z)
    have hzero : ∀ j, Fintype.card n ≤ j → (Matrix.toEuclideanLin Z).singularValues j = 0 := fun j hj =>
      LinearMap.singularValues_of_finrank_le _ (by rw [finrank_euclideanSpace]; exact hj)
    constructor
    · intro k
      rcases le_or_gt k (Fintype.card n) with hk | hk
      · rw [← Finset.prod_range_mul_prod_Ico _ hk]
        calc ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j
            ≤ ∏ j ∈ Finset.range k, max 1 ((Matrix.toEuclideanLin Z).singularValues j) :=
              Finset.prod_le_prod₀ (fun j _ => hnn j) (fun j _ => le_max_right _ _)
          _ ≤ _ := le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => zero_le_one.trans (le_max_left _ _))
              (Finset.one_le_prod₀ fun j _ => le_max_left _ _)
      · rw [show (∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j) = svProd Z k from rfl,
          svProd_eq_zero Z hk]
        exact Finset.prod_nonneg fun j _ => zero_le_one.trans (le_max_left _ _)
    · classical
      have hex : ∃ j, (Matrix.toEuclideanLin Z).singularValues j < 1 :=
        ⟨Fintype.card n, by rw [hzero _ le_rfl]; exact zero_lt_one⟩
      refine ⟨Nat.find hex, ?_⟩
      have hkN : Nat.find hex ≤ Fintype.card n := Nat.find_min' hex (by rw [hzero _ le_rfl]; exact zero_lt_one)
      rw [← Finset.prod_range_mul_prod_Ico _ hkN]
      have hA : ∏ j ∈ Finset.range (Nat.find hex), max 1 ((Matrix.toEuclideanLin Z).singularValues j) =
          ∏ j ∈ Finset.range (Nat.find hex), (Matrix.toEuclideanLin Z).singularValues j :=
        Finset.prod_congr rfl fun j hj => max_eq_right (not_lt.1 (Nat.find_min hex (Finset.mem_range.1 hj)))
      have hB : ∏ j ∈ Finset.Ico (Nat.find hex) (Fintype.card n),
          max 1 ((Matrix.toEuclideanLin Z).singularValues j) = 1 :=
        Finset.prod_eq_one fun j hj => max_eq_left
          (((Matrix.toEuclideanLin Z).singularValues_antitone (Finset.mem_Ico.1 hj).1).trans (Nat.find_spec hex).le)
      rw [hA, hB, mul_one]

end QD.ExteriorPowerFormula
