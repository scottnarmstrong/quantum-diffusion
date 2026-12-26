module

public import QD.Proofs.Inputchange.Single
public import QD.Lib.PairBounds

/-!
# Proposition 12.3: the pairs (the operator norms without displacements)

For two parameters with old solutions `g₁, g₂` and moved solutions `g₁', g₂'` (`Moved`: `‖gᵢ' - gᵢ‖_∞ ≤ J^{42}‖V‖`,
`‖Gᵢ' - Gᵢ‖ ≤ J^{50}‖V‖`, `‖Gᵢ‖, ‖Gᵢ'‖ ≤ 2J³`):
* `Moved.twoRes_sub_le`, `Moved.twoRes_adj_sub_le`: `‖𝒳(G₁', G₂'^{(*)}) - 𝒳(G₁, G₂^{(*)})‖ ≤ 4J^{53}‖V‖` (`𝒳` is bilinear,
  `‖𝒳(A, B)‖ ≤ ‖A‖‖B‖`);
* `Moved.distSame_le`: the distance for equal signs;
* `Moved.diag_traceGap_le`: `‖diag(v' - v)𝒬‖ ≤ J^{42}‖V‖`, the first term of `distOpp`;
* `norm_transformT_sub_le`: at `Δ = 0`, `‖T - T'‖ ≤ ‖v - v'‖_∞ / Re v_*` (the term `‖[T]‖` of `realDataDiff`).
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖𝒳(a, b) - 𝒳(a', b')‖ ≤ ‖a - a'‖‖b‖ + ‖a'‖‖b - b'‖`. -/
lemma norm_twoRes_sub_le' (hM : 0 < M) (a a' b b' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖twoRes a b - twoRes a' b'‖ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  rw [QD.Lib.Approx.twoRes_sub_tel]
  exact (norm_add_le _ _).trans (add_le_add (QD.Lib.Approx.norm_twoRes_le_mul hM _ _)
    (QD.Lib.Approx.norm_twoRes_le_mul hM _ _))

lemma bilin_le {a b a' b' N ε : ℝ} (ha : a ≤ ε) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ ε) (h0b : 0 ≤ b)
    (h0b' : 0 ≤ b') (hN : 0 ≤ N) (hε : 0 ≤ ε) : a * b + a' * b' ≤ 2 * (ε * N) := by
  have h1 : a * b ≤ ε * N := mul_le_mul ha hb h0b hε
  have h2 : a' * b' ≤ N * ε := mul_le_mul ha' hb' h0b' hN
  linarith [mul_comm N ε]

/-- The change of the two-resolvent matrix of a pair. -/
lemma Moved.twoRes_sub_le (hM : 0 < M) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ}
    {z₁ z₂ : ℂ} {g₁ g₂ g₁' g₂' : Λ → ℂ} (hS : WalkFacts S) (hJ : 1 ≤ J) (ho₁ : Old H S J z₁ g₁)
    (hm₁ : Moved H V S J z₁ g₁ g₁') (hm₂ : Moved H V S J z₂ g₂ g₂') :
    ‖twoRes (shiftedResolvent (H + V) S (timeOf J) z₁ g₁') (shiftedResolvent (H + V) S (timeOf J) z₂ g₂') -
        twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)‖ ≤
      4 * J ^ 53 * ‖V‖ := by
  refine (norm_twoRes_sub_le' hM _ _ _ _).trans ?_
  have h := bilin_le hm₁.res (hm₂.old.norm_res_le hS hJ) (ho₁.norm_res_le hS hJ) hm₂.res (norm_nonneg _)
    (norm_nonneg _) (by positivity) (by positivity)
  have e : 2 * (J ^ 50 * ‖V‖ * (2 * J ^ 3)) = 4 * J ^ 53 * ‖V‖ := by ring
  linarith

/-- The change of the two-resolvent matrix of a pair with the adjoint second factor. -/
lemma Moved.twoRes_adj_sub_le (hM : 0 < M) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ}
    {z₁ z₂ : ℂ} {g₁ g₂ g₁' g₂' : Λ → ℂ} (hS : WalkFacts S) (hJ : 1 ≤ J) (ho₁ : Old H S J z₁ g₁)
    (hm₁ : Moved H V S J z₁ g₁ g₁') (hm₂ : Moved H V S J z₂ g₂ g₂') :
    ‖twoRes (shiftedResolvent (H + V) S (timeOf J) z₁ g₁') (shiftedResolvent (H + V) S (timeOf J) z₂ g₂')ᴴ -
        twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ‖ ≤
      4 * J ^ 53 * ‖V‖ := by
  refine (norm_twoRes_sub_le' hM _ _ _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  have h := bilin_le hm₁.res (hm₂.old.norm_res_le hS hJ) (ho₁.norm_res_le hS hJ) hm₂.res (norm_nonneg _)
    (norm_nonneg _) (by positivity) (by positivity)
  have e : 2 * (J ^ 50 * ‖V‖ * (2 * J ^ 3)) = 4 * J ^ 53 * ‖V‖ := by ring
  linarith

/-- `(τ + η) · 4J^{53}ε ≤ J^{-100}` for `τ = J^{-2}`, `η ≤ 1`, `εJ^N ≤ 1`, `N ≥ 154`. -/
lemma pair_small {J η ε : ℝ} (hJ : 4000 ≤ J) (hη : η ≤ 1) (hε0 : 0 ≤ ε) {N : ℕ} (hε : ε * J ^ N ≤ 1)
    (hN : 154 ≤ N) : (tauOf J + η) * (4 * J ^ 53 * ε) ≤ J ^ (-100 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hτ : tauOf J ≤ 1 := by
    rw [tauOf_eq hJ0]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h1 : (tauOf J + η) * (4 * J ^ 53 * ε) ≤ 2 * (4 * J ^ 53 * ε) :=
    mul_le_mul_of_nonneg_right (show tauOf J + η ≤ 2 by linarith) (by positivity : (0 : ℝ) ≤ 4 * J ^ 53 * ε)
  have h2 : 8 * J ^ 53 ≤ J ^ 54 := by
    rw [pow_succ]
    nlinarith [pow_pos hJ0 53]
  have h3 : J ^ 54 * ε ≤ J ^ (-100 : ℝ) := small_of (by linarith) hε0 hε (by omega)
  nlinarith

/-- **The distance for equal signs** changes by at most `J^{-100}`. -/
theorem Moved.distSame_le (hM : 0 < M) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J η : ℝ}
    {z₁ z₂ : ℂ} {g₁ g₂ g₁' g₂' : Λ → ℂ} (hS : WalkFacts S) (hJ : 4000 ≤ J) (ho₁ : Old H S J z₁ g₁)
    (hm₁ : Moved H V S J z₁ g₁ g₁') (hm₂ : Moved H V S J z₂ g₂ g₂') (hη0 : 0 ≤ η) (hη : η ≤ 1) {N : ℕ}
    (hε : ‖V‖ * J ^ N ≤ 1) (hN : 154 ≤ N) :
    distSame (tauOf J) η
        (twoRes (shiftedResolvent (H + V) S (timeOf J) z₁ g₁') (shiftedResolvent (H + V) S (timeOf J) z₂ g₂'))
        (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)) ≤
      J ^ (-100 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hτ : 0 ≤ tauOf J + η := add_nonneg (tauOf_pos hJ0).le hη0
  exact (mul_le_mul_of_nonneg_left (hm₁.twoRes_sub_le hM hS (by linarith) ho₁ hm₂) hτ).trans
    (pair_small hJ hη (norm_nonneg _) hε hN)

/-- `‖diag(f)𝒬‖ ≤ ‖f‖_∞` for the grid average. -/
lemma norm_diag_cellAverage_le (𝒢 : Finpartition Λ) (f : Λ → ℂ) :
    ‖Matrix.diagonal f * cellAverage 𝒢‖ ≤ ‖f‖ := by
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.l2_opNorm_diagonal]
  exact mul_le_of_le_one_right (norm_nonneg _) (QD.Lib.PairBounds.norm_cellAverage_le 𝒢)

/-- The change of `v = (g₁ - ḡ₂)/(2i)` is at most the larger change of the two trace fields. -/
lemma norm_traceGap_sub_le {g₁ g₂ g₁' g₂' : Λ → ℂ} {δ : ℝ} (h₁ : ‖g₁' - g₁‖ ≤ δ) (h₂ : ‖g₂' - g₂‖ ≤ δ) :
    ‖(fun x => traceGap g₁' (fun y => conj (g₂' y)) x - traceGap g₁ (fun y => conj (g₂ y)) x)‖ ≤ δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h₁
  refine (pi_norm_le_iff_of_nonneg hδ).2 fun x => ?_
  have e : traceGap g₁' (fun y => conj (g₂' y)) x - traceGap g₁ (fun y => conj (g₂ y)) x =
      ((g₁' - g₁) x - conj ((g₂' - g₂) x)) / (2 * Complex.I) := by
    simp only [traceGap, Pi.sub_apply, map_sub]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  have h1 := (norm_le_pi_norm (g₁' - g₁) x).trans h₁
  have h2 := (norm_le_pi_norm (g₂' - g₂) x).trans h₂
  have h3 : ‖(g₁' - g₁) x - conj ((g₂' - g₂) x)‖ ≤ 2 * δ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  rw [div_le_iff₀ two_pos]
  linarith

/-- **The first term of `distOpp`**: `‖diag(v' - v)𝒬‖ ≤ J^{42}‖V‖`. -/
theorem Moved.diag_traceGap_le {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ}
    {z₁ z₂ : ℂ} {g₁ g₂ g₁' g₂' : Λ → ℂ} (hm₁ : Moved H V S J z₁ g₁ g₁') (hm₂ : Moved H V S J z₂ g₂ g₂')
    (𝒢 : Finpartition Λ) :
    matOpNorm (Matrix.diagonal (fun x => traceGap g₁' (fun y => conj (g₂' y)) x -
        traceGap g₁ (fun y => conj (g₂ y)) x) * cellAverage 𝒢) ≤ J ^ 42 * ‖V‖ :=
  (norm_diag_cellAverage_le 𝒢 _).trans (norm_traceGap_sub_le hm₁.near hm₂.near)

/-- **The change of the transform at `Δ = 0`**: `‖T - T'‖ ≤ ‖v - v'‖_∞ / c` when `Re v_* ≥ c > 0`. -/
theorem norm_transformT_sub_le (𝒢 : Finpartition Λ) {τ c : ℝ} (hτ : 0 < τ) {vS : ℂ} (hc : 0 < c) (hv : c ≤ vS.re)
    (v v' : Λ → ℂ) :
    matOpNorm (transformT (cellAverage 𝒢) τ 0 vS v - transformT (cellAverage 𝒢) τ 0 vS v') ≤ ‖v - v'‖ / c := by
  have hvS : vS ≠ 0 := fun h => by rw [h, Complex.zero_re] at hv; linarith
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have e : transformT (cellAverage 𝒢) τ 0 vS v - transformT (cellAverage 𝒢) τ 0 vS v' =
      vS⁻¹ • (Matrix.diagonal (v - v') * cellAverage 𝒢) := by
    have hk : (τ : ℂ) / (0 + τ * vS) = vS⁻¹ := by
      rw [zero_add]
      field_simp
    simp only [transformT, hk, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul]
    congr 2
    ext x y
    by_cases h : x = y
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [e]
  change ‖vS⁻¹ • (Matrix.diagonal (v - v') * cellAverage 𝒢)‖ ≤ _
  rw [norm_smul, norm_inv, div_eq_inv_mul]
  have hc' : c ≤ ‖vS‖ := hv.trans (Complex.re_le_norm vS)
  exact mul_le_mul (inv_anti₀ hc hc') (norm_diag_cellAverage_le 𝒢 _) (norm_nonneg _) (inv_nonneg.2 hc.le)

end QD.Inputchange
