module

public import QD.Defs.M8.Weight
public import QD.Proofs.M8Square.Ward
public import QD.Lib.OrbDisplaceZero

/-!
# Lemma 13.10, Step 2: (13.29)

proof of Lemma 13.10, deterministically. `Ψ = R R` with `R` Hermitian and invertible (inverse `Ri`), and
`K = Ri (G' - G) Ri` is the sandwiched change of Lemma 13.7 (`R = Ψ^{1/2}`).
* `abs_sqrt_boxdataMass_sub_le`: `|√(M b') - √(M b)| ≤ ‖K‖ ‖P Ψ P‖₂`;
* `hs_weightFrom_le`: `‖P Ψ_j P‖₂ ≤ ℓ¹² √(M |Λ_obs|) + 2R² ∑_{i ≥ j} √(M b_i)`, the quantity `𝓑`;
* `l2_boxdataQ₁_sub_le`, `l2_boxdataQ₂_sub_le`: the bounds for `‖Δq_i‖₂`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma mul_sandwich_cancel {R Ri X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h₁ : Ri * R = 1) (h₂ : R * Ri = 1) :
    R * (Ri * X * Ri) * R = X := by
  simp only [Matrix.mul_assoc, h₁, Matrix.mul_one]
  rw [← Matrix.mul_assoc R, h₂, Matrix.one_mul]

/-- `‖P Ψ P‖₂ = ‖(P R)ᴴ (P R)‖₂ = ‖R P R‖₂`. -/
lemma hs_RPR (Q : Finset (Fin 3 → ℤ)) {R : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : Rᴴ = R) :
    hsNorm (R * orbProjSet M Q * R) = hsNorm (orbProjSet M Q * (R * R) * orbProjSet M Q) := by
  have h := hs_gram_comm (orbProjSet M Q * R)
  rw [Matrix.conjTranspose_mul, QD.Lib.orbProjSet_conjTranspose, hR] at h
  have e1 : R * orbProjSet M Q * (orbProjSet M Q * R) = R * orbProjSet M Q * R := by
    rw [Matrix.mul_assoc R, ← Matrix.mul_assoc (orbProjSet M Q), QD.Lib.OrbProfileTools.orbProjSet_mul_self, Matrix.mul_assoc]
  have e2 : orbProjSet M Q * R * (R * orbProjSet M Q) = orbProjSet M Q * (R * R) * orbProjSet M Q := by
    simp only [Matrix.mul_assoc]
  rwa [e1, e2] at h

/-- The first bound of (13.29) before `𝓑`. -/
lemma abs_sqrt_boxdataMass_sub_le (Q : Finset (Fin 3 → ℤ)) {G G' R Ri : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : Rᴴ = R)
    (h₁ : Ri * R = 1) (h₂ : R * Ri = 1) :
    |√((M : ℝ) * M8.boxdataMass Q G') - √((M : ℝ) * M8.boxdataMass Q G)| ≤
      ‖Ri * (G' - G) * Ri‖ * hsNorm (orbProjSet M Q * (R * R) * orbProjSet M Q) := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q with hP
  have hPH : Pᴴ = P := QD.Lib.orbProjSet_conjTranspose Q
  have hs : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, √((M : ℝ) * M8.boxdataMass Q A) = hsNorm (P * A * P) := fun A => by
    rw [boxdataMass_eq_hs]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  rw [hs, hs]
  have h3 := abs_sub_map_le_sub (QD.Lib.Approx.hsS (m := Λ × Fin M) (n := Λ × Fin M)) (P * G' * P) (P * G * P)
  simp only [QD.Lib.Approx.hsS_apply] at h3
  refine h3.trans ?_
  have e : P * G' * P - P * G * P = (P * R) * (Ri * (G' - G) * Ri) * (P * R)ᴴ := by
    have h4 := mul_sandwich_cancel (X := G' - G) h₁ h₂
    rw [Matrix.conjTranspose_mul, hPH, hR, ← Matrix.sub_mul, ← Matrix.mul_sub]
    conv_lhs => rw [← h4]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (hs_conj_le _ _).trans_eq ?_
  rw [Matrix.conjTranspose_mul, hPH, hR]
  simp only [Matrix.mul_assoc]

lemma hs_orbProjSet_le (Q : Finset (Fin 3 → ℤ)) :
    hsNorm (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ √((M : ℝ) * Q.card) := by
  refine Real.sqrt_le_sqrt ?_
  have h : ∀ p : Λ × Fin M, ∑ q, ‖(orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 =
      if p.1.1 ∈ Q then 1 else 0 := fun p => by
    rw [Finset.sum_eq_single p]
    · rw [orbProjSet, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · intro q _ hq
      rw [orbProjSet, Matrix.diagonal_apply_ne _ hq.symm, norm_zero, zero_pow two_ne_zero]
    · exact fun h => absurd (Finset.mem_univ p) h
  simp only [h]
  have e : (∑ p : Λ × Fin M, if p.1.1 ∈ Q then (1 : ℝ) else 0) = (M : ℝ) * ∑ x : Λ, if x.1 ∈ Q then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_boole]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x : Λ => x.1) (fun x hx => ?_) Subtype.val_injective.injOn)
  exact (Finset.mem_filter.1 hx).2

/-- `‖P Ψ_j P‖₂ ≤ ℓ¹² √(M |Λ_obs|) + 2 R² ∑_{j ≤ i ≤ j_fin} √(M b_i)`: the quantity `𝓑` of the proof of Lemma 13.10. Here
`ρ = R²` is
the radius and `D i ≥ (ρ h_i²)⁻¹` is the Ward lower bound at `z_i`. -/
lemma hs_weightFrom_le (Q : Finset (Fin 3 → ℤ)) (j jfin : ℕ) {ℓin ρ : ℝ} (hℓ : 0 ≤ ℓin) (hρ : 0 < ρ) {γ : ℕ → ℝ} (hγ : γ 0 = 1)
    {h : ℕ → ℝ} (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D : ℕ → Λ → ℝ)
    (hh : ∀ i ∈ Finset.Icc j jfin, 0 < h i) (hD : ∀ i ∈ Finset.Icc j jfin, ∀ x, (ρ * h i ^ 2)⁻¹ ≤ D i x)
    (hw₁ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = (G i)ᴴ * orbDiag (fun x => (D i x : ℂ)) * G i)
    (hw₂ : ∀ i ∈ Finset.Icc j jfin, matImPart (G i) = G i * orbDiag (fun x => (D i x : ℂ)) * (G i)ᴴ) :
    hsNorm (orbProjSet M Q * M8.weightFrom j jfin ℓin γ h G * orbProjSet M Q) ≤
      ℓin ^ 12 * √((M : ℝ) * Q.card) + 2 * ρ * ∑ i ∈ Finset.Icc j jfin, √((M : ℝ) * M8.boxdataMass Q (G i)) := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q with hP
  have e : P * M8.weightFrom j jfin ℓin γ h G * P = ((ℓin ^ 12 : ℝ) : ℂ) • P +
      ∑ i ∈ Finset.Icc j jfin, ((h i ^ (-2 : ℝ) : ℝ) : ℂ) • (P * ((G i)ᴴ * G i) * P + P * (G i * (G i)ᴴ) * P) := by
    unfold M8.weightFrom M8.weightMatrix
    simp only [Finset.sum_singleton, QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero hγ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [QD.Lib.OrbProfileTools.orbProjSet_mul_self]
  rw [e, ← QD.Lib.Approx.hsS_apply]
  refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
  · rw [QD.Lib.Approx.hsS_apply, hs_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hℓ _)]
    exact mul_le_mul_of_nonneg_left (hs_orbProjSet_le Q) (pow_nonneg hℓ _)
  · rw [Finset.mul_sum]
    refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi0 := hh i hi
    have hw := hs_compress_le (inv_pos.2 (mul_pos hρ (pow_pos hi0 2))) (hD i hi) (hw₁ i hi) (hw₂ i hi) Q
    rw [inv_inv] at hw
    have hp : h i ^ (-2 : ℝ) = (h i ^ 2)⁻¹ := by rw [Real.rpow_neg hi0.le, Real.rpow_two]
    rw [QD.Lib.Approx.hsS_apply, hs_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hi0.le _), hp]
    have hadd := map_add_le_add (QD.Lib.Approx.hsS (m := Λ × Fin M) (n := Λ × Fin M)) (P * ((G i)ᴴ * G i) * P)
      (P * (G i * (G i)ᴴ) * P)
    simp only [QD.Lib.Approx.hsS_apply] at hadd
    refine (mul_le_mul_of_nonneg_left (hadd.trans (add_le_add hw.2 hw.1)) (inv_nonneg.2 (sq_nonneg _))).trans_eq ?_
    field_simp
    ring

/-- The pairing of `q₁` with a site vector `w` is `M⁻¹ Tr(diag(w̄) G P Gᴴ)` (proof of Lemma 13.10).
-/
lemma sum_conj_mul_boxdataQ₁ (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ → ℂ) :
    ∑ x, (starRingEnd ℂ) (w x) * M8.boxdataQ₁ Q G x =
      (M : ℂ)⁻¹ * (orbDiag (fun x => (starRingEnd ℂ) (w x)) * (G * orbProjSet M Q * Gᴴ)).trace := by
  have e : ∀ p : Λ × Fin M, (G * orbProjSet M Q * Gᴴ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p p =
      ∑ y : Λ, ∑ b, G p (y, b) * (if y.1 ∈ Q then 1 else 0) * Gᴴ (y, b) p := fun p => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
    rw [orbProjSet, Matrix.mul_diagonal]
  have t : (orbDiag (fun x => (starRingEnd ℂ) (w x)) * (G * orbProjSet M Q * Gᴴ)).trace =
      ∑ x : Λ, (starRingEnd ℂ) (w x) * ∑ a, ∑ y : Λ, ∑ b, G (x, a) (y, b) * (if y.1 ∈ Q then 1 else 0) * Gᴴ (y, b) (x, a) := by
    unfold Matrix.trace
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, orbDiag, Matrix.diagonal_mul, e]
  rw [t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm]
  congr 1
  unfold M8.boxdataQ₁ Matrix.mulVec dotProduct twoRes
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y.1 ∈ Q <;> simp [QD.indicator, hy]

/-- `‖R diag(d) R‖₂² ≤ ‖Ψ‖ ∑_x |d_x|² Tr Ψ_{xx}` (proof of Lemma 13.10). -/
lemma hs_RDR_le {R : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : Rᴴ = R) (d : Λ → ℂ) {τ : ℝ}
    (hτ : ∀ x, ∑ a, ((R * R) (x, a) (x, a)).re ≤ (M : ℝ) * τ) (hd : ∑ x, ‖d x‖ ^ 2 ≤ 1) (hτ0 : 0 ≤ τ) :
    hsNorm (R * orbDiag d * R) ≤ √(‖R * R‖ * ((M : ℝ) * τ)) := by
  have hn : ‖R * R‖ = ‖R‖ ^ 2 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self R
    rw [hR] at h
    rw [h, sq]
  have h1 : hsNorm (orbDiag d * R : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ^ 2 ≤ (M : ℝ) * τ := by
    have hrow : ∀ p : Λ × Fin M, ∑ q, ‖(orbDiag d * R : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q‖ ^ 2 = ‖d p.1‖ ^ 2 * ((R * R) p p).re := fun p => by
      have e : (R * R) p p = ((∑ q, ‖R p q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        push_cast
        refine Finset.sum_congr rfl fun q _ => ?_
        have h : R q p = (starRingEnd ℂ) (R p q) := by
          conv_lhs => rw [← hR]
          rw [Matrix.conjTranspose_apply, Complex.star_def]
        rw [h, Complex.mul_conj']
      rw [e, Complex.ofReal_re, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [orbDiag, Matrix.diagonal_mul, norm_mul, mul_pow]
    rw [QD.Lib.Approx.hsNorm_sq_eq_sum]
    simp only [hrow]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hτ x) (sq_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hτ0) hd
  have h2 : hsNorm (orbDiag d * R : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ √((M : ℝ) * τ) := by
    have h0 : 0 ≤ hsNorm (orbDiag d * R : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := Real.sqrt_nonneg _
    refine (Real.sqrt_sq h0).symm.le.trans ?_
    exact Real.sqrt_le_sqrt h1
  rw [hn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Matrix.mul_assoc]
  exact (QD.Lib.Approx.hs_mul_le_left _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- `|Tr(X K Y N)| ≤ ‖X‖₂ ‖K‖ ‖Y‖₂ ‖N‖`. -/
lemma norm_trace_four_le {n : Type*} [Fintype n] [DecidableEq n] (X K Y N : Matrix n n ℂ) :
    ‖(X * (K * Y * N)).trace‖ ≤ hsNorm X * (‖K‖ * hsNorm Y * ‖N‖) :=
  (norm_trace_mul_le_hs _ _).trans (mul_le_mul_of_nonneg_left (QD.Lib.Approx.hs_mul₃_le K Y N) (Real.sqrt_nonneg _))

/-- The bound for the change of `q₁` in terms of `Ψ = R R` (the second half of (13.29), proof of Lemma 13.10). `τ` bounds the
normalized traces of the diagonal blocks of `Ψ`; `N, N'` are the sandwiched resolvents. -/
lemma l2_boxdataQ₁_sub_le (Q : Finset (Fin 3 → ℤ)) {G G' R Ri : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : Rᴴ = R)
    (h₁ : Ri * R = 1) (h₂ : R * Ri = 1) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ x, ∑ a, ((R * R) (x, a) (x, a)).re ≤ (M : ℝ) * τ) :
    √(∑ x, ‖M8.boxdataQ₁ Q G' x - M8.boxdataQ₁ Q G x‖ ^ 2) ≤
      (M : ℝ)⁻¹ * √(‖R * R‖ * ((M : ℝ) * τ)) * ‖Ri * (G' - G) * Ri‖ *
        hsNorm (orbProjSet M Q * (R * R) * orbProjSet M Q) * (‖Ri * G * Ri‖ + ‖Ri * G' * Ri‖) := by
  set Δ : Λ → ℂ := fun x => M8.boxdataQ₁ Q G' x - M8.boxdataQ₁ Q G x with hΔ
  set ν : ℝ := √(∑ x, ‖Δ x‖ ^ 2) with hν
  set K := Ri * (G' - G) * Ri with hK
  set N := Ri * G * Ri with hN
  set N' := Ri * G' * Ri with hN'
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q with hP
  have hY : hsNorm (R * P * R) = hsNorm (P * (R * R) * P) := hs_RPR Q hR
  have hRHS : 0 ≤ (M : ℝ)⁻¹ * √(‖R * R‖ * ((M : ℝ) * τ)) * ‖K‖ * hsNorm (P * (R * R) * P) * (‖N‖ + ‖N'‖) := by
    have : 0 ≤ hsNorm (P * (R * R) * P) := Real.sqrt_nonneg _
    positivity
  rcases (show 0 ≤ ν from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hRHS
  set w : Λ → ℂ := fun x => (ν : ℂ)⁻¹ * Δ x with hw
  have hsum : ν ^ 2 = ∑ x, ‖Δ x‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hwn : ∑ x, ‖(starRingEnd ℂ) (w x)‖ ^ 2 ≤ 1 := by
    have e : ∀ x, ‖(starRingEnd ℂ) (w x)‖ ^ 2 = (ν ^ 2)⁻¹ * ‖Δ x‖ ^ 2 := fun x => by
      rw [RCLike.norm_conj, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, mul_pow, inv_pow]
    simp only [e]
    rw [← Finset.mul_sum, ← hsum, inv_mul_cancel₀ (pow_ne_zero 2 h0.ne')]
  have hpair : ∑ x, (starRingEnd ℂ) (w x) * Δ x = (ν : ℂ) := by
    have e : ∀ x, (starRingEnd ℂ) (w x) * Δ x = (ν : ℂ)⁻¹ * ((‖Δ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [hw, map_mul, map_inv₀, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
      push_cast
      rfl
    simp only [e]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← hsum]
    have : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    push_cast
    field_simp
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (fun x => (starRingEnd ℂ) (w x)) with hD
  have hΔG : G' - G = R * K * R := (mul_sandwich_cancel h₁ h₂).symm
  have hG : G = R * N * R := (mul_sandwich_cancel h₁ h₂).symm
  have hG' : G' = R * N' * R := (mul_sandwich_cancel h₁ h₂).symm
  have hsplit : G' * P * G'ᴴ - G * P * Gᴴ = (G' - G) * P * G'ᴴ + G * P * (G' - G)ᴴ := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have t1 : (D * ((G' - G) * P * G'ᴴ)).trace = ((R * D * R) * (K * (R * P * R) * N'ᴴ)).trace := by
    have e : D * ((G' - G) * P * G'ᴴ) = (D * R * K * R * P * R * N'ᴴ) * R := by
      conv_lhs => rw [hΔG, hG']
      simp only [Matrix.conjTranspose_mul, hR, Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t2 : (D * (G * P * (G' - G)ᴴ)).trace = ((R * D * R) * (N * (R * P * R) * Kᴴ)).trace := by
    have e : D * (G * P * (G' - G)ᴴ) = (D * R * N * R * P * R * Kᴴ) * R := by
      conv_lhs => rw [hΔG, hG]
      simp only [Matrix.conjTranspose_mul, hR, Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hmain : (ν : ℂ) = (M : ℂ)⁻¹ *
      (((R * D * R) * (K * (R * P * R) * N'ᴴ)).trace + ((R * D * R) * (N * (R * P * R) * Kᴴ)).trace) := by
    rw [← hpair, ← t1, ← t2, ← Matrix.trace_add, ← Matrix.mul_add, ← hsplit, Matrix.mul_sub, Matrix.trace_sub, mul_sub,
      ← sum_conj_mul_boxdataQ₁, ← sum_conj_mul_boxdataQ₁, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hΔ, mul_sub]
  have hX : hsNorm (R * D * R) ≤ √(‖R * R‖ * ((M : ℝ) * τ)) := hs_RDR_le hR _ hτ hwn hτ0
  have b1 := norm_trace_four_le (R * D * R) K (R * P * R) N'ᴴ
  have b2 := norm_trace_four_le (R * D * R) N (R * P * R) Kᴴ
  rw [Matrix.l2_opNorm_conjTranspose, hY] at b1 b2
  have hY0 : 0 ≤ hsNorm (P * (R * R) * P) := Real.sqrt_nonneg _
  calc ν = ‖(ν : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    _ ≤ (M : ℝ)⁻¹ * (‖((R * D * R) * (K * (R * P * R) * N'ᴴ)).trace‖ +
          ‖((R * D * R) * (N * (R * P * R) * Kᴴ)).trace‖) := by
        rw [hmain, norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ (M : ℝ)⁻¹ * (√(‖R * R‖ * ((M : ℝ) * τ)) * (‖K‖ * hsNorm (P * (R * R) * P) * ‖N'‖) +
          √(‖R * R‖ * ((M : ℝ) * τ)) * (‖N‖ * hsNorm (P * (R * R) * P) * ‖K‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (inv_nonneg.2 (Nat.cast_nonneg _))
        · exact b1.trans (mul_le_mul_of_nonneg_right hX (by positivity))
        · exact b2.trans (mul_le_mul_of_nonneg_right hX (by positivity))
    _ = _ := by ring

/-- `q₂(G) = q₁(Gᴴ)`. -/
lemma boxdataQ₂_eq (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M8.boxdataQ₂ Q G = M8.boxdataQ₁ Q Gᴴ := by
  have e : (twoRes G Gᴴ)ᵀ = twoRes Gᴴ Gᴴᴴ := by
    ext x y
    rw [Matrix.conjTranspose_conjTranspose, Matrix.transpose_apply]
    unfold twoRes
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [mul_comm]
  unfold M8.boxdataQ₂ M8.boxdataQ₁
  rw [e]

/-- The same bound for `q₂`: interchange `G` and `Gᴴ`. -/
lemma l2_boxdataQ₂_sub_le (Q : Finset (Fin 3 → ℤ)) {G G' R Ri : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : Rᴴ = R)
    (h₁ : Ri * R = 1) (h₂ : R * Ri = 1) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ x, ∑ a, ((R * R) (x, a) (x, a)).re ≤ (M : ℝ) * τ) :
    √(∑ x, ‖M8.boxdataQ₂ Q G' x - M8.boxdataQ₂ Q G x‖ ^ 2) ≤
      (M : ℝ)⁻¹ * √(‖R * R‖ * ((M : ℝ) * τ)) * ‖Ri * (G' - G) * Ri‖ *
        hsNorm (orbProjSet M Q * (R * R) * orbProjSet M Q) * (‖Ri * G * Ri‖ + ‖Ri * G' * Ri‖) := by
  have hRi : Riᴴ = Ri := by
    have h : R * Riᴴ = 1 := by
      have h' := congrArg Matrix.conjTranspose h₁
      rwa [Matrix.conjTranspose_mul, hR, Matrix.conjTranspose_one] at h'
    calc Riᴴ = Ri * R * Riᴴ := by rw [h₁, Matrix.one_mul]
      _ = Ri := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  have hn : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ‖Ri * Aᴴ * Ri‖ = ‖Ri * A * Ri‖ := fun A => by
    rw [← Matrix.l2_opNorm_conjTranspose (Ri * A * Ri), Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRi,
      Matrix.mul_assoc]
  have h := l2_boxdataQ₁_sub_le Q (G := Gᴴ) (G' := G'ᴴ) hR h₁ h₂ hτ0 hτ
  rwa [← boxdataQ₂_eq, ← boxdataQ₂_eq, ← Matrix.conjTranspose_sub, hn, hn, hn] at h

end QD.M8Square
