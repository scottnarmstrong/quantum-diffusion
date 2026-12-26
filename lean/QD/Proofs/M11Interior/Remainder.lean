module

public import QD.Proofs.M11Interior.Calculus
public import QD.Defs.M1.Transforms
public import QD.Defs.M11.Cube

/-!
# Lemma 16.7: the form remainder under a change of parameter and of cube (proof of Lemma 16.7)

The remainder `𝓡 = sym(Tᵗ ℱ T) - ℰ_τ` of §16 is stable when `T` and the two-resolvent matrix `X` are perturbed (the move from
`E` to `E + iJ^{-10}`), and its values near the centre do not depend on the cube (the inverse in the transfer preserves the
agreement of the matrices).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Interior

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `W = 1 + τ X (1 - S)`, the matrix inverted in the transfer. -/
noncomputable def wMat (S : Matrix α α ℝ) (τ : ℝ) (X : Matrix α α ℂ) : Matrix α α ℂ :=
  1 + (τ : ℂ) • (X * (1 - cplx S))

/-- The remainder `𝓡` as a function of `T` and `X`. -/
noncomputable def remMat {Λ : Finset Site} (S : Matrix Λ Λ ℝ) (τ : ℝ) (T X : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  formRemainder S τ (symPart (comparisonC T (transfer S τ X)))

lemma remMat_transpose_symm {Λ : Finset Site} (S : Matrix Λ Λ ℝ) (T X : Matrix Λ Λ ℂ) (τ : ℝ) (hS : Sᵀ = S) :
    (remMat S τ T X)ᵀ = remMat S τ T X := by
  have hc : (cplx S)ᵀ = cplx S := by
    rw [cplx, ← Matrix.transpose_map, hS]
  have hs : ∀ C : Matrix Λ Λ ℂ, (symPart C)ᵀ = symPart C := fun C => by
    rw [symPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have he : (energyForm S τ 0)ᵀ = energyForm S τ 0 := by
    unfold energyForm
    set P := 1 - cplx S with hP
    have hPt : Pᵀ = P := by rw [hP, Matrix.transpose_sub, Matrix.transpose_one, hc]
    set A := P + ((0 : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) with hA
    set B := P + ((0 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) with hB
    have hAt : Aᵀ = A := by rw [hA, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hPt]
    have hBt : Bᵀ = B := by rw [hB, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hPt]
    have hAB : A = B - (τ : ℂ) • 1 := by
      rw [hA, hB, zero_add, Complex.ofReal_zero, zero_smul, add_zero, add_sub_cancel_right]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hAt, hBt, hAB]
    by_cases hu : IsUnit B.det
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.zero_mul, Matrix.mul_zero]
  rw [remMat, formRemainder, Matrix.transpose_sub, hs, he]

/-! ### Sizes -/

lemma inv_pow_le_one {J : ℝ} (hJ : 1000 ≤ J) (n : ℕ) : J⁻¹ ^ n ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ (by linarith))

lemma inv_pow_mono {J : ℝ} (hJ : 1000 ≤ J) {a b : ℕ} (h : a ≤ b) : J⁻¹ ^ b ≤ J⁻¹ ^ a :=
  pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ (by linarith)) h

lemma const_pow_le {J : ℝ} (hJ : 1000 ≤ J) {c : ℝ} (hc : c ≤ 1000) {a b : ℕ} (h : a + 1 ≤ b) :
    c * J ^ a ≤ J ^ b := by
  have hJ0 : 0 ≤ J := by linarith
  refine (mul_le_mul_of_nonneg_right (hc.trans hJ) (pow_nonneg hJ0 a)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) h

lemma pow_inv_le {J : ℝ} (hJ : 1000 ≤ J) {a b d : ℕ} (h : a + d ≤ b) : J ^ a * J⁻¹ ^ b ≤ J⁻¹ ^ d := by
  have hJ0 : J ≠ 0 := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : J ^ a * J⁻¹ ^ (a + d + k) = J⁻¹ ^ (d + k) := by
    rw [add_assoc, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hJ0, one_pow, one_mul]
  rw [e]
  exact inv_pow_mono hJ (Nat.le_add_right _ _)

lemma const_inv_le {J : ℝ} (hJ : 1000 ≤ J) {c : ℝ} (hc : c ≤ 1000) {b d : ℕ} (h : d + 1 ≤ b) :
    c * J⁻¹ ^ b ≤ J⁻¹ ^ d := by
  have hJi : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  refine (mul_le_mul_of_nonneg_right (hc.trans hJ) (pow_nonneg hJi b)).trans ?_
  have h1 := pow_inv_le hJ (a := 1) (b := b) (d := d) (by omega)
  rwa [pow_one] at h1

/-! ### The calculus with powers of `J` -/

/-- `QD.M11Interior.Loc` with `K = J^k`, `m = J^l` and `ε = J^{-e}`. -/
def Lp (G : Geo α β) (J : ℝ) (A : Matrix α α ℂ) (B : Matrix β β ℂ) (r : ℝ) (k l e : ℕ) : Prop :=
  Loc G A B r (J ^ k) (J ^ l) (J⁻¹ ^ e)

variable {G : Geo α β} {J r r' : ℝ} {A C : Matrix α α ℂ} {B D : Matrix β β ℂ} {k k' l l' e e' : ℕ}

lemma Lp.mono (hJ : 1000 ≤ J) (h : Lp G J A B r k l e) (hr : r' ≤ r) (hk : k ≤ k') (hl : l ≤ l') (he : e' ≤ e) :
    Lp G J A B r' k' l' e' :=
  Loc.mono h hr (pow_le_pow_right₀ (by linarith) hk) (pow_le_pow_right₀ (by linarith) hl) (inv_pow_mono hJ he)

lemma Lp.add (hJ : 1000 ≤ J) (h : Lp G J A B r k l e) (h' : Lp G J C D r k l e) (hk : k + 1 ≤ k') (hl : l + 1 ≤ l')
    (he : e' + 1 ≤ e) : Lp G J (A + C) (B + D) r k' l' e' := by
  have h2 : (2 : ℝ) ≤ 1000 := by norm_num
  refine (Loc.add h h').mono le_rfl ?_ ?_ ?_
  · rw [← two_mul]
    exact const_pow_le hJ h2 hk
  · rw [← two_mul]
    exact const_pow_le hJ h2 hl
  · rw [← two_mul]
    exact const_inv_le hJ h2 he

lemma Lp.sub (hJ : 1000 ≤ J) (h : Lp G J A B r k l e) (h' : Lp G J C D r k l e) (hk : k + 1 ≤ k') (hl : l + 1 ≤ l')
    (he : e' + 1 ≤ e) : Lp G J (A - C) (B - D) r k' l' e' := by
  have h2 : (2 : ℝ) ≤ 1000 := by norm_num
  refine (Loc.sub h h').mono le_rfl ?_ ?_ ?_
  · rw [← two_mul]
    exact const_pow_le hJ h2 hk
  · rw [← two_mul]
    exact const_pow_le hJ h2 hl
  · rw [← two_mul]
    exact const_inv_le hJ h2 he

lemma Lp.smul (h : Lp G J A B r k l e) {c : ℂ} (hc : ‖c‖ ≤ 1) : Lp G J (c • A) (c • B) r k l e := by
  obtain ⟨hK, hm, hε⟩ := Loc.nonneg h
  exact (Loc.smul h c).mono le_rfl (mul_le_of_le_one_left hK hc) (mul_le_of_le_one_left hm hc)
    (mul_le_of_le_one_left hε hc)

lemma Lp.one (G : Geo α β) (hJ : 1000 ≤ J) (r : ℝ) (k l e : ℕ) :
    Lp G J (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) r k l e :=
  (Loc.one G r).mono le_rfl (one_le_pow₀ (by linarith)) (pow_nonneg (by linarith) _)
    (pow_nonneg (inv_nonneg.2 (by linarith)) _)

lemma Lp.mul (hJ : 1000 ≤ J) {k₁ l₁ e₁ k₂ l₂ e₂ : ℕ} (h : Lp G J A B (r + J ^ 80) k₁ l₁ e₁)
    (h' : Lp G J C D (r + J ^ 80) k₂ l₂ e₂) (k l e : ℕ) (hk : k₁ + k₂ ≤ k) (hl₁ : k₁ + l₂ + 1 ≤ l)
    (hl₂ : l₁ + k₂ + 1 ≤ l) (he₁ : e + k₁ + 1 ≤ e₂) (he₂ : e + k₂ + 1 ≤ e₁) (he₃ : e + l + 2 ≤ 80) :
    Lp G J (A * C) (B * D) r k l e := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have hw : (0 : ℝ) < J ^ 80 := pow_pos (by linarith) _
  have h2 : (2 : ℝ) ≤ 1000 := by norm_num
  have hm : J ^ k₁ * J ^ l₂ + J ^ l₁ * J ^ k₂ ≤ J ^ l := by
    rw [← pow_add, ← pow_add]
    have h1 : J ^ (k₁ + l₂) ≤ J ^ (l - 1) := pow_le_pow_right₀ hJ1 (by omega)
    have h1' : J ^ (l₁ + k₂) ≤ J ^ (l - 1) := pow_le_pow_right₀ hJ1 (by omega)
    refine (add_le_add h1 h1').trans ?_
    rw [← two_mul]
    exact const_pow_le hJ h2 (by omega)
  refine (Loc.mul hw h h').mono le_rfl ?_ hm ?_
  · rw [← pow_add]
    exact pow_le_pow_right₀ hJ1 hk
  have t1 : J ^ k₁ * J⁻¹ ^ e₂ ≤ J⁻¹ ^ (e + 1) := pow_inv_le hJ (by omega)
  have t2 : J⁻¹ ^ e₁ * J ^ k₂ ≤ J⁻¹ ^ (e + 1) := by
    rw [mul_comm]
    exact pow_inv_le hJ (by omega)
  have t3 : 2 * (J ^ k₁ * J ^ l₂ + J ^ l₁ * J ^ k₂) / J ^ 80 ≤ J⁻¹ ^ (e + 1) := by
    rw [div_eq_mul_inv, ← inv_pow]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two)
      (pow_nonneg (inv_nonneg.2 hJ0) 80)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (pow_inv_le hJ (a := l) (b := 80) (d := e + 2) (by omega))
      zero_le_two).trans ?_
    exact const_inv_le hJ h2 le_rfl
  refine (add_le_add (add_le_add t1 t2) t3).trans ?_
  have e3 : J⁻¹ ^ (e + 1) + J⁻¹ ^ (e + 1) + J⁻¹ ^ (e + 1) = 3 * J⁻¹ ^ (e + 1) := by ring
  rw [e3]
  exact const_inv_le hJ (by norm_num) le_rfl

lemma Lp.inv (hJ : 1000 ≤ J) {a : ℕ} (h : Lp G J A B (r + J ^ 80) k l e) (hA : IsUnit A) (hB : IsUnit B)
    (ha : ‖A⁻¹‖ ≤ J ^ a) (hb : ‖B⁻¹‖ ≤ J ^ a) (l' e' : ℕ) (hl : 2 * a + l ≤ l') (he₁ : e' + 2 * a + 1 ≤ e)
    (he₂ : e' + 3 * a + k + l + 2 ≤ 80) : Lp G J A⁻¹ B⁻¹ r a l' e' := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have hw : (0 : ℝ) < J ^ 80 := pow_pos (by linarith) _
  have h2 : (2 : ℝ) ≤ 1000 := by norm_num
  refine (Loc.inv hw h hA hB ha hb).mono le_rfl le_rfl ?_ ?_
  · rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hJ1 (by omega)
  have t1 : (J ^ a) ^ 2 * J⁻¹ ^ e ≤ J⁻¹ ^ (e' + 1) := by
    rw [← pow_mul]
    exact pow_inv_le hJ (by omega)
  have t2 : 2 * J ^ k * (J ^ a) ^ 3 * J ^ l / J ^ 80 ≤ J⁻¹ ^ (e' + 1) := by
    have e1 : 2 * J ^ k * (J ^ a) ^ 3 * J ^ l / J ^ 80 = 2 * (J ^ (k + a * 3 + l) * J⁻¹ ^ 80) := by
      rw [div_eq_mul_inv, ← inv_pow, pow_add, pow_add, pow_mul]
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (pow_inv_le hJ (a := k + a * 3 + l) (b := 80) (d := e' + 2) (by omega))
      zero_le_two).trans ?_
    exact const_inv_le hJ h2 le_rfl
  refine (add_le_add t1 t2).trans ?_
  rw [← two_mul]
  exact const_inv_le hJ h2 le_rfl

/-! ### The resolvent of a matrix of norm at most one -/

lemma isUnit_smul_one_sub (Z : Matrix α α ℂ) {a b : ℝ} (ha : 0 ≤ a) (hZ : ‖Z‖ ≤ b) (hab : b < a) :
    IsUnit ((a : ℂ) • (1 : Matrix α α ℂ) - Z) ∧ ‖((a : ℂ) • (1 : Matrix α α ℂ) - Z)⁻¹‖ ≤ (a - b)⁻¹ := by
  refine isUnit_of_lower _ (sub_pos.2 hab) fun v => ?_
  rw [map_sub, map_smul, map_one, sub_apply, smul_apply,
    one_apply_eq_self]
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z v‖ ≤ b * ‖v‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rwa [← Matrix.cstar_norm_def]
  have h2 := norm_sub_norm_le ((a : ℂ) • v) (Matrix.toEuclideanCLM (𝕜 := ℂ) Z v)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha] at h2
  linarith

/-! ### Agreement of the remainders of two cubes -/

/-- The remainders of the two cubes agree near the centre (proof of Lemma 16.7). -/
lemma agree {Λ Λ' : Finset Site} (G : Geo Λ Λ') (hJ : 1000 ≤ J) (S : Matrix Λ Λ ℝ) (S' : Matrix Λ' Λ' ℝ)
    (Q D X : Matrix Λ Λ ℂ) (Q' D' X' : Matrix Λ' Λ' ℂ) {R0 : ℝ} (hS : Loc G (cplx S) (cplx S') R0 1 1 0)
    (hQ : Loc G Q Q' R0 8 J 0) (hD : Loc G D D' R0 (J ^ 11) 0 (J⁻¹ ^ 299)) (hX : Lp G J X X' R0 3 33 300)
    (hS1 : ‖cplx S‖ ≤ 1) (hS1' : ‖cplx S'‖ ≤ 1) (hT : ‖1 + D * Q‖ ≤ 3) (hT' : ‖1 + D' * Q'‖ ≤ 3)
    (hW : IsUnit (wMat S (J ^ 2)⁻¹ X)) (hW' : IsUnit (wMat S' (J ^ 2)⁻¹ X'))
    (hWi : ‖(wMat S (J ^ 2)⁻¹ X)⁻¹‖ ≤ 4) (hWi' : ‖(wMat S' (J ^ 2)⁻¹ X')⁻¹‖ ≤ 4) :
    Half G.ι G.ρ (remMat S (J ^ 2)⁻¹ (1 + D * Q) X) (remMat S' (J ^ 2)⁻¹ (1 + D' * Q') X') (R0 - 5 * J ^ 80)
      (J⁻¹ ^ 5) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hw : (0 : ℝ) ≤ J ^ 80 := pow_nonneg hJ0.le _
  have hinv : (0 : ℝ) ≤ J⁻¹ := inv_nonneg.2 hJ0.le
  set τ : ℝ := (J ^ 2)⁻¹ with hτ
  have hτ0 : 0 < τ := inv_pos.2 (pow_pos hJ0 2)
  have hτ1 : ‖(τ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
  have h8 : (8 : ℝ) ≤ J ^ 1 := by rw [pow_one]; linarith
  have h4 : (4 : ℝ) ≤ J ^ 1 := by rw [pow_one]; linarith
  have h3 : (3 : ℝ) ≤ J ^ 1 := by rw [pow_one]; linarith
  have hS0 : Lp G J (cplx S) (cplx S') R0 0 0 300 := by
    refine hS.mono le_rfl ?_ ?_ (pow_nonneg hinv _) <;> rw [pow_zero]
  have hQ0 : Lp G J Q Q' R0 1 1 300 := hQ.mono le_rfl h8 (pow_one J).ge (pow_nonneg hinv _)
  have hD0 : Lp G J D D' R0 11 0 299 := hD.mono le_rfl le_rfl (pow_nonneg hJ0.le _) le_rfl
  have r1 : R0 - J ^ 80 + J ^ 80 = R0 := sub_add_cancel _ _
  -- `T = 1 + D Q`
  have hDQ : Lp G J (D * Q) (D' * Q') (R0 - J ^ 80) 12 13 65 :=
    Lp.mul hJ (r1.symm ▸ hD0) (r1.symm ▸ hQ0) 12 13 65 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hT0 : Lp G J (1 + D * Q) (1 + D' * Q') (R0 - J ^ 80) 1 14 64 := by
    have h := Lp.add hJ (Lp.one G hJ (R0 - J ^ 80) 12 13 65) hDQ (k' := 13) (l' := 14) (e' := 64) (by norm_num)
      (by norm_num) (by norm_num)
    exact ⟨⟨hT.trans h3, h.left.2⟩, ⟨hT'.trans h3, h.right.2⟩, h.half, h.halfT⟩
  -- `W`
  have h1S : Lp G J (1 - cplx S) (1 - cplx S') R0 1 1 299 :=
    Lp.sub hJ (Lp.one G hJ R0 0 0 300) hS0 (by norm_num) (by norm_num) (by norm_num)
  have hXS : Lp G J (X * (1 - cplx S)) (X' * (1 - cplx S')) (R0 - J ^ 80) 4 35 41 :=
    Lp.mul hJ (r1.symm ▸ hX) (r1.symm ▸ h1S) 4 35 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hW0 : Lp G J (wMat S τ X) (wMat S' τ X') (R0 - J ^ 80) 5 36 40 :=
    Lp.add hJ (Lp.one G hJ (R0 - J ^ 80) 4 35 41) (hXS.smul hτ1) (by norm_num) (by norm_num) (by norm_num)
  have r2 : R0 - 2 * J ^ 80 + J ^ 80 = R0 - J ^ 80 := by ring
  have hWinv : Lp G J (wMat S τ X)⁻¹ (wMat S' τ X')⁻¹ (R0 - 2 * J ^ 80) 1 38 30 :=
    Lp.inv hJ (r2.symm ▸ hW0) hW hW' (hWi.trans h4) (hWi'.trans h4) 38 30 (by norm_num) (by norm_num)
      (by norm_num)
  -- `ℱ`
  have hτX : Lp G J ((τ : ℂ) • X) ((τ : ℂ) • X') (R0 - 2 * J ^ 80) 3 33 300 :=
    (Lp.smul hX hτ1).mono hJ (by linarith) le_rfl le_rfl le_rfl
  have r3 : R0 - 3 * J ^ 80 + J ^ 80 = R0 - 2 * J ^ 80 := by ring
  have hP : Lp G J ((wMat S τ X)⁻¹ * ((τ : ℂ) • X)) ((wMat S' τ X')⁻¹ * ((τ : ℂ) • X'))
      (R0 - 3 * J ^ 80) 4 42 26 :=
    Lp.mul hJ (r3.symm ▸ hWinv) (r3.symm ▸ hτX) 4 42 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hF : Lp G J (transfer S τ X) (transfer S' τ X') (R0 - 3 * J ^ 80) 5 43 25 :=
    Lp.sub hJ (Lp.one G hJ (R0 - 3 * J ^ 80) 4 42 26) hP (by norm_num) (by norm_num) (by norm_num)
  -- `𝒞`
  have r4 : R0 - 4 * J ^ 80 + J ^ 80 = R0 - 3 * J ^ 80 := by ring
  have hTm : Lp G J (1 + D * Q)ᵀ (1 + D' * Q')ᵀ (R0 - 3 * J ^ 80) 1 14 64 :=
    Lp.mono hJ (Loc.transpose hT0) (by linarith) le_rfl le_rfl le_rfl
  have hTF : Lp G J ((1 + D * Q)ᵀ * transfer S τ X) ((1 + D' * Q')ᵀ * transfer S' τ X')
      (R0 - 4 * J ^ 80) 6 45 20 :=
    Lp.mul hJ (r4.symm ▸ hTm) (r4.symm ▸ hF) 6 45 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have r5 : R0 - 5 * J ^ 80 + J ^ 80 = R0 - 4 * J ^ 80 := by ring
  have hTr : Lp G J (1 + D * Q) (1 + D' * Q') (R0 - 4 * J ^ 80) 1 14 64 :=
    Lp.mono hJ hT0 (by linarith) le_rfl le_rfl le_rfl
  have hC : Lp G J (comparisonC (1 + D * Q) (transfer S τ X)) (comparisonC (1 + D' * Q') (transfer S' τ X'))
      (R0 - 5 * J ^ 80) 7 47 15 :=
    Lp.mul hJ (r5.symm ▸ hTF) (r5.symm ▸ hTr) 7 47 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have hCs : Lp G J (symPart (comparisonC (1 + D * Q) (transfer S τ X)))
      (symPart (comparisonC (1 + D' * Q') (transfer S' τ X'))) (R0 - 5 * J ^ 80) 8 48 14 :=
    (Lp.add hJ hC (Loc.transpose hC) (by norm_num) (by norm_num) (by norm_num)).smul hhalf
  -- the energy
  have hsm : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (Z : Matrix γ γ ℝ), ‖cplx Z‖ ≤ 1 →
      IsUnit (1 - cplx Z + ((0 + τ : ℝ) : ℂ) • (1 : Matrix γ γ ℂ)) ∧
        ‖(1 - cplx Z + ((0 + τ : ℝ) : ℂ) • (1 : Matrix γ γ ℂ))⁻¹‖ ≤ J ^ 2 := by
    intro γ _ _ Z hZ
    have e : 1 - cplx Z + ((0 + τ : ℝ) : ℂ) • (1 : Matrix γ γ ℂ) = ((1 + τ : ℝ) : ℂ) • 1 - cplx Z := by
      rw [zero_add, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
      abel
    have h := isUnit_smul_one_sub (cplx Z) (a := 1 + τ) (b := 1) (by positivity) hZ (by linarith)
    rw [add_sub_cancel_left, hτ, inv_inv] at h
    rwa [e, hτ]
  have hA0 : Lp G J (1 - cplx S + ((0 : ℝ) : ℂ) • 1) (1 - cplx S' + ((0 : ℝ) : ℂ) • 1) R0 1 1 299 := by
    rw [Complex.ofReal_zero, zero_smul, zero_smul, add_zero, add_zero]
    exact h1S
  have hτI : Lp G J ((τ : ℂ) • 1) ((τ : ℂ) • 1) R0 1 1 299 := (Lp.one G hJ R0 1 1 299).smul hτ1
  have hB0 : Lp G J (1 - cplx S + ((0 + τ : ℝ) : ℂ) • 1) (1 - cplx S' + ((0 + τ : ℝ) : ℂ) • 1) R0 2 2 298 := by
    rw [zero_add]
    exact Lp.add hJ h1S hτI (by norm_num) (by norm_num) (by norm_num)
  have hBi : Lp G J (1 - cplx S + ((0 + τ : ℝ) : ℂ) • 1)⁻¹ (1 - cplx S' + ((0 + τ : ℝ) : ℂ) • 1)⁻¹
      (R0 - J ^ 80) 2 6 40 :=
    Lp.inv hJ (r1.symm ▸ hB0) (hsm S hS1).1 (hsm S' hS1').1 (hsm S hS1).2 (hsm S' hS1').2 6 40 (by norm_num)
      (by norm_num) (by norm_num)
  have hA1 : Lp G J (1 - cplx S + ((0 : ℝ) : ℂ) • 1) (1 - cplx S' + ((0 : ℝ) : ℂ) • 1) (R0 - J ^ 80) 1 1 299 :=
    hA0.mono hJ (by linarith) le_rfl le_rfl le_rfl
  have r6 : R0 - 2 * J ^ 80 + J ^ 80 = R0 - J ^ 80 := by ring
  have hEn : Lp G J (energyForm S τ 0) (energyForm S' τ 0) (R0 - 2 * J ^ 80) 8 48 14 := by
    have h : Lp G J (energyForm S τ 0) (energyForm S' τ 0) (R0 - 2 * J ^ 80) 3 8 30 :=
      Lp.mul hJ (r6.symm ▸ hA1) (r6.symm ▸ hBi) 3 8 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    exact h.mono hJ le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hR : Lp G J (remMat S τ (1 + D * Q) X) (remMat S' τ (1 + D' * Q') X') (R0 - 5 * J ^ 80) 9 49 13 :=
    Lp.sub hJ hCs (hEn.mono hJ (by linarith) le_rfl le_rfl le_rfl) (by norm_num) (by norm_num) (by norm_num)
  exact Half.mono hR.half le_rfl (inv_pow_mono hJ (by norm_num))

/-! ### Stability of the remainder -/

/-- The remainder moves little when `T` and `X` are moved little (proof of Lemma 16.7). -/
lemma close {Λ : Finset Site} (hJ : 1000 ≤ J) (S : Matrix Λ Λ ℝ) (hS : ‖cplx S‖ ≤ 1) (T T' X X' : Matrix Λ Λ ℂ)
    (hT : ‖T‖ ≤ 2)
    (hΔT : ‖T' - T‖ ≤ J⁻¹ ^ 6) (hτX : ‖(((J ^ 2)⁻¹ : ℝ) : ℂ) • X‖ ≤ 2) (hΔX : ‖X' - X‖ ≤ J⁻¹ ^ 5)
    (hW : IsUnit (wMat S (J ^ 2)⁻¹ X)) (hWi : ‖(wMat S (J ^ 2)⁻¹ X)⁻¹‖ ≤ 2) :
    IsUnit (wMat S (J ^ 2)⁻¹ X') ∧ ‖(wMat S (J ^ 2)⁻¹ X')⁻¹‖ ≤ 4 ∧ ‖T'‖ ≤ 3 ∧
      ‖remMat S (J ^ 2)⁻¹ T' X' - remMat S (J ^ 2)⁻¹ T X‖ ≤ J⁻¹ ^ 4 := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hinv : (0 : ℝ) ≤ J⁻¹ := inv_nonneg.2 hJ0.le
  set τ : ℝ := (J ^ 2)⁻¹ with hτ
  have hτ0 : 0 < τ := inv_pos.2 (pow_pos hJ0 2)
  have hτ1 : ‖(τ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
  set u : ℝ := J⁻¹ ^ 5 with hu
  have hu0 : 0 ≤ u := pow_nonneg hinv _
  have hu1 : u ≤ 1 / 1000 := by
    refine (inv_pow_mono hJ (a := 1) (by norm_num)).trans ?_
    rw [pow_one, one_div]
    exact inv_anti₀ (by norm_num) hJ
  have h6 : J⁻¹ ^ 6 ≤ u := inv_pow_mono hJ (by norm_num)
  have h1S : ‖(1 : Matrix Λ Λ ℂ) - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := (Nice.one (d := fun _ _ : Λ => (0 : ℝ))).1
    linarith
  have hτΔ : ‖(τ : ℂ) • (X' - X)‖ ≤ u :=
    (norm_smul_le _ _).trans ((mul_le_mul hτ1 hΔX (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hWd : wMat S τ X' - wMat S τ X = ((τ : ℂ) • (X' - X)) * (1 - cplx S) := by
    rw [wMat, wMat, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul, Matrix.smul_mul]
  have hWn : ‖wMat S τ X' - wMat S τ X‖ ≤ 2 * u := by
    rw [hWd, mul_comm 2]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hτΔ h1S (norm_nonneg _) hu0)
  obtain ⟨hW', hWi', hWd'⟩ := isUnit_perturb hW two_pos hWi hWn (by linarith)
  have hWi4 : ‖(wMat S τ X')⁻¹‖ ≤ 4 := hWi'.trans (by norm_num)
  have hτX' : ‖(τ : ℂ) • X'‖ ≤ 3 := by
    have e : (τ : ℂ) • X' = (τ : ℂ) • X + (τ : ℂ) • (X' - X) := by
      rw [← smul_add, add_sub_cancel]
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have hT' : ‖T'‖ ≤ 3 := by
    have e : T' = T + (T' - T) := (add_sub_cancel _ _).symm
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨hW', hWi4, hT', ?_⟩
  set F := transfer S τ X with hF
  set F' := transfer S τ X' with hF'
  have h1n : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := (Nice.one (d := fun _ _ : Λ => (0 : ℝ))).1
  have hFn : ‖F‖ ≤ 5 := by
    have h : ‖(wMat S τ X)⁻¹ * ((τ : ℂ) • X)‖ ≤ 2 * 2 :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hWi hτX (norm_nonneg _) zero_le_two)
    exact (norm_sub_le _ _).trans (by change ‖(1 : Matrix Λ Λ ℂ)‖ + ‖(wMat S τ X)⁻¹ * ((τ : ℂ) • X)‖ ≤ 5; linarith)
  have hFn' : ‖F'‖ ≤ 13 := by
    have h : ‖(wMat S τ X')⁻¹ * ((τ : ℂ) • X')‖ ≤ 4 * 3 :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hWi4 hτX' (norm_nonneg _) (by norm_num))
    exact (norm_sub_le _ _).trans (by
      change ‖(1 : Matrix Λ Λ ℂ)‖ + ‖(wMat S τ X')⁻¹ * ((τ : ℂ) • X')‖ ≤ 13; linarith)
  have hFd : ‖F' - F‖ ≤ 36 * u := by
    have e : F' - F = -((wMat S τ X')⁻¹ * ((τ : ℂ) • (X' - X)) +
        ((wMat S τ X')⁻¹ - (wMat S τ X)⁻¹) * ((τ : ℂ) • X)) := by
      change (1 - (wMat S τ X')⁻¹ * ((τ : ℂ) • X')) - (1 - (wMat S τ X)⁻¹ * ((τ : ℂ) • X)) = _
      rw [smul_sub, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [e, norm_neg]
    have t1 : ‖(wMat S τ X')⁻¹ * ((τ : ℂ) • (X' - X))‖ ≤ 4 * u :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hWi4 hτΔ (norm_nonneg _) (by norm_num))
    have t2 : ‖((wMat S τ X')⁻¹ - (wMat S τ X)⁻¹) * ((τ : ℂ) • X)‖ ≤ 16 * u * 2 := by
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hWd'.trans_eq (by ring)) hτX (norm_nonneg _)
        (mul_nonneg (by norm_num) hu0))
    exact (norm_add_le _ _).trans (by linarith)
  have htr : ∀ Z : Matrix Λ Λ ℂ, ‖Zᵀ‖ = ‖Z‖ := QD.Lib.TransposeBasics.norm_transpose_eq
  have h3 : ∀ {P Q R : Matrix Λ Λ ℂ} {p q r : ℝ}, ‖P‖ ≤ p → ‖Q‖ ≤ q → ‖R‖ ≤ r → ‖P * Q * R‖ ≤ p * q * r := by
    intro P Q R p q r hp hq hr
    have hp0 : 0 ≤ p := (norm_nonneg _).trans hp
    have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hp hq (norm_nonneg _) hp0)) hr (norm_nonneg _) (mul_nonneg hp0 hq0))
  have hCd : ‖comparisonC T' F' - comparisonC T F‖ ≤ 300 * u := by
    have e : comparisonC T' F' - comparisonC T F = (T' - T)ᵀ * F' * T' + Tᵀ * (F' - F) * T' + Tᵀ * F * (T' - T) := by
      unfold comparisonC
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e]
    have hΔ : ‖T' - T‖ ≤ u := hΔT.trans h6
    have t1 := h3 ((htr _).trans_le hΔ) hFn' hT'
    have t2 := h3 ((htr _).trans_le hT) hFd hT'
    have t3 := h3 ((htr _).trans_le hT) hFn hΔ
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith
  have h300 : 300 * u ≤ J⁻¹ ^ 4 := const_inv_le hJ (by norm_num) le_rfl
  have e : remMat S τ T' X' - remMat S τ T X = symPart (comparisonC T' F' - comparisonC T F) := by
    unfold remMat formRemainder symPart
    rw [← hF, ← hF', Matrix.transpose_sub, sub_sub_sub_cancel_right, ← smul_sub]
    congr 1
    abel
  rw [e, symPart, norm_smul]
  have h2 : ‖(comparisonC T' F' - comparisonC T F) + (comparisonC T' F' - comparisonC T F)ᵀ‖ ≤ 2 * (300 * u) := by
    refine (norm_add_le _ _).trans ?_
    rw [htr]
    linarith
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  linarith

end QD.M11Interior
