module

public import QD.Proofs.Inputchange.TransferCB

/-!
# Proposition 12.3: one step of the change of `𝒞 = Tᵗ𝓕T`

"Differentiation gives `𝓕̇ = -(1 + τX⁺(1 - S))⁻¹τẊ⁺(1 + τ(1 - S)X⁺)⁻¹`": the finite-difference form is `transfer_sub`
(`𝓕' - 𝓕 = -τA'⁻¹(X' - X)B⁻¹`). With the transfer inverses conjugation bounded (`TransferCB.lean`) and the localized
changes of `X` and `v` (`dX_loc`, `dv_le`), `𝒞' - 𝒞` is localized at the root (`step_real`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The two transfer inverses exist with norm at most `2`. -/
def TSmall (S : Matrix Λ Λ ℝ) (τ : ℝ) (X : Matrix Λ Λ ℂ) : Prop :=
  ‖(τ : ℂ) • (X * (1 - cplx S))‖ ≤ 1 / 2 ∧ ‖(τ : ℂ) • ((1 - cplx S) * X)‖ ≤ 1 / 2

lemma TSmall.mk' {S : Matrix Λ Λ ℝ} {τ : ℝ} {X : Matrix Λ Λ ℂ} (h₁ : ‖(τ : ℂ) • (X * (1 - cplx S))‖ ≤ 1 / 2)
    (h₂ : ‖(τ : ℂ) • ((1 - cplx S) * X)‖ ≤ 1 / 2) : TSmall S τ X :=
  ⟨h₁, h₂⟩

lemma one_add_facts {P : Matrix Λ Λ ℂ} (h : ‖P‖ ≤ 1 / 2) : IsUnit (1 + P) ∧ ‖(1 + P)⁻¹‖ ≤ 2 := by
  have h1 : ‖(1 : Matrix Λ Λ ℂ)⁻¹‖ ≤ 1 := by rw [inv_one]; exact QD.Lib.Approx.norm_one_le
  have k := inv_add_facts 1 P isUnit_one h1 h (by norm_num)
  exact ⟨k.1, k.2.1.trans_eq (by norm_num)⟩

lemma TSmall.facts {S : Matrix Λ Λ ℝ} {τ : ℝ} {X : Matrix Λ Λ ℂ} (h : TSmall S τ X) :
    (IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧ ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ 2) ∧
      IsUnit (1 + (τ : ℂ) • ((1 - cplx S) * X)) ∧ ‖(1 + (τ : ℂ) • ((1 - cplx S) * X))⁻¹‖ ≤ 2 :=
  ⟨one_add_facts h.1, one_add_facts h.2⟩

/-- **The change of the transfer matrix**: `𝓕' - 𝓕 = -τA'⁻¹(X' - X)B⁻¹`. -/
lemma transfer_sub (S : Matrix Λ Λ ℝ) (τ : ℝ) {X X' : Matrix Λ Λ ℂ} (hA : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))))
    (hA' : IsUnit (1 + (τ : ℂ) • (X' * (1 - cplx S)))) (hB : IsUnit (1 + (τ : ℂ) • ((1 - cplx S) * X))) :
    transfer S τ X' - transfer S τ X =
      -((τ : ℂ) • ((1 + (τ : ℂ) • (X' * (1 - cplx S)))⁻¹ * (X' - X) * (1 + (τ : ℂ) • ((1 - cplx S) * X))⁻¹)) := by
  set A := 1 + (τ : ℂ) • (X * (1 - cplx S))
  set A' := 1 + (τ : ℂ) • (X' * (1 - cplx S))
  set B := 1 + (τ : ℂ) • ((1 - cplx S) * X)
  have dA := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have dA' := (Matrix.isUnit_iff_isUnit_det A').1 hA'
  have dB := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have hXB : X * B = A * X := by
    simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  have hAB : A⁻¹ * X = X * B⁻¹ := by
    calc A⁻¹ * X = A⁻¹ * (X * B) * B⁻¹ := by
          rw [Matrix.mul_assoc A⁻¹, Matrix.mul_assoc X, Matrix.mul_nonsing_inv _ dB, Matrix.mul_one]
      _ = X * B⁻¹ := by rw [hXB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ dA, Matrix.one_mul]
  have hX : X' * B - A' * X = X' - X := by
    simp only [A', B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
    abel
  have key : A'⁻¹ * (X' - X) * B⁻¹ = A'⁻¹ * X' - X * B⁻¹ := by
    rw [← hX]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ dB, Matrix.mul_one, ← Matrix.mul_assoc A'⁻¹ A', Matrix.nonsing_inv_mul _ dA',
      Matrix.one_mul]
  rw [key, transfer, transfer, Matrix.mul_smul, Matrix.mul_smul, ← hAB, smul_sub]
  abel

/-- The algebra of the change of `𝒞`. -/
lemma comparisonC_sub (T T' F F' : Matrix Λ Λ ℂ) :
    comparisonC T' F' - comparisonC T F = (T' - T)ᵀ * F' * T' + Tᵀ * (F' - F) * T' + Tᵀ * (F * (T' - T)) := by
  simp only [comparisonC, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

variable {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ}

lemma small_numbers {J τ : ℝ} (hJ : 4000 ≤ J) (hτ : τ ≤ (J ^ 2)⁻¹) :
    τ * (5 * (64 * J) + 4 * ((J ^ 9)⁻¹ / 2) * (4 * J ^ 6 + 64 * J)) ≤ 1 / 4 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have k1 : 4 * ((J ^ 9)⁻¹ / 2) * (4 * J ^ 6 + 64 * J) ≤ J := by
    rw [show 4 * ((J ^ 9)⁻¹ / 2) * (4 * J ^ 6 + 64 * J) = (8 * J ^ 6 + 128 * J) / J ^ 9 by field_simp; ring,
      div_le_iff₀ (by positivity)]
    have a : J ≤ J ^ 6 := le_self_pow₀ hJ1 (by norm_num)
    have b : (136 : ℝ) ≤ J ^ 4 := by nlinarith [one_le_pow₀ (n := 2) hJ1]
    have e : J * J ^ 9 = J ^ 4 * J ^ 6 := by ring
    rw [e]
    nlinarith [pow_pos hJ0 6]
  have k2 : τ * (5 * (64 * J) + 4 * ((J ^ 9)⁻¹ / 2) * (4 * J ^ 6 + 64 * J)) ≤ (J ^ 2)⁻¹ * (321 * J) := by
    refine mul_le_mul hτ (by linarith) ?_ (by positivity)
    have : 0 ≤ 4 * ((J ^ 9)⁻¹ / 2) * (4 * J ^ 6 + 64 * J) := by positivity
    linarith
  refine k2.trans ?_
  rw [show (J ^ 2)⁻¹ * (321 * J) = 321 / J by field_simp, div_le_iff₀ hJ0]
  linarith

/-- **The transfer inverses at an old pair are conjugation bounded.** -/
lemma Old.transfer_inv_cb (hM : 0 < M) (hS : WalkFacts S) (hJ : 4000 ≤ J) {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ}
    (h₁ : Old H S J z₁ g₁) (h₂ : Old H S J z₂ g₂) (hκ2 : Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (J ^ 2)⁻¹)
    (hT : TSmall S τ (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ)) :
    CB ((J ^ 9)⁻¹ / 2) 4 (1 + (τ : ℂ) •
        (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ * (1 - cplx S)))⁻¹ ∧
      CB ((J ^ 9)⁻¹ / 2) 4 (1 + (τ : ℂ) •
        ((1 - cplx S) * twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ))⁻¹ := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hκ1 : (J ^ 9)⁻¹ / 2 ≤ 1 := by
    have : (J ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
    linarith
  have hX : ‖twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ‖ ≤ 4 * J ^ 6 := by
    refine (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    have := mul_le_mul (h₁.norm_res_le hS hJ1) (h₂.norm_res_le hS hJ1) (norm_nonneg _) (by positivity)
    linarith
  have k := transfer_cb hS (by positivity) hκ1 hκ2 hτ0 (by positivity) hX
    (fun o => (h₁.twoRes_defect hM hS hJ h₂ o).1) (fun o => (h₁.twoRes_defect hM hS hJ h₂ o).2)
    (small_numbers hJ hτ)
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hT.facts
  exact ⟨k.1 a1 a2, k.2 b1 b2⟩

/-- `𝓕` at an old pair is conjugation bounded. -/
lemma cb_transfer {X : Matrix Λ Λ ℂ} {κ τ c : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hc : 0 ≤ c) (hX : CB κ c X)
    (hA : CB κ 4 (1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹) : CB κ (1 + 4 * c) (transfer S τ X) := by
  rw [transfer]
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]
  refine ((cb_one κ).sub (hA.mul (hX.smul (τ : ℂ)))).mono ?_
  rw [hτn]
  have := mul_le_mul_of_nonneg_right hτ1 hc
  linarith

/-- **One step of the telescoping at a real parameter: `𝒞(k+1) - 𝒞(k)` is localized at the root.** -/
theorem step_real (hM : 0 < M) (hS : WalkFacts S) (hJ : 4000 ≤ J)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z₁ z₂ : ℂ} {g₁ g₂ g₁' g₂' : Λ → ℂ}
    (o₁ : Old H S J z₁ g₁) (o₂ : Old H S J z₂ g₂) (o₁' : Old H' S J z₁ g₁') (o₂' : Old H' S J z₂ g₂')
    {o : Λ} {V : ℝ} (hV : 0 ≤ V)
    (d₁ : ∀ x, ‖g₁' x - g₁ x‖ ≤ J ^ 43 * V * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 o.1)))
    (d₂ : ∀ x, ‖g₂' x - g₂ x‖ ≤ J ^ 43 * V * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 o.1)))
    (l₁ : OLoc ((J ^ 9)⁻¹ / 2) o (J ^ 48 * V)
      (shiftedResolvent H' S (timeOf J) z₁ g₁' - shiftedResolvent H S (timeOf J) z₁ g₁))
    (l₂ : OLoc ((J ^ 9)⁻¹ / 2) o (J ^ 48 * V)
      (shiftedResolvent H' S (timeOf J) z₂ g₂' - shiftedResolvent H S (timeOf J) z₂ g₂))
    (𝒢 : Finpartition Λ) (hb : Real.exp (2 * ((J ^ 9)⁻¹ / 2) * M3.gridDiameter 𝒢) ≤ 2)
    (hκ2 : Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ (J ^ 2)⁻¹) {vs : ℂ} {Cc : ℝ}
    (hCc : 1 ≤ Cc) (hc : ‖(τ : ℂ) / (0 + τ * vs)‖ ≤ Cc) (hvs : ‖vs‖ ≤ 1)
    (t : TSmall S τ (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ))
    (t' : TSmall S τ (twoRes (shiftedResolvent H' S (timeOf J) z₁ g₁') (shiftedResolvent H' S (timeOf J) z₂ g₂')ᴴ)) :
    SLoc ((J ^ 9)⁻¹ / 2) o (21000 * Cc ^ 2 * J ^ 63 * V)
      (comparisonC (transformT (cellAverage 𝒢) τ 0 vs (traceGap g₁' fun y => conj (g₂' y)))
          (transfer S τ (twoRes (shiftedResolvent H' S (timeOf J) z₁ g₁') (shiftedResolvent H' S (timeOf J) z₂ g₂')ᴴ)) -
        comparisonC (transformT (cellAverage 𝒢) τ 0 vs (traceGap g₁ fun y => conj (g₂ y)))
          (transfer S τ (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ))) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hτ1 : τ ≤ 1 := hτ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hJ1))
  set κ : ℝ := (J ^ 9)⁻¹ / 2 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set X := twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ with hXdef
  set X' := twoRes (shiftedResolvent H' S (timeOf J) z₁ g₁') (shiftedResolvent H' S (timeOf J) z₂ g₂')ᴴ with hX'def
  set T := transformT (cellAverage 𝒢) τ 0 vs (traceGap g₁ fun y => conj (g₂ y)) with hTdef
  set T' := transformT (cellAverage 𝒢) τ 0 vs (traceGap g₁' fun y => conj (g₂' y)) with hT'def
  set c : ℂ := (τ : ℂ) / (0 + τ * vs)
  set L : ℝ := 17 * Cc * J ^ 6 with hLdef
  have hJ6 : 1 ≤ J ^ 6 := one_le_pow₀ hJ1
  have hL1 : 2 ≤ L := by nlinarith
  have hLT : 1 + Cc * (3 * J ^ 3 * 2) ≤ L := by
    have h36 : Cc * J ^ 3 ≤ Cc * J ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by linarith)
    have h1 : 1 ≤ Cc * J ^ 6 := one_le_mul_of_one_le_of_one_le hCc hJ6
    rw [hLdef]
    linarith
  have hb' : Real.exp (κ * M3.gridDiameter 𝒢) ≤ 2 :=
    le_trans (Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg (M3.gridDiameter 𝒢) : (0 : ℝ) ≤ _)])) hb
  have cQ : CB κ 2 (cellAverage 𝒢) := (cb_cellAverage 𝒢 hκ).mono hb'
  have cT : ∀ {g₁ g₂ : Λ → ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, Old H S J z₁ g₁ → Old H S J z₂ g₂ →
      CB κ L (transformT (cellAverage 𝒢) τ 0 vs (traceGap g₁ fun y => conj (g₂ y))) := fun a b => by
    have h := (cb_one κ).add (cb_transformT_sub hκ (by norm_num) cQ hc (by positivity) (a.v_sub_le b hS hJ1 hvs))
    rw [add_sub_cancel] at h
    exact h.mono hLT
  have cF : CB κ (33 * J ^ 6) (transfer S τ X) :=
    (cb_transfer hτ0 hτ1 (by positivity) (cb_res_pair hM hS hJ o₁ o₂) (o₁.transfer_inv_cb hM hS hJ o₂ hκ2 hτ0 hτ t).1).mono
      (by nlinarith)
  have cF' : CB κ (33 * J ^ 6) (transfer S τ X') :=
    (cb_transfer hτ0 hτ1 (by positivity) (cb_res_pair hM hS hJ o₁' o₂')
      (o₁'.transfer_inv_cb hM hS hJ o₂' hκ2 hτ0 hτ t').1).mono (by nlinarith)
  have cA' := (o₁'.transfer_inv_cb hM hS hJ o₂' hκ2 hτ0 hτ t').1
  have cB := (o₁.transfer_inv_cb hM hS hJ o₂ hκ2 hτ0 hτ t).2
  -- the localized factors
  have dv : ∀ x, ‖((traceGap g₁' fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y)) x‖ ≤
      J ^ 43 * V * Real.exp (-(2 * κ * supDist x.1 o.1)) := fun x => by
    rw [hκdef, show 2 * ((J ^ 9)⁻¹ / 2) = (J ^ 9)⁻¹ by ring]
    exact dv_le d₁ d₂ x
  have hdv := sLoc_diagonal (by positivity) o dv
  have hδT : SLoc κ o (‖c‖ * (J ^ 43 * V * 2)) (T' - T) := by
    rw [hTdef, hT'def, transformT_sub]
    exact (hdv.mul_right (cQ.right o)).smul c
  have hdX := dX_loc hM hS hJ1 o₁ o₂' l₁ l₂ (by positivity)
  have hδF : SLoc κ o (τ * (4 * (4 * J ^ 3 * (J ^ 48 * V)) * 4)) (transfer S τ X' - transfer S τ X) := by
    obtain ⟨⟨a1, -⟩, b1, -⟩ := t.facts
    obtain ⟨⟨a1', -⟩, -, -⟩ := t'.facts
    rw [transfer_sub S τ a1 a1' b1]
    have h := ((hdX.mul_left (cA'.left o)).mul_right (cB.right o)).smul (τ : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hτ0] at h
    have h' := h.smul (-1 : ℂ)
    rwa [norm_neg, norm_one, one_mul, neg_one_smul] at h'
  have t1 := ((hδT.transpose.mul_right (cF'.right o)).mul_right ((cT o₁' o₂').right o))
  have t2 := ((hδF.mul_left ((cT o₁ o₂).transpose.left o)).mul_right ((cT o₁' o₂').right o))
  have t3 := ((hδT.mul_left (cF.left o)).mul_left ((cT o₁ o₂).transpose.left o))
  rw [comparisonC_sub]
  refine ((t1.add t2).add t3).mono ?_
  have hcC : ‖c‖ ≤ Cc := hc
  have hJ3 : J ^ 3 * J ^ 48 ≤ J ^ 63 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hJ1 (by norm_num)
  have hJ55 : J ^ 43 * J ^ 6 * J ^ 6 ≤ J ^ 63 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hJ1 (by norm_num)
  have hJ12 : J ^ 6 * J ^ 6 * (J ^ 3 * J ^ 48) ≤ J ^ 63 := by
    exact (by ring : J ^ 6 * J ^ 6 * (J ^ 3 * J ^ 48) = J ^ 63).le
  have e1 : ‖c‖ * (J ^ 43 * V * 2) * (33 * J ^ 6) * L ≤ 1122 * Cc ^ 2 * J ^ 63 * V := by
    have : ‖c‖ * (J ^ 43 * V * 2) * (33 * J ^ 6) * L = 1122 * (‖c‖ * Cc) * (J ^ 43 * J ^ 6 * J ^ 6) * V := by
      rw [hLdef]; ring
    rw [this]
    have a : ‖c‖ * Cc ≤ Cc ^ 2 := by nlinarith [norm_nonneg c]
    have := mul_le_mul a hJ55 (by positivity) (by positivity)
    nlinarith
  have e2 : L * (τ * (4 * (4 * J ^ 3 * (J ^ 48 * V)) * 4)) * L ≤ 18496 * Cc ^ 2 * J ^ 63 * V := by
    have : L * (τ * (4 * (4 * J ^ 3 * (J ^ 48 * V)) * 4)) * L =
        18496 * Cc ^ 2 * τ * (J ^ 6 * J ^ 6 * (J ^ 3 * J ^ 48)) * V := by rw [hLdef]; ring
    rw [this]
    have := mul_le_mul hτ1 hJ12 (by positivity) zero_le_one
    have h0 : 0 ≤ 18496 * Cc ^ 2 * V := by positivity
    nlinarith
  have e3 : L * (33 * J ^ 6 * (‖c‖ * (J ^ 43 * V * 2))) ≤ 1122 * Cc ^ 2 * J ^ 63 * V := by
    have : L * (33 * J ^ 6 * (‖c‖ * (J ^ 43 * V * 2))) = ‖c‖ * (J ^ 43 * V * 2) * (33 * J ^ 6) * L := by ring
    rw [this]
    exact e1
  have h0 : 0 ≤ Cc ^ 2 * J ^ 63 * V := by positivity
  linarith

end QD.Inputchange
