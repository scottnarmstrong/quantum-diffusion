module

public import QD.Proofs.Inputchange.StepReal
public import QD.Proofs.Inputchange.CircSum
public import QD.Proofs.Inputchange.Pairs

/-!
# Proposition 12.3: the relative norm of the change of `𝒞`

`tele_sum` is the summation of `circ_sum` for any sequence of matrices along the chain of bonds: zero sums at every step,
and steps localized at the roots (Lemma 6.8, `M2AnchorFactsClaim`). `real_sum` applies it to `𝒞 = Tᵗ𝓕T` along two
chains (`step_real`), given zero sums of every intermediate `𝒞` and the transfer inverses at every step (`chain_tsmall`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Summation of localized steps with zero sums.** -/
theorem tele_sum (hB : QD.M2Boxes.Stmt) (hA : QD.M2AnchorFactsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ {J : ℝ}, 8000 ≤ J → (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J) → J ≤ n →
      ∀ {τ : ℝ}, 0 < τ → J ≤ τ ^ (-(1 / 2 : ℝ)) → ∀ {a : ℝ}, 0 ≤ a →
      ∀ (Ck : ℕ → Matrix Λ Λ ℂ) {K : ℝ}, 0 ≤ K → (∀ k ≤ (bondList Λ).length, HasZeroSums (Ck k)) →
      (∀ k (hk : k < (bondList Λ).length), SLoc ((J ^ 9)⁻¹ / 2) ((bondList Λ)[k]).1 K (Ck (k + 1) - Ck k)) →
      relNorm (energyForm (walkMatrix c Λ) τ a) (Ck (bondList Λ).length - Ck 0) ≤
        ENNReal.ofReal (C * (10 ^ 7 * J ^ 152) * K) := by
  obtain ⟨C, hC, hbox⟩ := boxes_sum hB hA hc0 hc
  refine ⟨C, hC, fun n Λ hΛ c hcs hdeg J hJ hcard hnJ τ hτ0 hτJ a ha Ck K hK hz hstep => ?_⟩
  classical
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set S := walkMatrix c Λ with hSdef
  have hcn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcs x j)
  have hS : WalkFacts S := walkFacts_walkMatrix hcn hdeg
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcn hdeg
  have hsymm : S.IsSymm := Matrix.IsSymm.ext fun x y => hS.symm y x
  obtain ⟨-, hE⟩ := QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a (show 0 < a + τ by linarith)
  have hfloor : IsEnergyFloor S (energyForm S τ a) J (1 / 2) := by
    have h := QD.Lib.EnergyForm.isEnergyFloor_cfc hsymm hL hτ0 ha hJ0 hτJ
    rwa [← hE] at h
  set N := (bondList Λ).length with hNdef
  set D : ℕ := ⌈J ^ 11⌉₊ with hDdef
  have hD1 : J ^ 11 ≤ (D : ℝ) := Nat.le_ceil _
  have hJ11 : J ≤ J ^ 11 := le_self_pow₀ hJ1 (by norm_num)
  set o : Fin N → Λ := fun i => ((bondList Λ)[i]).1 with hodef
  set Z : Fin N → Matrix Λ Λ ℂ := fun i => Ck (i.1 + 1) - Ck i.1 with hZdef
  have hZ : ∀ i, HasZeroSums (Z i) := fun i => hasZeroSums_sub' (hz _ i.2) (hz _ i.2.le)
  have hloc : ∀ i x y, ‖Z i x y‖ ≤ K * Real.exp (-((J ^ 9)⁻¹ / 2 * supDist x.1 (o i).1 +
      (J ^ 9)⁻¹ / 2 * supDist y.1 (o i).1)) := fun i x y => (hstep i.1 i.2).entry_le x y
  have hsum := hbox n Λ hΛ c hcs hdeg (energyForm S τ a) J hJ0 hfloor D (by linarith) hnJ (Fin N) o
    ((2 * D + 1) ^ 3 * (2 * (D + 1) + 1) ^ 3) (fun x => overlap_le x D) Z hZ K ((J ^ 9)⁻¹ / 2) hK (by positivity) hloc
  have htel : ∑ i, Z i = Ck N - Ck 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Ck (k + 1) - Ck k) N, Finset.sum_range_sub]
  rw [htel] at hsum
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcube := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
  have hn : (n : ℝ) ≤ Fintype.card Λ := by
    rw [hcube]
    push_cast
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; norm_num
    · exact le_self_pow₀ (by exact_mod_cast h0) (by norm_num)
  have hN : ((Fintype.card (Fin N) : ℕ) : ℝ) ≤ (Fintype.card Λ : ℝ) ^ 2 := by
    rw [Fintype.card_fin]
    exact_mod_cast length_bondList_le
  have h := sum_numbers (n := n) (N := Fintype.card (Fin N)) hC.le hJ hK hn hcard hN
  convert h using 3

/-- The comparison matrix `𝒞` at step `k` of the two chains. -/
noncomputable def realAt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (vs : ℂ) (J : ℝ)
    (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (gs₁ gs₂ : ℕ → Λ → ℂ) (k : ℕ) : Matrix Λ Λ ℂ :=
  comparisonC (transformT 𝒬 τ 0 vs (traceGap (gs₁ k) fun y => conj (gs₂ k y)))
    (transfer S τ (twoRes (shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k))
      (shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k))ᴴ))

lemma realAt_eq (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (vs : ℂ) (J : ℝ)
    (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (gs₁ gs₂ : ℕ → Λ → ℂ) (k : ℕ) :
    realAt S 𝒬 τ vs J H V z₁ z₂ gs₁ gs₂ k =
      comparisonC (transformT 𝒬 τ 0 vs (traceGap (gs₁ k) fun y => conj (gs₂ k y)))
        (transfer S τ (twoRes (shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k))
          (shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k))ᴴ)) := by
  rw [realAt]

/-- The transfer inverses persist under a small change of `X`. -/
lemma tsmall_of_near {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {τ : ℝ} (hτ0 : 0 ≤ τ) {X X₀ : Matrix Λ Λ ℂ}
    (h₀ : ‖(τ : ℂ) • (X₀ * (1 - cplx S))‖ ≤ 1 / 4 ∧ ‖(τ : ℂ) • ((1 - cplx S) * X₀)‖ ≤ 1 / 4)
    (hd : τ * ‖X - X₀‖ * 2 ≤ 1 / 4) : TSmall S τ X := by
  have hW : ‖1 - cplx S‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hS.norm, QD.Lib.Approx.norm_one_le (n := Λ)])
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]
  have b1 : ‖(τ : ℂ) • ((X - X₀) * (1 - cplx S))‖ ≤ τ * ‖X - X₀‖ * 2 := by
    rw [norm_smul, hτn, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hW (norm_nonneg _))) hτ0
  have b2 : ‖(τ : ℂ) • ((1 - cplx S) * (X - X₀))‖ ≤ τ * ‖X - X₀‖ * 2 := by
    rw [norm_smul, hτn, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hτ0
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hW (norm_nonneg _)
  refine TSmall.mk' ?_ ?_
  · have e : (τ : ℂ) • (X * (1 - cplx S)) = (τ : ℂ) • (X₀ * (1 - cplx S)) + (τ : ℂ) • ((X - X₀) * (1 - cplx S)) := by
      rw [← smul_add, ← Matrix.add_mul, add_sub_cancel]
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [h₀.1])
  · have e : (τ : ℂ) • ((1 - cplx S) * X) = (τ : ℂ) • ((1 - cplx S) * X₀) + (τ : ℂ) • ((1 - cplx S) * (X - X₀)) := by
      rw [← smul_add, ← Matrix.mul_add, add_sub_cancel]
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [h₀.2])

/-- **The transfer inverses exist along the chains.** -/
lemma chain_tsmall (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {J : ℝ} (hJ64 : 64 ≤ J)
    {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : 27 * ‖V‖ * J ^ 100 ≤ 1) {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ}
    {gs₁ gs₂ : ℕ → Λ → ℂ} (o₁ : Old H S J z₁ g₁) {k : ℕ}
    (h₁ : Old (H + partSum V k) S J z₁ (gs₁ k) ∧
      ‖shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k) - shiftedResolvent H S (timeOf J) z₁ g₁‖ ≤
        27 * J ^ 50 * ‖V‖)
    (h₂ : Old (H + partSum V k) S J z₂ (gs₂ k) ∧
      ‖shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k) - shiftedResolvent H S (timeOf J) z₂ g₂‖ ≤
        27 * J ^ 50 * ‖V‖)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h₀ : ‖(τ : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ *
        (1 - cplx S))‖ ≤ 1 / 4 ∧
      ‖(τ : ℂ) • ((1 - cplx S) *
        twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ)‖ ≤ 1 / 4) :
    TSmall S τ (twoRes (shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k))
      (shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k))ᴴ) := by
  refine tsmall_of_near hS hτ0 h₀ ?_
  have hJ : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have n₂ := h₂.1.norm_res_le hS hJ
  have n₁ := o₁.norm_res_le hS hJ
  have hd := norm_twoRes_sub_le' hM (shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k))
    (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k))ᴴ
    (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ
  rw [Matrix.l2_opNorm_conjTranspose, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at hd
  have hV0 : 0 ≤ ‖V‖ := norm_nonneg V
  have e1 := mul_le_mul h₁.2 n₂ (norm_nonneg _) (by positivity)
  have e2 := mul_le_mul n₁ h₂.2 (norm_nonneg _) (by positivity)
  have hX : ‖twoRes (shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k))
      (shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k))ᴴ -
      twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ‖ ≤
      108 * (J ^ 53 * ‖V‖) := by
    have : 27 * J ^ 50 * ‖V‖ * (2 * J ^ 3) + 2 * J ^ 3 * (27 * J ^ 50 * ‖V‖) = 108 * (J ^ 53 * ‖V‖) := by ring
    linarith
  have h53 : J ^ 53 * ‖V‖ * 216 ≤ 1 / 4 := by
    have a : J ^ 53 ≤ J ^ 100 := pow_le_pow_right₀ hJ (by norm_num)
    have b : J ^ 53 * ‖V‖ ≤ J ^ 100 * ‖V‖ := mul_le_mul_of_nonneg_right a hV0
    have c : J ≤ J ^ 47 := le_self_pow₀ hJ (by norm_num)
    have d : J ^ 53 * ‖V‖ * J ^ 47 = J ^ 100 * ‖V‖ := by ring
    have f : 0 ≤ J ^ 53 * ‖V‖ := mul_nonneg (pow_nonneg hJ0.le _) hV0
    have g := mul_le_mul_of_nonneg_left (hJ64.trans c) f
    nlinarith
  calc τ * ‖_‖ * 2 ≤ 1 * (108 * (J ^ 53 * ‖V‖)) * 2 := by gcongr
    _ ≤ 1 / 4 := by linarith

end QD.Inputchange
