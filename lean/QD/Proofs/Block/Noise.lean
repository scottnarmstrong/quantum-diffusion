module

public import QD.Proofs.Block.Estimates

/-!
# The martingale coefficient of the block test, summed over the splits

Source: proof of Lemma 8.20: one split contributes at most `C M⁻¹ 25 R⁴h² υ^{2-ϑ_{k₁}-ϑ_{k₃}} 𝖻^{ϑ_{k₁}+ϑ_{k₃}}`;
when `ϑ_{k₁} + ϑ_{k₃} ≤ 1` this is at most `C M⁻¹ R⁴h² υ𝖻`, and otherwise (mixed splits with jumps) at most `C M⁻¹ R⁴h² 𝖻²`,
with total coefficient `C_q L^{-10}`; the splits are summed in amplitude.
-/

public section

open scoped Matrix

namespace QD.Block

open QD.Lib QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The splits `k₁ + k₂ + k₃ = k`, indexed by `(k₁, k₂)`. -/
@[expose] def splits (k : Fin 3 → ℕ) : Finset ((_ : Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  (Finset.Iic k).sigma fun j₁ => Finset.Iic (k - j₁)

/-- A split is pure if one of its parts is `k`. -/
@[expose] def IsPure (k : Fin 3 → ℕ) (t : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ)) : Prop :=
  t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k

/-- The bound for the sum over the directions of the squared martingale coefficients of `u^*(G V_ι G)^{(k)}_{xy}u'`. -/
lemma noise_core {κ : Type*} [Fintype κ] {γ : ℕ → ℝ} (hγ : ∀ j, 1 ≤ γ j) (S : Matrix Λ Λ ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (V : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hbr : ∀ (j : Fin 3 → ℕ) (v w : Λ × Fin M → ℂ), ∑ ι, ‖(Matrix.vecMulVec v w * orbDisplaceNorm γ j (V ι)).trace‖ ^ 2 ≤
      Cb * (γ (multiIndexAbs j) ^ 2)⁻¹ * (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec v w) y x) ^ 2)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) (x y : Λ) (u u' : Fin M → ℂ)
    (θ : (Fin 3 → ℕ) → ℝ) (hθ : ∀ j, 0 ≤ θ j ∧ θ j ≤ 1) {υ b A : ℝ} (hυ : 0 < υ) (hυb : υ ≤ b)
    (hcol : ∀ j ≤ k, √(∑ z, M3.columnWeight (orbDisplaceNorm γ j G) y u' z ^ 2) ≤ A * (υ ^ (1 - θ j) * b ^ θ j))
    (hcol' : ∀ j ≤ k, √(∑ z, M3.columnWeight (orbDisplaceNorm γ j G)ᴴ x u z ^ 2) ≤ A * (υ ^ (1 - θ j) * b ^ θ j))
    {Cc ε : ℝ} (hthree : ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁), splitCoeff γ j₁ j₂ (k - j₁ - j₂) ≤ Cc) :
    ((∀ t ∈ splits k, θ (k - t.1 - t.2) + θ t.1 ≤ 1) →
      ∑ ι, ‖star u ⬝ᵥ (block (orbDisplaceNorm γ k (G * V ι * G)) x y *ᵥ u')‖ ^ 2 ≤
        Cc ^ 2 * (Cb * (M : ℝ)⁻¹ * A ^ 2 * (υ * b))) ∧
    ((∀ t ∈ splits k, IsPure k t → θ (k - t.1 - t.2) + θ t.1 ≤ 1) →
      (∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁),
        (if j₁ = k ∨ j₂ = k ∨ k - j₁ - j₂ = k then 0 else splitCoeff γ j₁ j₂ (k - j₁ - j₂))) ≤ Cc * ε →
      ∑ ι, ‖star u ⬝ᵥ (block (orbDisplaceNorm γ k (G * V ι * G)) x y *ᵥ u')‖ ^ 2 ≤
        2 * (Cc ^ 2 * (Cb * (M : ℝ)⁻¹ * A ^ 2 * (υ * b))) + 2 * ((Cc * ε) ^ 2 * (Cb * (M : ℝ)⁻¹ * A ^ 2 * b ^ 2))) := by
  have hγ0 : ∀ j, 0 < γ j := fun j => one_pos.trans_le (hγ j)
  have hb : 0 < b := hυ.trans_le hυb
  set c : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ := fun t => splitCoeff γ t.1 t.2 (k - t.1 - t.2) with hc
  set T : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → κ → ℂ := fun t ι =>
    (Matrix.vecMulVec (orbDisplaceNorm γ (k - t.1 - t.2) G *ᵥ fibre y u')
      (star ((orbDisplaceNorm γ t.1 G)ᴴ *ᵥ fibre x u)) * orbDisplaceNorm γ t.2 (V ι)).trace with hT
  set K : ℝ := Cb * (M : ℝ)⁻¹ * A ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set L : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ := fun t =>
    K * (υ ^ (1 - θ (k - t.1 - t.2)) * b ^ θ (k - t.1 - t.2) * (υ ^ (1 - θ t.1) * b ^ θ t.1)) with hL
  have hc0 : ∀ t ∈ splits k, 0 ≤ c t := fun t _ => Lib.splitCoeff_nonneg hγ0 _ _ _
  have hmem : ∀ t ∈ splits k, t.1 ≤ k ∧ k - t.1 - t.2 ≤ k := by
    intro t ht
    simp only [splits, Finset.mem_sigma, Finset.mem_Iic] at ht
    exact ⟨ht.1, tsub_le_self.trans tsub_le_self⟩
  have hTL : ∀ t ∈ splits k, ∑ ι, ‖T t ι‖ ^ 2 ≤ L t := by
    intro t ht
    have h := split_bound hγ S hsymm hnn hrow V hCb hbr (orbDisplaceNorm γ (k - t.1 - t.2) G)
      (orbDisplaceNorm γ t.1 G)ᴴ t.2 x y u u' (hcol _ (hmem t ht).2) (hcol' _ (hmem t ht).1)
    refine h.trans (le_of_eq ?_)
    simp only [hL, hK]
    ring
  have hLle : ∀ t ∈ splits k, L t ≤ K * b ^ 2 ∧ (θ (k - t.1 - t.2) + θ t.1 ≤ 1 → L t ≤ K * (υ * b)) := by
    intro t _
    have h := interp_pair_le hυ hυb (hθ (k - t.1 - t.2)).1 (hθ (k - t.1 - t.2)).2 (hθ t.1).1 (hθ t.1).2
    exact ⟨mul_le_mul_of_nonneg_left h.1 hK0, fun h' => mul_le_mul_of_nonneg_left (h.2 h') hK0⟩
  have hQ : ∑ ι, ‖star u ⬝ᵥ (block (orbDisplaceNorm γ k (G * V ι * G)) x y *ᵥ u')‖ ^ 2 =
      ∑ ι, ‖∑ t ∈ splits k, (c t : ℂ) * T t ι‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [dot_block_split hγ0, splits, Finset.sum_sigma']
  have hsum : ∑ t ∈ splits k, c t ≤ Cc := by
    rw [splits, Finset.sum_sigma]
    exact hthree
  have hsum0 : 0 ≤ ∑ t ∈ splits k, c t := Finset.sum_nonneg hc0
  refine ⟨fun hall => ?_, fun hpure hmixed => ?_⟩
  · rw [hQ]
    refine (sum_norm_sum_sq_le (splits k) c hc0 T L hTL).trans ?_
    have h1 : ∑ t ∈ splits k, c t * L t ≤ (∑ t ∈ splits k, c t) * (K * (υ * b)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ((hLle t ht).2 (hall t ht)) (hc0 t ht)
    calc (∑ t ∈ splits k, c t) * ∑ t ∈ splits k, c t * L t
        ≤ (∑ t ∈ splits k, c t) * ((∑ t ∈ splits k, c t) * (K * (υ * b))) := mul_le_mul_of_nonneg_left h1 hsum0
      _ = (∑ t ∈ splits k, c t) ^ 2 * (K * (υ * b)) := by ring
      _ ≤ Cc ^ 2 * (K * (υ * b)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsum0 hsum 2) (by positivity)
  · classical
    set p : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ := fun t => if IsPure k t then c t else 0 with hp
    set q : (_ : Fin 3 → ℕ) × (Fin 3 → ℕ) → ℝ := fun t => if IsPure k t then 0 else c t with hq
    have hp0 : ∀ t ∈ splits k, 0 ≤ p t := fun t ht => by
      simp only [hp]
      split_ifs
      · exact hc0 t ht
      · exact le_rfl
    have hq0 : ∀ t ∈ splits k, 0 ≤ q t := fun t ht => by
      simp only [hq]
      split_ifs
      · exact le_rfl
      · exact hc0 t ht
    have hpq : ∀ t, p t + q t = c t := fun t => by
      simp only [hp, hq]
      split_ifs <;> ring
    have hQ' : ∑ ι, ‖∑ t ∈ splits k, (c t : ℂ) * T t ι‖ ^ 2 =
        ∑ ι, ‖∑ t ∈ splits k, ((p t + q t : ℝ) : ℂ) * T t ι‖ ^ 2 := by
      simp only [hpq]
    rw [hQ, hQ']
    refine (sum_norm_sum_sq_le_two (splits k) p q hp0 hq0 T L hTL).trans ?_
    have hpsum : ∑ t ∈ splits k, p t ≤ Cc := by
      refine le_trans (Finset.sum_le_sum fun t ht => ?_) hsum
      simp only [hp]
      split_ifs
      · exact le_rfl
      · exact hc0 t ht
    have hqsum : ∑ t ∈ splits k, q t ≤ Cc * ε := by
      refine le_trans (le_of_eq ?_) hmixed
      rw [splits, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      simp only [hq, IsPure, hc]
    have hp1 : ∑ t ∈ splits k, p t * L t ≤ (∑ t ∈ splits k, p t) * (K * (υ * b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht => ?_
      simp only [hp]
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left ((hLle t ht).2 (hpure t ht h)) (hc0 t ht)
      · simp
    have hq1 : ∑ t ∈ splits k, q t * L t ≤ (∑ t ∈ splits k, q t) * (K * b ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hLle t ht).1 (hq0 t ht)
    have hP0 := Finset.sum_nonneg hp0
    have hQ0 := Finset.sum_nonneg hq0
    have e1 : (∑ t ∈ splits k, p t) * ∑ t ∈ splits k, p t * L t ≤ Cc ^ 2 * (K * (υ * b)) := by
      calc (∑ t ∈ splits k, p t) * ∑ t ∈ splits k, p t * L t
          ≤ (∑ t ∈ splits k, p t) * ((∑ t ∈ splits k, p t) * (K * (υ * b))) := mul_le_mul_of_nonneg_left hp1 hP0
        _ = (∑ t ∈ splits k, p t) ^ 2 * (K * (υ * b)) := by ring
        _ ≤ Cc ^ 2 * (K * (υ * b)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hpsum 2) (by positivity)
    have e2 : (∑ t ∈ splits k, q t) * ∑ t ∈ splits k, q t * L t ≤ (Cc * ε) ^ 2 * (K * b ^ 2) := by
      calc (∑ t ∈ splits k, q t) * ∑ t ∈ splits k, q t * L t
          ≤ (∑ t ∈ splits k, q t) * ((∑ t ∈ splits k, q t) * (K * b ^ 2)) := mul_le_mul_of_nonneg_left hq1 hQ0
        _ = (∑ t ∈ splits k, q t) ^ 2 * (K * b ^ 2) := by ring
        _ ≤ (Cc * ε) ^ 2 * (K * b ^ 2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ0 hqsum 2) (by positivity)
    linarith

end QD.Block
