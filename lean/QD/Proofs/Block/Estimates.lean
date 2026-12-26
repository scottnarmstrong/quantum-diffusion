module

public import QD.Proofs.Block.Algebra
public import QD.Lib.Split
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Estimates for the block test: one split of the martingale coefficient, and the sum over the splits

Source: proof of Lemma 8.20 ("By (6.13), `u^*B_ιu' = -𝖻⁻¹∑ c(k₁,k₂,k₃) Tr V^{(k₂)}_ι u₃u₁^*` …; by the rank-one
bound of (6.18), the Cauchy–Schwarz inequality and (8.19), one split contributes at most …").
-/

public section

open scoped Matrix

namespace QD.Block

open QD.Lib QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `∑_{x,y} S_{xy} a_y b_x ≤ ‖a‖₂‖b‖₂` for a symmetric stochastic `S`. -/
lemma sum_walk_mul_le (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y)
    (hrow : ∀ x, ∑ y, S x y = 1) (a b : Λ → ℝ) {A B : ℝ} (hA : √(∑ y, a y ^ 2) ≤ A) (hB : √(∑ x, b x ^ 2) ≤ B) :
    ∑ x, ∑ y, S x y * (a y * b x) ≤ A * B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Λ × Λ => √(S p.1 p.2) * a p.2)
    (fun p : Λ × Λ => √(S p.1 p.2) * b p.1)
  have e1 : ∑ p : Λ × Λ, (√(S p.1 p.2) * a p.2) * (√(S p.1 p.2) * b p.1) = ∑ x, ∑ y, S x y * (a y * b x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have := Real.mul_self_sqrt (hnn x y)
    linear_combination (a y * b x) * this
  have e2 : ∑ p : Λ × Λ, (√(S p.1 p.2) * a p.2) ^ 2 = ∑ y, a y ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mul_pow, Real.sq_sqrt (hnn _ _), ← Finset.sum_mul]
    rw [show ∑ x, S x y = 1 by simpa [hsymm _ y] using hrow y, one_mul]
  have e3 : ∑ p : Λ × Λ, (√(S p.1 p.2) * b p.1) ^ 2 = ∑ x, b x ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_pow, Real.sq_sqrt (hnn _ _), ← Finset.sum_mul]
    rw [hrow x, one_mul]
  rw [e1, e2, e3] at hcs
  have hA0 : 0 ≤ A := (Real.sqrt_nonneg _).trans hA
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  calc ∑ x, ∑ y, S x y * (a y * b x) ≤ √((∑ x, ∑ y, S x y * (a y * b x)) ^ 2) :=
        (le_abs_self _).trans (Real.sqrt_sq_eq_abs _).ge
    _ ≤ √((∑ y, a y ^ 2) * ∑ x, b x ^ 2) := Real.sqrt_le_sqrt hcs
    _ = √(∑ y, a y ^ 2) * √(∑ x, b x ^ 2) := Real.sqrt_mul (by positivity) _
    _ ≤ A * B := mul_le_mul hA hB (Real.sqrt_nonneg _) hA0

/-- The same with the coefficients cut into two nonnegative parts. -/
lemma sum_norm_sum_sq_le_two {β κ : Type*} [Fintype κ] (s : Finset β) (p q : β → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (T : β → κ → ℂ) (L : β → ℝ) (hL : ∀ i ∈ s, ∑ ι, ‖T i ι‖ ^ 2 ≤ L i) :
    ∑ ι, ‖∑ i ∈ s, ((p i + q i : ℝ) : ℂ) * T i ι‖ ^ 2 ≤
      2 * ((∑ i ∈ s, p i) * ∑ i ∈ s, p i * L i) + 2 * ((∑ i ∈ s, q i) * ∑ i ∈ s, q i * L i) := by
  have hsplit : ∀ ι, ‖∑ i ∈ s, ((p i + q i : ℝ) : ℂ) * T i ι‖ ^ 2 ≤
      2 * ‖∑ i ∈ s, (p i : ℂ) * T i ι‖ ^ 2 + 2 * ‖∑ i ∈ s, (q i : ℂ) * T i ι‖ ^ 2 := by
    intro ι
    have e : ∑ i ∈ s, ((p i + q i : ℝ) : ℂ) * T i ι = ∑ i ∈ s, (p i : ℂ) * T i ι + ∑ i ∈ s, (q i : ℂ) * T i ι := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e]
    have h1 := norm_add_le (∑ i ∈ s, (p i : ℂ) * T i ι) (∑ i ∈ s, (q i : ℂ) * T i ι)
    have h2 := norm_nonneg (∑ i ∈ s, ((p i + q i : ℝ) : ℂ) * T i ι)
    nlinarith [norm_nonneg (∑ i ∈ s, (p i : ℂ) * T i ι), norm_nonneg (∑ i ∈ s, (q i : ℂ) * T i ι),
      norm_nonneg (∑ i ∈ s, (p i : ℂ) * T i ι + ∑ i ∈ s, (q i : ℂ) * T i ι),
      sq_nonneg (‖∑ i ∈ s, (p i : ℂ) * T i ι‖ - ‖∑ i ∈ s, (q i : ℂ) * T i ι‖)]
  refine (Finset.sum_le_sum fun ι _ => hsplit ι).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have := sum_norm_sum_sq_le s p hp T L hL
  have := sum_norm_sum_sq_le s q hq T L hL
  linarith

/-- `υ^{1-ϑ₁}𝖻^{ϑ₁} υ^{1-ϑ₃}𝖻^{ϑ₃} ≤ 𝖻²`, and `≤ υ𝖻` when `ϑ₁ + ϑ₃ ≤ 1`. -/
lemma interp_pair_le {υ b θ₁ θ₃ : ℝ} (hυ : 0 < υ) (hυb : υ ≤ b) (h1 : 0 ≤ θ₁) (h1' : θ₁ ≤ 1) (h3 : 0 ≤ θ₃)
    (h3' : θ₃ ≤ 1) :
    υ ^ (1 - θ₁) * b ^ θ₁ * (υ ^ (1 - θ₃) * b ^ θ₃) ≤ b ^ 2 ∧
      (θ₁ + θ₃ ≤ 1 → υ ^ (1 - θ₁) * b ^ θ₁ * (υ ^ (1 - θ₃) * b ^ θ₃) ≤ υ * b) := by
  have hb : 0 < b := hυ.trans_le hυb
  have key : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → υ ^ (1 - θ) * b ^ θ ≤ b := by
    intro θ _ hθ'
    calc υ ^ (1 - θ) * b ^ θ ≤ b ^ (1 - θ) * b ^ θ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hυ.le hυb (by linarith)) (Real.rpow_nonneg hb.le _)
      _ = b := by rw [← Real.rpow_add hb, sub_add_cancel, Real.rpow_one]
  refine ⟨?_, fun hT => ?_⟩
  · rw [sq]
    exact mul_le_mul (key θ₁ h1 h1') (key θ₃ h3 h3') (by positivity) hb.le
  · have e : υ ^ (1 - θ₁) * b ^ θ₁ * (υ ^ (1 - θ₃) * b ^ θ₃) = υ * (υ ^ (1 - (θ₁ + θ₃)) * b ^ (θ₁ + θ₃)) := by
      rw [Real.rpow_add hb]
      have : υ ^ (1 - θ₁) * υ ^ (1 - θ₃) = υ * υ ^ (1 - (θ₁ + θ₃)) := by
        rw [← Real.rpow_add hυ, ← Real.rpow_one_add' hυ.le (by linarith)]
        ring_nf
      linear_combination (b ^ θ₁ * b ^ θ₃) * this
    rw [e]
    exact mul_le_mul_of_nonneg_left (key _ (by linarith) hT) hυ.le

/-- The martingale coefficient of a displaced sandwich, split by (6.13). -/
lemma dot_block_split {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin 3 → ℕ) (A V B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (x y : Λ) (u u' : Fin M → ℂ) :
    star u ⬝ᵥ (block (orbDisplaceNorm γ k (A * V * B)) x y *ᵥ u') =
      ∑ j₁ ∈ Finset.Iic k, ∑ j₂ ∈ Finset.Iic (k - j₁), (splitCoeff γ j₁ j₂ (k - j₁ - j₂) : ℂ) *
        (Matrix.vecMulVec (orbDisplaceNorm γ (k - j₁ - j₂) B *ᵥ fibre y u')
          (star ((orbDisplaceNorm γ j₁ A)ᴴ *ᵥ fibre x u)) * orbDisplaceNorm γ j₂ V).trace := by
  rw [Lib.orbDisplaceNorm_mul_mul hγ, block_sum]
  simp only [block_sum, block_smul, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, dot_block_mul]

/-- One split: `∑_ι |Tr V^{(k₂)}_ι u₃u₁^*|² ≤ C M⁻¹ ‖p^{(k₃)}‖₂ ‖p^{(k₁)}‖₂` (rank-one (6.18), Cauchy–Schwarz). -/
lemma split_bound {κ : Type*} [Fintype κ] {γ : ℕ → ℝ} (hγ : ∀ j, 1 ≤ γ j) (S : Matrix Λ Λ ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (V : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hbr : ∀ (j : Fin 3 → ℕ) (v w : Λ × Fin M → ℂ), ∑ ι, ‖(Matrix.vecMulVec v w * orbDisplaceNorm γ j (V ι)).trace‖ ^ 2 ≤
      Cb * (γ (multiIndexAbs j) ^ 2)⁻¹ * (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec v w) y x) ^ 2)
    (P Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (j : Fin 3 → ℕ) (x y : Λ) (u u' : Fin M → ℂ) {a a' : ℝ}
    (ha : √(∑ z, M3.columnWeight P y u' z ^ 2) ≤ a) (ha' : √(∑ z, M3.columnWeight Q x u z ^ 2) ≤ a') :
    ∑ ι, ‖(Matrix.vecMulVec (P *ᵥ fibre y u') (star (Q *ᵥ fibre x u)) * orbDisplaceNorm γ j (V ι)).trace‖ ^ 2 ≤
      Cb * (M : ℝ)⁻¹ * (a * a') := by
  refine (hbr j _ _).trans ?_
  have hs : ∑ x' : Λ, ∑ y' : Λ, S x' y' * hsNorm (block (Matrix.vecMulVec (P *ᵥ fibre y u')
      (star (Q *ᵥ fibre x u))) y' x') ^ 2 =
      ∑ x' : Λ, ∑ y' : Λ, S x' y' * (M3.columnWeight P y u' y' * M3.columnWeight Q x u x') := by
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hsNorm_block_vecMulVec_sq, fibreNormSq_eq, ← fibreNormSq_eq Q x x' u]
    simp only [Pi.star_apply, norm_star]
  rw [hs]
  have hsum := sum_walk_mul_le S hsymm hnn hrow _ _ ha ha'
  have hnn' : 0 ≤ ∑ x' : Λ, ∑ y' : Λ, S x' y' * (M3.columnWeight P y u' y' * M3.columnWeight Q x u x') :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hnn _ _) (mul_nonneg (by unfold M3.columnWeight M3.euclidNormSq; positivity)
        (by unfold M3.columnWeight M3.euclidNormSq; positivity))
  have hg : (γ (multiIndexAbs j) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hγ _))
  have hM : 0 ≤ (M : ℝ)⁻¹ := by positivity
  calc Cb * (γ (multiIndexAbs j) ^ 2)⁻¹ * (M : ℝ)⁻¹ *
        ∑ x' : Λ, ∑ y' : Λ, S x' y' * (M3.columnWeight P y u' y' * M3.columnWeight Q x u x')
      ≤ Cb * 1 * (M : ℝ)⁻¹ * ∑ x' : Λ, ∑ y' : Λ, S x' y' * (M3.columnWeight P y u' y' * M3.columnWeight Q x u x') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hCb) hM) hnn'
    _ ≤ Cb * (M : ℝ)⁻¹ * (a * a') := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hCb hM)

end QD.Block
