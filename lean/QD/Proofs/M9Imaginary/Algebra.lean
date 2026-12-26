module

public import QD.Lib.MatrixRank
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools

/-!
# Lemma 14.7, Step 2: the resolvent identities and the splitting of the difference

proof of Lemma 14.7. With `Ψ = V - V G V`:

* `psi_identities`: `G = G̃ - G̃ Ψ G̃` and `(1 + V G̃) Ψ = V = Ψ (1 + G̃ V)`;
* `psi_sub`: `Ψ₁ - Ψ₂ = Ψ₁ (G̃₂ - G̃₁) Ψ₂`;
* `split_bound`: with `Ψᵢ = Nᵢ + Fᵢ`, the difference of the two compression formulas is a matrix of small norm plus one of
  rank at most `4a`;
* `imPart_split`: taking imaginary parts.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Imaginary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The two forms of the resolvent identity for `A⁻¹` and `(A - V)⁻¹`. -/
lemma inverse_identities {A V : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit (A - V)) :
    (A - V)⁻¹ - A⁻¹ = (A - V)⁻¹ * V * A⁻¹ ∧ (A - V)⁻¹ - A⁻¹ = A⁻¹ * V * (A - V)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.inv_sub_inv (iff_of_true hB hA), sub_sub_cancel]
  · have h := Matrix.inv_sub_inv (iff_of_true hA hB)
    rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.neg_mul] at h
    rw [← neg_sub, h, neg_neg]

/-- `G = G̃ - G̃ Ψ G̃`, `(1 + V G̃) Ψ = V` and `Ψ (1 + G̃ V) = V`, for `Ψ = V - V G V`. -/
lemma psi_identities {G Gt V : Matrix n n ℂ} (h1 : Gt - G = Gt * V * G) (h2 : Gt - G = G * V * Gt) :
    G = Gt - Gt * (V - V * G * V) * Gt ∧ (1 + V * Gt) * (V - V * G * V) = V ∧
      (V - V * G * V) * (1 + Gt * V) = V := by
  refine ⟨?_, ?_, ?_⟩
  · have h : Gt * (V - V * G * V) * Gt = Gt - G := by
      calc Gt * (V - V * G * V) * Gt = Gt * V * (Gt - G * V * Gt) := by noncomm_ring
        _ = Gt * V * G := by rw [← h2, sub_sub_cancel]
        _ = Gt - G := h1.symm
    rw [h, sub_sub_cancel]
  · have h : (1 + V * Gt) * (V - V * G * V) = V - V * (G - Gt + Gt * V * G) * V := by noncomm_ring
    rw [h, ← h1, sub_add_sub_cancel, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  · have h : (V - V * G * V) * (1 + Gt * V) = V - V * (G - Gt + G * V * Gt) * V := by noncomm_ring
    rw [h, ← h2, sub_add_sub_cancel, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- `Ψ₁ - Ψ₂ = Ψ₁ (G̃₂ - G̃₁) Ψ₂`. -/
lemma psi_sub {Ψ₁ Ψ₂ Gt₁ Gt₂ V : Matrix n n ℂ} (h1 : Ψ₁ * (1 + Gt₁ * V) = V) (h2 : (1 + V * Gt₂) * Ψ₂ = V) :
    Ψ₁ - Ψ₂ = Ψ₁ * (Gt₂ - Gt₁) * Ψ₂ := by
  have e1 : (1 - Ψ₁ * Gt₁) * V = Ψ₁ := by
    have h := h1
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc] at h
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact sub_eq_of_eq_add h.symm
  have e2 : V * (1 - Gt₂ * Ψ₂) = Ψ₂ := by
    have h := h2
    rw [Matrix.add_mul, Matrix.one_mul] at h
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    exact sub_eq_of_eq_add h.symm
  have e3 : (1 - Ψ₁ * Gt₁) * Ψ₂ = Ψ₁ * (1 - Gt₂ * Ψ₂) := by
    conv_lhs => rw [← e2]
    rw [← Matrix.mul_assoc, e1]
  have e4 : Ψ₁ * (Gt₂ - Gt₁) * Ψ₂ = (1 - Ψ₁ * Gt₁) * Ψ₂ - Ψ₁ * (1 - Gt₂ * Ψ₂) + (Ψ₁ - Ψ₂) := by noncomm_ring
  rw [e4, e3, sub_self, zero_add]

omit [DecidableEq n] in
lemma rank_sandwich_le (A F B : Matrix n n ℂ) : (A * F * B).rank ≤ F.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The difference of the two compression formulas (proof of Lemma 14.7): expand the difference of the middle factors before
splitting
them. -/
lemma split_bound {L₁ L₂ R₁ R₂ Δ Ψ₁ Ψ₂ N₁ N₂ F₁ F₂ D₀ : Matrix n n ℂ} {a : ℕ} {β ε ν : ℝ}
    (hΨ₁ : Ψ₁ = N₁ + F₁) (hΨ₂ : Ψ₂ = N₂ + F₂) (hΔ : Ψ₂ - Ψ₁ = -(Ψ₁ * Δ * Ψ₂)) (hF₁ : F₁.rank ≤ a) (hF₂ : F₂.rank ≤ a)
    (hL₁ : ‖L₁‖ ≤ β) (hR₂ : ‖R₂‖ ≤ β) (hL : ‖L₂ - L₁‖ ≤ ε) (hR : ‖R₂ - R₁‖ ≤ ε) (hD : ‖Δ‖ ≤ ε) (hD₀ : ‖D₀‖ ≤ ε)
    (hN₁ : ‖N₁‖ ≤ ν) (hN₂ : ‖N₂‖ ≤ ν) :
    ∃ D' D'' : Matrix n n ℂ, D₀ - (L₂ * Ψ₂ * R₂ - L₁ * Ψ₁ * R₁) = D' + D'' ∧ ‖D'‖ ≤ ε * (1 + ν * β) ^ 2 ∧
      D''.rank ≤ 4 * a := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans hL₁
  have hε : 0 ≤ ε := (norm_nonneg _).trans hD
  have hν : 0 ≤ ν := (norm_nonneg _).trans hN₁
  have mul3 : ∀ {A B C : Matrix n n ℂ} {x y z : ℝ}, ‖A‖ ≤ x → ‖B‖ ≤ y → ‖C‖ ≤ z → ‖A * B * C‖ ≤ x * y * z := by
    intro A B C x y z hA hB hC
    have hx : 0 ≤ x := (norm_nonneg _).trans hA
    have hy : 0 ≤ y := (norm_nonneg _).trans hB
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) hx)) hC
      (norm_nonneg _) (mul_nonneg hx hy))
  refine ⟨D₀ - (L₂ - L₁) * N₂ * R₂ + L₁ * N₁ * Δ * N₂ * R₂ - L₁ * N₁ * (R₂ - R₁),
    (L₁ - L₂) * F₂ * R₂ + L₁ * F₁ * (Δ * Ψ₂ * R₂) + (L₁ * N₁ * Δ) * F₂ * R₂ + L₁ * F₁ * (R₁ - R₂), ?_, ?_, ?_⟩
  · have e : L₂ * Ψ₂ * R₂ - L₁ * Ψ₁ * R₁ =
        (L₂ - L₁) * Ψ₂ * R₂ + L₁ * (Ψ₂ - Ψ₁) * R₂ + L₁ * Ψ₁ * (R₂ - R₁) := by noncomm_ring
    rw [e, hΔ, hΨ₁, hΨ₂]
    noncomm_ring
  · have t1 : ‖(L₂ - L₁) * N₂ * R₂‖ ≤ ε * ν * β := mul3 hL hN₂ hR₂
    have t2 : ‖L₁ * N₁ * Δ * N₂ * R₂‖ ≤ β * ν * ε * ν * β := by
      have h := mul3 (mul3 hL₁ hN₁ hD) hN₂ hR₂
      exact h
    have t3 : ‖L₁ * N₁ * (R₂ - R₁)‖ ≤ β * ν * ε := mul3 hL₁ hN₁ hR
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add hD₀ t1) t2) t3).trans_eq ?_
    ring
  · have h1 : ((L₁ - L₂) * F₂ * R₂).rank ≤ a := (rank_sandwich_le _ _ _).trans hF₂
    have h2 : (L₁ * F₁ * (Δ * Ψ₂ * R₂)).rank ≤ a := (rank_sandwich_le _ _ _).trans hF₁
    have h3 : (L₁ * N₁ * Δ * F₂ * R₂).rank ≤ a := (rank_sandwich_le _ _ _).trans hF₂
    have h4 : (L₁ * F₁ * (R₁ - R₂)).rank ≤ a := (rank_sandwich_le _ _ _).trans hF₁
    refine (QD.Lib.MatrixRank.rank_add_le _ _).trans ?_
    refine (add_le_add (QD.Lib.MatrixRank.rank_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (QD.Lib.MatrixRank.rank_add_le _ _) le_rfl) le_rfl).trans ?_
    omega

/-- Taking imaginary parts at most doubles the rank (proof of Lemma 14.7). -/
lemma imPart_split {P G₁ G₂ D' D'' : Matrix n n ℂ} (hP : Pᴴ = P) (h : P * (G₂ - G₁) * P = D' + D'') :
    ∃ Y₁ Y₂ : Matrix n n ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧ Y₂.rank ≤ 2 * D''.rank ∧ ‖Y₁‖ ≤ ‖D'‖ ∧
      P * (matImPart G₂ - matImPart G₁) * P = Y₁ + Y₂ := by
  refine ⟨matImPart D', matImPart D'', QD.Lib.ImaginaryTools.isHermitian_matImPart _,
    QD.Lib.ImaginaryTools.isHermitian_matImPart _, ?_, QD.Lib.MatImPart.norm_matImPart_le _, ?_⟩
  · have e : matImPart D'' = ((2 * Complex.I)⁻¹ • (1 : Matrix n n ℂ)) * (D'' + (-1 : Matrix n n ℂ) * D''ᴴ) := by
      rw [matImPart, Matrix.smul_mul, Matrix.one_mul, neg_one_mul, ← sub_eq_add_neg]
    have h1 : ((-1 : Matrix n n ℂ) * D''ᴴ).rank ≤ D''.rank :=
      (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_conjTranspose _).le
    have h2 := QD.Lib.MatrixRank.rank_add_le D'' ((-1 : Matrix n n ℂ) * D''ᴴ)
    have h3 := Matrix.rank_mul_le_right ((2 * Complex.I)⁻¹ • (1 : Matrix n n ℂ)) (D'' + (-1 : Matrix n n ℂ) * D''ᴴ)
    rw [e]
    omega
  · have hc : ∀ X : Matrix n n ℂ, P * matImPart X * P = matImPart (P * X * P) := by
      intro X
      simp only [matImPart, Matrix.conjTranspose_mul, hP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]
    have ha : matImPart (D' + D'') = matImPart D' + matImPart D'' := by
      simp only [matImPart, Matrix.conjTranspose_add]
      rw [← smul_add, add_sub_add_comm]
    rw [Matrix.mul_sub, Matrix.sub_mul, hc, hc, ← ha, ← h]
    simp only [matImPart, Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_sub]
    rw [← smul_sub]
    congr 1
    abel

end QD.M9Imaginary
