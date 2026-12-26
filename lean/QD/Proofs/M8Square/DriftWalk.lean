module

public import QD.Proofs.M8Square.Drift
public import QD.Lib.Walk
public import QD.Lib.M8GoodSet.Bulk

/-!
# Lemma 13.10: the walk bound for `q₁` and `q₂`

"The reference and the error give `‖X⁺ S q₁‖₂ ≤ μh²‖q₁‖₂ + CR⁴h^{5/2}n_obs³`, by the walk bound of Section 8.3 and
`‖q₁‖₁ ≤ R⁴h²n_obs³`, and the transpose gives the same estimate for `q₂`."
* `sum_norm_boxdataQ₂_le`: `‖q₂‖₁ ≤ δ⁻¹ ∑_{y ∈ Λ_obs} Im g_y` (row sums of `X⁺`), the companion of `sum_norm_boxdataQ₁_le`;
* `walk_bounds`: for `X = X⁺`, a reference `K` with `‖X - K‖ ≤ ε` whose columns and rows have Euclidean norm `≤ κ`,
  `‖X S q₁‖₂ ≤ ε‖q₁‖₂ + κ T` and `‖Xᵀ S q₂‖₂ ≤ ε‖q₂‖₂ + κ T`, `T = δ⁻¹ ∑_{y ∈ Λ_obs} Im g_y`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖q₂‖₁ ≤ δ⁻¹ ∑_{y ∈ Λ_obs} Im g_y`, from the row sums of `X⁺`. -/
lemma sum_norm_boxdataQ₂_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (Q : Finset (Fin 3 → ℤ)) :
    ∑ x, ‖M8.boxdataQ₂ Q G x‖ ≤ δ⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (siteTrace G y).im := by
  have h1 : ∀ x : Λ, ‖M8.boxdataQ₂ Q G x‖ ≤ ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (twoRes G Gᴴ y x).re := by
    intro x
    rw [Finset.sum_filter]
    unfold M8.boxdataQ₂ Matrix.mulVec dotProduct
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    unfold QD.indicator
    split_ifs
    · rw [mul_one]
      change ‖twoRes G Gᴴ y x‖ ≤ (twoRes G Gᴴ y x).re
      rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    · rw [mul_zero, norm_zero]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => sum_twoRes_row_le hδ hD hw₂ y

/-- The column sums of the walk matrix are one. -/
lemma walkMatrix_col_sum (c : Cond) (y : Λ) : ∑ x, walkMatrix c Λ x y = 1 := by
  simp only [QD.Lib.Walk.walkMatrix_symm _ y]
  exact QD.Lib.Walk.walkMatrix_row_sum y

/-- **The walk bounds for `q₁` and `q₂`** (see the module docstring). -/
theorem walk_bounds (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {D : Λ → ℝ} {δ ε κ : ℝ}
    (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G)
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) {K : Matrix Λ Λ ℂ} (hXK : ‖twoRes G Gᴴ - K‖ ≤ ε)
    (hκ : 0 ≤ κ) (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ κ) (hrow : ∀ y, √(∑ x, ‖K y x‖ ^ 2) ≤ κ)
    (Q : Finset (Fin 3 → ℤ)) :
    QD.Lib.Approx.l2S (twoRes G Gᴴ *ᵥ (cplx (walkMatrix c Λ) *ᵥ (twoRes G Gᴴ *ᵥ QD.indicator Q))) ≤
        ε * QD.Lib.Approx.l2S (twoRes G Gᴴ *ᵥ QD.indicator Q) +
          κ * (δ⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (siteTrace G y).im) ∧
      QD.Lib.Approx.l2S ((twoRes G Gᴴ)ᵀ *ᵥ (cplx (walkMatrix c Λ) *ᵥ ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q))) ≤
        ε * QD.Lib.Approx.l2S ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q) +
          κ * (δ⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (siteTrace G y).im) := by
  obtain ⟨hS0, -, hSn⟩ := QD.Lib.M8GoodSet.walk_facts (Λ := Λ) c hc hdeg
  have hS1 : ∀ y, ∑ x, walkMatrix c Λ x y ≤ 1 := fun y => (walkMatrix_col_sum c y).le
  refine ⟨?_, ?_⟩
  · refine (l2_walk_le _ hS0 hS1 hSn _ K hXK hκ hcol _).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (sum_norm_boxdataQ₁_le hδ hD hw₁ Q) hκ
  · have hXK' : ‖(twoRes G Gᴴ)ᵀ - Kᵀ‖ ≤ ε := by
      rw [← Matrix.transpose_sub]
      exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hXK
    refine (l2_walk_le _ hS0 hS1 hSn _ Kᵀ hXK' hκ (fun y => hrow y) _).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (sum_norm_boxdataQ₂_le hδ hD hw₂ Q) hκ

end QD.M8Square
