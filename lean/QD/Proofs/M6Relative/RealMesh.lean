module

public import QD.Statements.M2.M2Derivatives
public import QD.Lib.ContinuationInverses

/-!
# Lemma 10.7 at `η = 0`, Step 5: the horizon derivative of `𝒞`

"In both expressions being compared, vary only the horizon down to that time, keeping their respective data fixed. The
derivatives in the horizon of (10.26)–(10.28) for the continued matrix and the two comparison matrices are bounded by
a fixed power of `n+M` by Step 1, `η + τ' ≥ M^{-2b}` and Lemma 6.16."

For data `(v, X)` at time `s` with the Ward pair, `(s' - s)h(s)² ≤ 3/4`, `s' < 1` and `‖X - K_s‖ ≤ εh(s)²`, `ε ≤ 1/256`
(`h(s)² = (1 - s)⁻¹`), every horizon `σ ∈ [s, s']` has `‖𝒴_σ‖ ≤ 9h(s)²` and `‖(1 + τ_σ𝒴_σ(1 - S))⁻¹‖ ≤ 2`
(`QD.Lib.ContinuationInverses`), so Lemma 6.16 with `P = 9(1 - s)⁻¹ + ‖v‖_∞ + (1 - s')⁻¹ + 2` bounds the derivative of
`σ ↦ 𝒞_{τ_σ}` of the data continued to `σ` by `CP^κ` (`comparison_horizon_deriv`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M6Relative

open QD.Lib.ContinuationInverses

/-- **The horizon derivative of `𝒞`** for data with the Ward pair near the walk kernel at a real parameter. -/
theorem comparison_horizon_deriv (hDer : QD.M2Derivatives.Stmt) {a b cstar : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ z₁ z₂ : ℂ, z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b → 0 ≤ z₁.im → z₁.im ≤ 1 → z₂.im = -z₁.im →
    ∀ (𝒢 : Finpartition Λ) (s s' ε : ℝ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ),
      0 ≤ s → s ≤ s' → s' < 1 → (s' - s) * (1 - s)⁻¹ ≤ 3 / 4 →
      ‖X - walkKernel (walkMatrix c Λ) s 1 1‖ ≤ ε * (1 - s)⁻¹ → ‖walkKernel (walkMatrix c Λ) s 1 1‖ ≤ (1 - s)⁻¹ →
      ε ≤ 1 / 256 → 0 ≤ ε → WardPair (walkMatrix c Λ) (1 - s) (specGap z₁ z₂) v X →
      ∀ σ ∈ Set.Icc s s', ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun t => (comparisonC
          (transformT (cellAverage 𝒢) (1 - t) (specGap z₁ z₂)
            (vStarPair (if 0 < z₁.im then scStieltjes z₁ else mscBoundary z₁.re)
              (if 0 < z₁.im then scStieltjes z₂ else conj (mscBoundary z₂.re))) v)
          (transfer (walkMatrix c Λ) (1 - t) (continuation (walkMatrix c Λ) (t - s) X)) : Λ → Λ → ℂ))
          (D : Λ → Λ → ℂ) (Set.Icc s s') σ ∧
        matOpNorm D ≤ C * (9 * (1 - s)⁻¹ + (⨆ x, ‖v x‖) + (1 - s')⁻¹ + 2) ^ κ := by
  obtain ⟨κ, hκ, h⟩ := hDer
  obtain ⟨C, hC, k⟩ := h a b ha hab hb cstar hcs hcs'
  refine ⟨κ, C, hκ, hC, fun n Λ hΛ c hc hdeg z₁ z₂ hz₁ hz₂ him0 him1 him2 𝒢 s s' ε v X hs0 hss hs1 hδH hX hK hε hε0
    hW σ hσ => ?_⟩
  set S := walkMatrix c Λ with hSdef
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S Lib.Walk.walkMatrix_symm (Lib.Walk.walkMatrix_nonneg hcnn hdeg)
      Lib.Walk.walkMatrix_row_sum
  set P : ℝ := 9 * (1 - s)⁻¹ + (⨆ x, ‖v x‖) + (1 - s')⁻¹ + 2 with hP
  have hs1' : 0 < 1 - s := by linarith
  have hs1'' : 0 < 1 - s' := by linarith
  have hsup : 0 ≤ ⨆ x, ‖v x‖ := Real.iSup_nonneg fun x => norm_nonneg _
  have hP2 : 2 ≤ P := by
    have := inv_pos.2 hs1'
    have := inv_pos.2 hs1''
    linarith
  have hP1 : 1 ≤ P := by linarith
  -- the bounds at every horizon `σ ∈ [s, s']`
  have hat : ∀ u ∈ Set.Icc s s', IsUnit (1 - ((u - s : ℝ) : ℂ) • (X * cplx S)) ∧
      ‖continuation S (u - s) X‖ ≤ 9 * (1 - s)⁻¹ ∧
      IsUnit (1 + ((1 - u : ℝ) : ℂ) • (continuation S (u - s) X * (1 - cplx S))) ∧
      ‖(1 + ((1 - u : ℝ) : ℂ) • (continuation S (u - s) X * (1 - cplx S)))⁻¹‖ ≤ 2 := by
    intro u hu
    have hδu : (u - s) * (1 - s)⁻¹ ≤ 3 / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith [hu.2]) (inv_pos.2 hs1').le).trans hδH
    have hb := continuation_bounds hSn (sub_nonneg.2 hu.1) (inv_pos.2 hs1').le hδu hK hX (hε.trans (by norm_num))
    have hT := transfer_inverse_bounds hSn hs0 hu.1 (lt_of_le_of_lt hu.2 hs1) hδu hX hK hε hε0
    exact ⟨hb.1, hb.2.2.2, hT.1, hT.2⟩
  have hk := k n Λ hΛ c hc hdeg z₁ z₂ hz₁ hz₂ him0 him1 him2 𝒢 s s' P v X
  simp only [] at hk
  obtain ⟨-, hTr⟩ := hk hs0 hss hs1.le hP1 hW (fun u hu => by
    obtain ⟨h1, h2, -, -⟩ := hat u hu
    refine ⟨h1, by have := norm_nonneg (specGap z₁ z₂); linarith [hu.2], ?_⟩
    have hinv : (‖specGap z₁ z₂‖ + (1 - u))⁻¹ ≤ (1 - s')⁻¹ := by
      have h0 : 0 < 1 - u := by linarith [hu.2]
      refine inv_anti₀ hs1'' ?_
      have := norm_nonneg (specGap z₁ z₂)
      linarith [hu.2]
    change ‖continuation S (u - s) X‖ + (⨆ x, ‖v x‖) + (‖specGap z₁ z₂‖ + (1 - u))⁻¹ ≤ P
    rw [hP]
    linarith)
  exact hTr (fun u hu => ⟨(hat u hu).2.2.1, (hat u hu).2.2.2.trans hP2⟩) _
    (List.mem_cons_of_mem _ (List.mem_singleton_self _)) σ hσ

end QD.M6Relative
