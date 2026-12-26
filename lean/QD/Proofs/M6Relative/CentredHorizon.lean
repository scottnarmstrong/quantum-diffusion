module

public import QD.Statements.M2.M2Derivatives
public import QD.Lib.ContinuationInverses
public import QD.Proofs.M6Relative.CentredSums

/-!
# Lemma 10.7, Step 5: the horizon derivative of `C°`

"In both expressions being compared, vary only the horizon down to that time, keeping their respective data fixed. The
derivatives in the horizon of (10.26)–(10.28) for the continued matrix and the two comparison matrices are bounded by
a fixed power of `n+M` by Step 1, `η + τ' ≥ M^{-2b}` and Lemma 6.16."

For data `(v, X)` at time `s` with the Ward pair at the opposite pair `(z, z̄)`, near a reference `K` of size `H`
(`‖K‖ ≤ H`, `‖X - K‖ ≤ εH`, `ε ≤ 1/8`, `(s' - s)H ≤ 3/4`), every horizon `σ ∈ [s, s']` has `‖𝒴_σ‖ ≤ 9H`
(`QD.Lib.ContinuationInverses.continuation_bounds`), so the first part of Lemma 6.16 with
`P = 9H + ‖v‖_∞ + (|Δ| + 1 - s')⁻¹ + 1` bounds the derivative of `σ ↦ C°_{1-σ}` of the data continued to `σ` by `CP^κ`
(`circ_horizon_deriv`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

/-- `v_*` of Lemma 6.16 at the pair `(z, z̄)` is `pairStar z`. -/
lemma vStarPair_conj_pair (z : ℂ) :
    vStarPair (if 0 < z.im then scStieltjes z else mscBoundary z.re)
      (if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary (conj z).re)) = pairStar z := by
  unfold pairStar
  split_ifs
  · rw [Lib.Semicircle.scStieltjes_conj]
  · rw [Complex.conj_re]

/-- **The horizon derivative of `C°`** for data with the Ward pair near a reference of size `H`. -/
theorem circ_horizon_deriv (hDer : QD.M2Derivatives.Stmt) {a b cstar : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 ≤ z.im → z.im ≤ 1 →
    ∀ (𝒢 : Finpartition Λ) (s s' ε H : ℝ) (v : Λ → ℂ) (X K : Matrix Λ Λ ℂ),
      0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < ‖specGap z (conj z)‖ + (1 - s') → 0 ≤ H → (s' - s) * H ≤ 3 / 4 →
      ‖K‖ ≤ H → ‖X - K‖ ≤ ε * H → ε ≤ 1 / 8 → WardPair (walkMatrix c Λ) (1 - s) (specGap z (conj z)) v X →
      ∀ σ ∈ Set.Icc s s', ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun t => (centredCirc (walkMatrix c Λ) (1 - t) (specGap z (conj z)) (pairStar z)
          (continuation (walkMatrix c Λ) (t - s) X)
          (transformT (cellAverage 𝒢) (1 - t) (specGap z (conj z)) (pairStar z) v) : Λ → Λ → ℂ))
          (D : Λ → Λ → ℂ) (Set.Icc s s') σ ∧
        matOpNorm D ≤ C * (9 * H + (⨆ x, ‖v x‖) + (‖specGap z (conj z)‖ + (1 - s'))⁻¹ + 1) ^ κ := by
  obtain ⟨κ, hκ, h⟩ := hDer
  obtain ⟨C, hC, k⟩ := h a b ha hab hb cstar hcs hcs'
  refine ⟨κ, C, hκ, hC, fun n Λ hΛ c hc hdeg z hz him0 him1 𝒢 s s' ε H v X K hs0 hss hs1 hΔ hH hδH hK hX hε hW σ
    hσ => ?_⟩
  set S := walkMatrix c Λ with hSdef
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S Lib.Walk.walkMatrix_symm (Lib.Walk.walkMatrix_nonneg hcnn hdeg)
      Lib.Walk.walkMatrix_row_sum
  set P : ℝ := 9 * H + (⨆ x, ‖v x‖) + (‖specGap z (conj z)‖ + (1 - s'))⁻¹ + 1 with hP
  have hsup : 0 ≤ ⨆ x, ‖v x‖ := Real.iSup_nonneg fun x => norm_nonneg _
  have hP1 : 1 ≤ P := by
    have := inv_pos.2 hΔ
    rw [hP]
    nlinarith
  have hz2 : (conj z).re ∈ Set.Icc a b := by rwa [Complex.conj_re]
  have hk := k n Λ hΛ c hc hdeg z (conj z) hz hz2 him0 him1 (Complex.conj_im z) 𝒢 s s' P v X
  simp only [] at hk
  obtain ⟨hTr, -⟩ := hk hs0 hss hs1 hP1 hW (fun u hu => by
    have hδu : (u - s) * H ≤ 3 / 4 := (mul_le_mul_of_nonneg_right (by linarith [hu.2]) hH).trans hδH
    have hb := Lib.ContinuationInverses.continuation_bounds hSn (sub_nonneg.2 hu.1) hH hδu hK hX hε
    have hpos : 0 < ‖specGap z (conj z)‖ + (1 - u) := by linarith [hu.2]
    have hinv : (‖specGap z (conj z)‖ + (1 - u))⁻¹ ≤ (‖specGap z (conj z)‖ + (1 - s'))⁻¹ :=
      inv_anti₀ hΔ (by linarith [hu.2])
    refine ⟨hb.1, hpos, ?_⟩
    change ‖continuation S (u - s) X‖ + (⨆ x, ‖v x‖) + (‖specGap z (conj z)‖ + (1 - u))⁻¹ ≤ P
    rw [hP]
    linarith [hb.2.2.2])
  obtain ⟨D, hDd, hDn⟩ := hTr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))))) σ hσ
  rw [vStarPair_conj_pair] at hDd
  exact ⟨D, hDd, hDn⟩

end QD.M6Relative
