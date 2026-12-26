module

public import QD.Statements.M1.Continuation
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Lib.DistChain
public import QD.Lib.DistOppSelf

/-!
# Lemma 13.8: continuing each difference to the same final time (proof of Lemma 13.8)

"Continue each consecutive difference to the same final time. Proposition 5.9 then multiplies each error only once
by its Lipschitz constant, giving `Cμ₀ + O(ℓ_in^{-0.014})` after summing over the intervals and corrections."

For a chain of times `s₀ = ss 0 ≤ … ≤ ss k` with data `(v_j, X_j)` at `ss j`, the distance from the reference at `ss k` is at most
`C` times the initial distance `dist(X₀, K_{s₀})` plus `C` times the sum of the consecutive errors
`dist(cont X_{j-1}, X_j)`. The first term uses (A) of Proposition 5.9 and "the continuation sends `K_s` to `K_{s'}`"
(`M1ContinuationClaim`, §5.4), so `dist(cont X₀, K_{ss k}) = dist(cont X₀, cont K_{s₀}) ≤ C dist(X₀, K_{s₀})`; the
second is (C) of Proposition 5.9; the two are joined by the triangle inequality (`QD.Lib.distOpp_triangle`).
`distOpp_chain_le` is the opposite-sign form (`distFromWalk`, pair `(z, z̄)`), `distSame_chain_le` the equal-sign form (pair `(z, z)`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

/-- A chain of times is monotone from its start. -/
lemma chain_start_le {ss : ℕ → ℝ} {k : ℕ} (h : ∀ j < k, ss j ≤ ss (j + 1)) : ∀ j ≤ k, ss 0 ≤ ss j := by
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (h j hj)

/-- `(E + iη, E - iη) = (z, z̄)`. -/
lemma mk_conj (z : ℂ) : (⟨z.re, -z.im⟩ : ℂ) = conj z := by
  apply Complex.ext <;> simp

/-- **Item D, opposite signs.** The distance of `(v_k, X_k)` from the reference `(v_* 𝟙, K_{ss k})` is at most
`C · μ + C · ∑_j dist(cont X_{j-1}, X_j)` when `dist(X₀, K_{ss 0}) ≤ μ ≤ R₀`. -/
lemma distOpp_chain_le (hC : QD.Continuation.Stmt) (hK : QD.M1ContinuationClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℂ) (X : ℕ → Matrix Λ Λ ℂ) (μ : ℝ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 →
      (∀ j ≤ k, WardPair (walkMatrix c Λ) (1 - ss j) (specGap z (conj z)) (v j) (X j)) →
      WardPair (walkMatrix c Λ) (1 - ss 0) (specGap z (conj z)) (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes (conj z))) →
      IsUnit (walkLambda (scStieltjes z) (scStieltjes (conj z)) • (1 : Matrix Λ Λ ℂ) -
        ((ss 0 : ℝ) : ℂ) • cplx (walkMatrix c Λ)) →
      IsUnit (walkLambda (scStieltjes z) (scStieltjes (conj z)) • (1 : Matrix Λ Λ ℂ) -
        ((ss k : ℝ) : ℂ) • cplx (walkMatrix c Λ)) →
      μ ≤ R₀ →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss 0) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v 0) (X 0)
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal μ →
      (∀ j, 1 ≤ j → j ≤ k →
        IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx (walkMatrix c Λ))) ∧
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss j) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v (j - 1))
          (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1)))
          (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal R₀ ∧
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss j) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v j) (X j)
          (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal R₀) →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss k) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v k) (X k)
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss k) (scStieltjes z) (scStieltjes (conj z))) ≤
      ENNReal.ofReal C * ENNReal.ofReal μ + ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss j) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v (j - 1))
          (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1))) (v j) (X j) := by
  obtain ⟨R₀, C, hR₀, hC0, hCΛ⟩ := hC.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨R₀, C, hR₀, hC0, fun Λ hΛ c hc hdeg 𝒢 z hz hη hη1 k ss v X μ hs0 hmono hsk hW hWref hu0 huk hμ hd0 hchain => ?_⟩
  have hopp := (hCΛ Λ hΛ c hc hdeg 𝒢).1 z.re z.re z.im hz hz hη.le hη1
  simp only [Complex.eta, mk_conj, hη, ↓reduceIte] at hopp
  obtain ⟨hA, hCh⟩ := hopp
  have h0k : ss 0 ≤ ss k := chain_start_le hmono k le_rfl
  have hτ : 0 ≤ 1 - ss k := by linarith
  have hpos : 0 < ‖specGap z (conj z)‖ + (1 - ss k) := by
    have : 0 < ‖specGap z (conj z)‖ := by
      rw [norm_pos_iff, specGap, Complex.sub_conj]
      have : (z.im : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
      simp [this, Complex.I_ne_zero]
    linarith
  -- (C): the chain against the direct continuation of `X₀`
  have hchainC := (hCh k ss v X hs0 hmono hsk hpos hW hchain).2
  -- (A) and `M1ContinuationClaim`: the direct continuation of `X₀` against the reference
  have hself := QD.Lib.distOpp_self (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss 0) (specGap z (conj z))
    (vStarPair (scStieltjes z) (scStieltjes (conj z))) (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
    (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes (conj z)))
  have hLip := (hA (ss 0) (ss k) hs0 h0k hsk hpos).2 (v 0) (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
    (X 0) _ (hW 0 (Nat.zero_le k)) hWref (hd0.trans (ENNReal.ofReal_le_ofReal hμ))
    (by rw [hself]; exact zero_le)
  have href := ((hK cstar hc0 hc1 Λ hΛ c hc hdeg).2.1 (ss 0) (ss k) _ _ hu0 huk).2
  rw [href] at hLip
  calc _ ≤ distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss k) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v k) (X k) (v 0)
          (continuation (walkMatrix c Λ) (ss k - ss 0) (X 0)) +
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss k) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v 0)
          (continuation (walkMatrix c Λ) (ss k - ss 0) (X 0))
          (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (walkKernel (walkMatrix c Λ) (ss k) (scStieltjes z) (scStieltjes (conj z))) :=
        QD.Lib.distOpp_triangle _ _ _ _ (by linarith [norm_nonneg (specGap z (conj z))]) _ _ _ _ _ _
    _ ≤ _ := by
      rw [add_comm]
      refine add_le_add (hLip.trans ?_) hchainC
      gcongr

/-- **Item D, equal signs.** For the pair `(z, z)`, `distSame(X_k, K_{ss k}) ≤ C μ + C ∑_j distSame(cont X_{j-1}, X_j)` when
`distSame(X₀, K_{ss 0}) ≤ μ ≤ R₀`. The factor `((1 - s') + η)/((1 - s) + η) ≤ 1` of (B) is dropped. -/
lemma distSame_chain_le (hC : QD.Continuation.Stmt) (hK : QD.M1ContinuationClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (k : ℕ) (ss : ℕ → ℝ) (X : ℕ → Matrix Λ Λ ℂ) (μ : ℝ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 →
      IsUnit (walkLambda (scStieltjes z) (scStieltjes z) • (1 : Matrix Λ Λ ℂ) -
        ((ss 0 : ℝ) : ℂ) • cplx (walkMatrix c Λ)) →
      IsUnit (walkLambda (scStieltjes z) (scStieltjes z) • (1 : Matrix Λ Λ ℂ) -
        ((ss k : ℝ) : ℂ) • cplx (walkMatrix c Λ)) →
      μ ≤ R₀ →
      distSame (1 - ss 0) z.im (X 0) (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes z)) ≤ μ →
      (∀ j, 1 ≤ j → j ≤ k →
        IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx (walkMatrix c Λ))) ∧
        distSame (1 - ss j) z.im (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1)))
          (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes z)) ≤ R₀ ∧
        distSame (1 - ss j) z.im (X j) (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes z)) ≤ R₀) →
      distSame (1 - ss k) z.im (X k) (walkKernel (walkMatrix c Λ) (ss k) (scStieltjes z) (scStieltjes z)) ≤
        C * μ + C * ∑ j ∈ Finset.Icc 1 k,
          distSame (1 - ss j) z.im (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1))) (X j) := by
  obtain ⟨R₀, C, hR₀, hC0, hCΛ⟩ := hC.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨R₀, C, hR₀, hC0, fun Λ hΛ c hc hdeg z hz hη hη1 k ss X μ hs0 hmono hsk hu0 huk hμ hd0 hchain => ?_⟩
  have hsame := (hCΛ Λ hΛ c hc hdeg ⊥).2 z.re z.re z.im hz hz hη.le hη1 true
  simp only [Complex.eta, hη, ↓reduceIte] at hsame
  obtain ⟨hB, hD⟩ := hsame
  have h0k : ss 0 ≤ ss k := chain_start_le hmono k le_rfl
  have hpos : 0 < z.im + (1 - ss k) := by linarith
  have hchainD := (hD k ss X hs0 hmono hsk hpos hchain).2
  have hself : distSame (1 - ss 0) z.im (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes z))
      (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes z)) = 0 := by
    simp only [distSame, sub_self]
    exact mul_eq_zero_of_right _ (norm_zero (E := Matrix Λ Λ ℂ))
  have hLip := (hB (ss 0) (ss k) hs0 h0k hsk (by linarith)).2 (X 0) _ (hd0.trans hμ) (by rw [hself]; exact hR₀.le)
  have href := ((hK cstar hc0 hc1 Λ hΛ c hc hdeg).2.1 (ss 0) (ss k) _ _ hu0 huk).2
  rw [href] at hLip
  have hd00 : 0 ≤ distSame (1 - ss 0) z.im (X 0) (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes z)) :=
    mul_nonneg (by linarith) (norm_nonneg _)
  have hratio : ((1 - ss k) + z.im) / ((1 - ss 0) + z.im) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hr0 : 0 ≤ ((1 - ss k) + z.im) / ((1 - ss 0) + z.im) := div_nonneg (by linarith) (by linarith)
  have hL : C * (((1 - ss k) + z.im) / ((1 - ss 0) + z.im)) *
      distSame (1 - ss 0) z.im (X 0) (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes z)) ≤ C * μ := by
    calc _ ≤ C * 1 * μ := by gcongr
      _ = C * μ := by ring
  calc _ ≤ distSame (1 - ss k) z.im (X k) (continuation (walkMatrix c Λ) (ss k - ss 0) (X 0)) +
        distSame (1 - ss k) z.im (continuation (walkMatrix c Λ) (ss k - ss 0) (X 0))
          (walkKernel (walkMatrix c Λ) (ss k) (scStieltjes z) (scStieltjes z)) :=
        QD.Lib.distSame_triangle (by linarith) _ _ _
    _ ≤ _ := by linarith [hLip.trans hL]

end QD.M8Distances
