module

public import QD.Proofs.M8Distances.Chain
public import QD.Proofs.M8Distances.Step3Near

/-!
# Lemma 13.8, the strict-bounds step: the distance chains with their side conditions (proof of Lemma 13.8)

`distOpp_chain_le`/`distSame_chain_le` take, at every link `j`, the invertibility `IsUnit (1 - (s_j - s_{j-1})X_{j-1}S)` and the
bounds `≤ R₀` of the continued datum and of the datum against the reference. Here they come from one bound `ρ` of every datum
against its reference, with `ρ ≤ R₀` and `Cρ ≤ R₀`: (A)/(B) of Proposition 5.9 give the invertibility and the Lipschitz bound
`dist(cont X, cont K) ≤ C dist(X, K)`, and `cont K_s = K_{s'}` (`refOpp_facts`, `refSame_facts`). The references are Ward pairs
and `λ - sS` is invertible on `[0, 1]` (`refOpp_facts`), so the chains need only the Ward pairs of the data:
`distOpp_chain_near`, `distSame_chain_near`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

/-- A monotone chain ends at its largest time. -/
lemma chain_le_last {ss : ℕ → ℝ} {k : ℕ} (h : ∀ j < k, ss j ≤ ss (j + 1)) : ∀ j ≤ k, ss j ≤ ss k := by
  intro j hj
  revert h
  induction k, hj using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k _ ih => exact fun h => (ih fun i hi => h i (by omega)).trans (h k (by omega))

/-- The consecutive times of a monotone chain. -/
lemma chain_step {ss : ℕ → ℝ} {k j : ℕ} (h : ∀ j < k, ss j ≤ ss (j + 1)) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ss (j - 1) ≤ ss j := by
  have := h (j - 1) (by omega)
  rwa [Nat.sub_add_cancel hj1] at this

/-- **The opposite-sign chain from one bound `ρ` of every datum.** -/
lemma distOpp_chain_near (hC : QD.Continuation.Stmt) (hK : QD.M1ContinuationClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℂ) (X : ℕ → Matrix Λ Λ ℂ) (μ ρ : ℝ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 →
      (∀ j ≤ k, WardPair (walkMatrix c Λ) (1 - ss j) (specGap z (conj z)) (v j) (X j)) →
      μ ≤ R₀ → 0 ≤ ρ → ρ ≤ R₀ → C * ρ ≤ R₀ →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss 0) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v 0) (X 0)
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal μ →
      (∀ j ≤ k, distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss j) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v j) (X j)
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal ρ) →
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss k) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v k) (X k)
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss k) (scStieltjes z) (scStieltjes (conj z))) ≤
      ENNReal.ofReal C * ENNReal.ofReal μ + ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
        distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss j) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v (j - 1))
          (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1))) (v j) (X j) := by
  obtain ⟨R₁, C₁, hR₁, hC₁, hch⟩ := distOpp_chain_le hC hK hc0 hc1 ha hab hb
  obtain ⟨R₂, C₂, hR₂, hC₂, hA⟩ := hC.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨min R₁ R₂, max C₁ C₂, lt_min hR₁ hR₂, lt_max_of_lt_left hC₁,
    fun Λ hΛ c hc hdeg 𝒢 z hz hη hη1 k ss v X μ ρ hs0 hmono hsk hW hμ hρ0 hρ hCρ hd0 hdj => ?_⟩
  have hre : |z.re| < 2 := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hu, hcont, hWref⟩ := refOpp_facts (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg hη hη1 hre
  have hle : ∀ j ≤ k, 0 ≤ ss j ∧ ss j ≤ 1 := fun j hj =>
    ⟨hs0.trans (chain_start_le hmono j hj), (chain_le_last hmono j hj).trans hsk⟩
  have hopp := (hA Λ hΛ c hc hdeg 𝒢).1 z.re z.re z.im hz hz hη.le hη1
  simp only [Complex.eta, mk_conj, hη, ↓reduceIte] at hopp
  obtain ⟨hA', -⟩ := hopp
  have hgap : 0 < ‖specGap z (conj z)‖ := by
    rw [norm_pos_iff, specGap, Complex.sub_conj]
    have : (z.im : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    simp [this, Complex.I_ne_zero]
  have hR2 : ρ ≤ R₂ := hρ.trans (min_le_right _ _)
  have hlink : ∀ j, 1 ≤ j → j ≤ k →
      IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx (walkMatrix c Λ))) ∧
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss j) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v (j - 1))
        (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1)))
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal R₁ ∧
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss j) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v j) (X j)
        (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
        (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes (conj z))) ≤ ENNReal.ofReal R₁ := by
    intro j hj1 hjk
    have hst := chain_step hmono hj1 hjk
    obtain ⟨h0, -⟩ := hle (j - 1) (by omega)
    obtain ⟨-, h1⟩ := hle j hjk
    have hfac := hA' (ss (j - 1)) (ss j) h0 hst h1 (by linarith)
    have hdp := (hdj (j - 1) (by omega)).trans (ENNReal.ofReal_le_ofReal hR2)
    refine ⟨hfac.1 _ _ (hW (j - 1) (by omega)) hdp, ?_, (hdj j hjk).trans
      (ENNReal.ofReal_le_ofReal (hρ.trans (min_le_left _ _)))⟩
    have hself := QD.Lib.distOpp_self (walkMatrix c Λ) (cellAverage 𝒢) (1 - ss (j - 1)) (specGap z (conj z))
      (vStarPair (scStieltjes z) (scStieltjes (conj z))) (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
      (walkKernel (walkMatrix c Λ) (ss (j - 1)) (scStieltjes z) (scStieltjes (conj z)))
    have hLip := hfac.2 (v (j - 1)) (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z))) (X (j - 1)) _
      (hW (j - 1) (by omega)) (hWref _ h0 (hst.trans h1)) hdp (by rw [hself]; exact zero_le)
    rw [hcont _ _ h0 hst h1] at hLip
    refine hLip.trans (ofReal_mul_le_of_le hC₂.le (hdj (j - 1) (by omega)) ?_)
    calc C₂ * ρ ≤ max C₁ C₂ * ρ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0
      _ ≤ min R₁ R₂ := hCρ
      _ ≤ R₁ := min_le_left _ _
  have hmain := hch Λ hΛ c hc hdeg 𝒢 z hz hη hη1 k ss v X μ hs0 hmono hsk hW (hWref _ hs0 (hle 0 (Nat.zero_le k)).2)
    (hu _ hs0 (hle 0 (Nat.zero_le k)).2) (hu _ (hle k le_rfl).1 hsk) (hμ.trans (min_le_left _ _)) hd0 hlink
  refine hmain.trans ?_
  have hCC : ENNReal.ofReal C₁ ≤ ENNReal.ofReal (max C₁ C₂) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  gcongr

/-- **The equal-sign chain from one bound `ρ` of every datum.** -/
lemma distSame_chain_near (hC : QD.Continuation.Stmt) (hK : QD.M1ContinuationClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
    ∀ (k : ℕ) (ss : ℕ → ℝ) (X : ℕ → Matrix Λ Λ ℂ) (μ ρ : ℝ),
      0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 →
      μ ≤ R₀ → 0 ≤ ρ → ρ ≤ R₀ → C * ρ ≤ R₀ →
      distSame (1 - ss 0) z.im (X 0) (walkKernel (walkMatrix c Λ) (ss 0) (scStieltjes z) (scStieltjes z)) ≤ μ →
      (∀ j ≤ k, distSame (1 - ss j) z.im (X j) (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes z)) ≤
        ρ) →
      distSame (1 - ss k) z.im (X k) (walkKernel (walkMatrix c Λ) (ss k) (scStieltjes z) (scStieltjes z)) ≤
        C * μ + C * ∑ j ∈ Finset.Icc 1 k,
          distSame (1 - ss j) z.im (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1))) (X j) := by
  obtain ⟨R₁, C₁, hR₁, hC₁, hch⟩ := distSame_chain_le hC hK hc0 hc1 ha hab hb
  obtain ⟨R₂, C₂, hR₂, hC₂, hB⟩ := hC.1 cstar hc0 hc1 a b ha hab hb
  refine ⟨min R₁ R₂, max C₁ C₂, lt_min hR₁ hR₂, lt_max_of_lt_left hC₁,
    fun Λ hΛ c hc hdeg z hz hη hη1 k ss X μ ρ hs0 hmono hsk hμ hρ0 hρ hCρ hd0 hdj => ?_⟩
  obtain ⟨hu, hcont⟩ := refSame_facts (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg hη
  have hle : ∀ j ≤ k, 0 ≤ ss j ∧ ss j ≤ 1 := fun j hj =>
    ⟨hs0.trans (chain_start_le hmono j hj), (chain_le_last hmono j hj).trans hsk⟩
  have hsame := (hB Λ hΛ c hc hdeg ⊥).2 z.re z.re z.im hz hz hη.le hη1 true
  simp only [Complex.eta, hη, ↓reduceIte] at hsame
  obtain ⟨hB', -⟩ := hsame
  have hR2 : ρ ≤ R₂ := hρ.trans (min_le_right _ _)
  have hlink : ∀ j, 1 ≤ j → j ≤ k →
      IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx (walkMatrix c Λ))) ∧
      distSame (1 - ss j) z.im (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1)))
        (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes z)) ≤ R₁ ∧
      distSame (1 - ss j) z.im (X j) (walkKernel (walkMatrix c Λ) (ss j) (scStieltjes z) (scStieltjes z)) ≤ R₁ := by
    intro j hj1 hjk
    have hst := chain_step hmono hj1 hjk
    obtain ⟨h0, -⟩ := hle (j - 1) (by omega)
    obtain ⟨-, h1⟩ := hle j hjk
    have hfac := hB' (ss (j - 1)) (ss j) h0 hst h1 (by linarith)
    have hdp := (hdj (j - 1) (by omega)).trans hR2
    refine ⟨hfac.1 _ hdp, ?_, (hdj j hjk).trans (hρ.trans (min_le_left _ _))⟩
    have hself : distSame (1 - ss (j - 1)) z.im
        (walkKernel (walkMatrix c Λ) (ss (j - 1)) (scStieltjes z) (scStieltjes z))
        (walkKernel (walkMatrix c Λ) (ss (j - 1)) (scStieltjes z) (scStieltjes z)) = 0 := by
      simp only [distSame, sub_self]
      exact mul_eq_zero_of_right _ (norm_zero (E := Matrix Λ Λ ℂ))
    have hLip := hfac.2 (X (j - 1)) _ hdp (by rw [hself]; exact hR₂.le)
    rw [hcont _ _ h0 hst h1] at hLip
    have hd00 : 0 ≤ distSame (1 - ss (j - 1)) z.im (X (j - 1))
        (walkKernel (walkMatrix c Λ) (ss (j - 1)) (scStieltjes z) (scStieltjes z)) :=
      mul_nonneg (by linarith) (norm_nonneg _)
    have hratio : ((1 - ss j) + z.im) / ((1 - ss (j - 1)) + z.im) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hr0 : 0 ≤ ((1 - ss j) + z.im) / ((1 - ss (j - 1)) + z.im) := div_nonneg (by linarith) (by linarith)
    have hdρ := hdj (j - 1) (by omega)
    calc _ ≤ C₂ * (((1 - ss j) + z.im) / ((1 - ss (j - 1)) + z.im)) *
          distSame (1 - ss (j - 1)) z.im (X (j - 1))
            (walkKernel (walkMatrix c Λ) (ss (j - 1)) (scStieltjes z) (scStieltjes z)) := hLip
      _ ≤ C₂ * 1 * ρ := by gcongr
      _ ≤ max C₁ C₂ * ρ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0
      _ ≤ min R₁ R₂ := hCρ
      _ ≤ R₁ := min_le_left _ _
  have hmain := hch Λ hΛ c hc hdeg z hz hη hη1 k ss X μ hs0 hmono hsk (hu _ hs0 (hle 0 (Nat.zero_le k)).2)
    (hu _ (hle k le_rfl).1 hsk) (hμ.trans (min_le_left _ _)) hd0 hlink
  refine hmain.trans ?_
  have hμ0 : 0 ≤ μ := (mul_nonneg (by linarith [(hle 0 (Nat.zero_le k)).2]) (norm_nonneg _)).trans hd0
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 k,
      distSame (1 - ss j) z.im (continuation (walkMatrix c Λ) (ss j - ss (j - 1)) (X (j - 1))) (X j) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (by linarith [(hle j (Finset.mem_Icc.1 hj).2).2]) (norm_nonneg _)
  have hCC : C₁ ≤ max C₁ C₂ := le_max_left _ _
  gcongr

end QD.M8Distances
