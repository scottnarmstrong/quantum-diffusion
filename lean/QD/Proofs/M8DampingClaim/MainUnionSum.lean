module

public import QD.Proofs.M8DampingClaim.Numeric
public import QD.Lib.M8Path

/-!
# Main part of (13.21): the sum of the union bound

The union over the correction times `s_a`, the parameters `j ≤ j_fin`, the errors `i` and the levels `k ≤ K` of sets each of
`P'`-measure at most `C n³ e^{-c' ℓ_in^{0.001}}` has measure at most `ε` once `(2C_vol log ℓ_in + 3)(2C_vol log ℓ_in + 2) · 3 ·
C ℓ_in^{C_vol} e^{-c' ℓ_in^{0.001}} ≤ ε/(K + 1)` (`union_small`): there are at most `2C_vol log ℓ_in + 3` correction times
(`count_facts`), `j_fin + 1 ≤ 2C_vol log ℓ_in + 2` parameters, and `n³ ≤ ℓ_in^{C_vol}`. `P'` is used as an outer measure: the
sets need not be measurable.

**Names.** `card_correctionTimes_le`, `count_mul_le`, `measure_union_le`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.M8DampingClaim

/-- The number of correction times is logarithmic. -/
lemma card_correctionTimes_le {ℓ ℓin Cvol : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hCvol : 0 ≤ Cvol)
    (hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol) :
    ((QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.card : ℝ) ≤ 2 * Cvol * Real.log ℓin + 3 := by
  have e : {s : ℝ | M8.IsCorrectionTime ℓ ℓin s} = {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ M8.startTime ℓin ≤ s} := by
    ext s
    exact ⟨fun h => ⟨h, QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ h⟩, And.left⟩
  have h := (count_facts hL hCvol (hL.trans hLℓ) hℓ2 (t := M8.startTime ℓin)).1
  rw [M8.correctionsFrom, ← e, Set.ncard_eq_toFinset_card _ (QD.Lib.M8Path.finite_correctionTimes hL)] at h
  exact h

/-- The real inequality of the sum. -/
lemma count_mul_le {T J K : ℕ} {A B X Y ε : ℝ} (hT : (T : ℝ) ≤ A) (hJ : (J : ℝ) + 1 ≤ B) (hX0 : 0 ≤ X) (hXY : X ≤ Y)
    (hs : A * B * 3 * Y ≤ ε / (K + 1)) :
    (T : ℝ) * (((J : ℝ) + 1) * (3 * ((K : ℝ) + 1))) * X ≤ ε := by
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans hT
  have hB : 0 ≤ B := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hK : (0 : ℝ) < K + 1 := by positivity
  have h1 : (T : ℝ) * (((J : ℝ) + 1) * (3 * ((K : ℝ) + 1))) ≤ A * (B * (3 * ((K : ℝ) + 1))) :=
    mul_le_mul hT (mul_le_mul_of_nonneg_right hJ (by positivity)) (by positivity) hA
  have h2 := mul_le_mul h1 hXY hX0 (by positivity)
  have h3 : A * (B * (3 * ((K : ℝ) + 1))) * Y = A * B * 3 * Y * (K + 1) := by ring
  have h4 := mul_le_mul_of_nonneg_right hs hK.le
  rw [div_mul_cancel₀ _ hK.ne'] at h4
  linarith

/-- **The union bound.** -/
theorem measure_union_le {Ω : Type*} [MeasurableSpace Ω] (P' : Measure Ω) {ℓ ℓin Cvol C c' ε : ℝ} {n K : ℕ}
    (f : ℝ → ℕ → Fin 3 → ℕ → Set Ω) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hCvol : 0 ≤ Cvol) (hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol)
    (hn : (n : ℝ) ^ 3 ≤ ℓin ^ Cvol) (hC : 0 ≤ C)
    (hs : (2 * Cvol * Real.log ℓin + 3) * (2 * Cvol * Real.log ℓin + 2) * 3 *
      (C * ℓin ^ Cvol * Real.exp (-(c' * ℓin ^ (1 / 1000 : ℝ))))  ≤ ε / (K + 1))
    (hf : ∀ sa, M8.IsCorrectionTime ℓ ℓin sa → ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ i, ∀ k, k ≤ K →
      P' (f sa j i k) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * ℓin ^ (1 / 1000 : ℝ))))) :
    P' {ω | ∃ sa, M8.IsCorrectionTime ℓ ℓin sa ∧ ∃ j, j ≤ M8.jFin ℓ ℓin ∧ ∃ i, ∃ k, k ≤ K ∧ ω ∈ f sa j i k} ≤
      ENNReal.ofReal ε := by
  set T := (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset with hT
  set I := T ×ˢ (Finset.range (M8.jFin ℓ ℓin + 1) ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (K + 1))) with hI
  set X := C * (n : ℝ) ^ 3 * Real.exp (-(c' * ℓin ^ (1 / 1000 : ℝ))) with hX
  have hmem : ∀ p ∈ I, M8.IsCorrectionTime ℓ ℓin p.1 ∧ p.2.1 ≤ M8.jFin ℓ ℓin ∧ p.2.2.2 ≤ K := by
    intro p hp
    simp only [hI, hT, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_range] at hp
    exact ⟨hp.1, by omega, by omega⟩
  have hsub : {ω | ∃ sa, M8.IsCorrectionTime ℓ ℓin sa ∧ ∃ j, j ≤ M8.jFin ℓ ℓin ∧ ∃ i, ∃ k, k ≤ K ∧ ω ∈ f sa j i k} ⊆
      ⋃ p ∈ I, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    rintro ω ⟨sa, hsa, j, hj, i, k, hk, hω⟩
    refine Set.mem_biUnion (x := (sa, j, i, k)) ?_ hω
    exact Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 hsa, Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj),
      Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le hk)⟩⟩⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le I _).trans
    ((Finset.sum_le_card_nsmul I _ (ENNReal.ofReal X) fun p hp => ?_).trans ?_))
  · obtain ⟨h1, h2, h3⟩ := hmem p hp
    exact hf _ h1 _ h2 _ _ h3
  · rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hI, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    have hJ := (count_facts hL hCvol (hL.trans hLℓ) hℓ2 (t := 0)).2
    have hL0 : 0 < ℓin := by linarith
    have hXY : X ≤ C * ℓin ^ Cvol * Real.exp (-(c' * ℓin ^ (1 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC) (Real.exp_pos _).le
    have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg hC (by positivity)) (Real.exp_pos _).le
    have := count_mul_le (card_correctionTimes_le hL hLℓ hCvol hℓ2) hJ hX0 hXY hs
    convert this using 2

end QD.M8DampingClaim
