module

public import QD.Proofs.M6DistanceClaim.Chain
public import QD.Defs.M1.Shifted

/-!
# `M6DistanceClaim`: the chain of comparisons for the distance

The chain property (C) of Proposition 5.9 for the distance `dist_τ` and a reference, and its use: if the data at each time of
the chain are within `δ` of the reference and each comparison of Lemma 10.7 is at most `ε`, with `δ + ε ≤ R₀`, then both
data of each comparison lie in the neighborhood of Proposition 5.9 and the last data are within `C k ε` of the direct
continuation of the first (§10.4, "We next sum the comparisons … by the second assertion of Proposition 5.9").
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M6DistanceClaim

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The chain property (C) of Proposition 5.9 for `d_t = distOpp S 𝒬 (1 - t) Δ v_*` and the reference `ref`. -/
def ChainProp (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Δ vs : ℂ) (ref : ℝ → Matrix Λ Λ ℂ) (R₀ C : ℝ) : Prop :=
  ∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℂ) (X : ℕ → Matrix Λ Λ ℂ),
    0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 → 0 < ‖Δ‖ + (1 - ss k) →
    (∀ j ≤ k, WardPair S (1 - ss j) Δ (v j) (X j)) →
    (∀ j, 1 ≤ j → j ≤ k →
      IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
      distOpp S 𝒬 (1 - ss j) Δ vs (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (fun _ => vs)
          (ref (ss j)) ≤ ENNReal.ofReal R₀ ∧
      distOpp S 𝒬 (1 - ss j) Δ vs (v j) (X j) (fun _ => vs) (ref (ss j)) ≤ ENNReal.ofReal R₀) →
    IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
      distOpp S 𝒬 (1 - ss k) Δ vs (v k) (X k) (v 0) (continuation S (ss k - ss 0) (X 0)) ≤
        ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
          distOpp S 𝒬 (1 - ss j) Δ vs (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (v j) (X j)

/-- Summing the comparisons along a chain whose data are near the reference. -/
lemma chain_run {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Δ vs : ℂ} {ref : ℝ → Matrix Λ Λ ℂ} {R₀ C : ℝ}
    (hC : ChainProp S 𝒬 Δ vs ref R₀ C) (hC0 : 0 ≤ C) (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℂ)
    (X : ℕ → Matrix Λ Λ ℂ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hR : δ + ε ≤ R₀) (h0 : 0 ≤ ss 0)
    (hmono : ∀ j < k, ss j ≤ ss (j + 1)) (hk : ss k ≤ 1) (hpos : 0 < ‖Δ‖ + (1 - ss k))
    (hτ : ∀ j ≤ k, 0 ≤ (1 - ss j) + ‖Δ‖) (hW : ∀ j ≤ k, WardPair S (1 - ss j) Δ (v j) (X j))
    (hnear : ∀ j ≤ k, distOpp S 𝒬 (1 - ss j) Δ vs (v j) (X j) (fun _ => vs) (ref (ss j)) ≤ ENNReal.ofReal δ)
    (hcmp : ∀ j, 1 ≤ j → j ≤ k → IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
      distOpp S 𝒬 (1 - ss j) Δ vs (v j) (X j) (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) ≤
        ENNReal.ofReal ε) :
    IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
      distOpp S 𝒬 (1 - ss k) Δ vs (v k) (X k) (v 0) (continuation S (ss k - ss 0) (X 0)) ≤
        ENNReal.ofReal (C * (k * ε)) := by
  obtain ⟨hU, hd⟩ := hC k ss v X h0 hmono hk hpos hW fun j hj1 hjk => by
    obtain ⟨hu, hc⟩ := hcmp j hj1 hjk
    refine ⟨hu, ?_, (hnear j hjk).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
    exact (cont_near S 𝒬 Δ vs (hτ j hjk) (v j) (v (j - 1)) (X j) _ _ hδ hε (hnear j hjk) hc).trans
      (ENNReal.ofReal_le_ofReal hR)
  refine ⟨hU, hd.trans ?_⟩
  rw [ENNReal.ofReal_mul hC0]
  refine mul_le_mul_right ?_ _
  refine sum_Icc_le fun j hj1 hjk => ?_
  rw [distOpp_symm]
  exact (hcmp j hj1 hjk).2

end QD.M6DistanceClaim
