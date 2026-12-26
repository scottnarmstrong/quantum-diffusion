module

public import QD.Proofs.M8Distances.Step3Prob

/-!
# Lemma 13.8, Step 3 (numerics): each failure probability below a share of `ε/(5K_corr(j_fin + 1)|mesh|)`

The denominator `D = 5K_corr(j_fin + 1)|mesh|` is `≤ 15ℓ_in^{C_m + 3}` (`denom_le`), so a share `ε/(kD)` of the budget follows
from `C ℓ_in^A e^{-c'ℓ_in^{0.001}} ≤ ε/(k ℓ_in^B)` (`poly_exp_div_le`, with `k` absorbed into `ε`) and, for the blocks at
`w = Mℓ_in^{0.001}`, from `C ℓ_in^A e^{C'M - c'Mℓ_in^{0.001}} ≤ ε/ℓ_in^B` uniformly in `M ≥ 1` (`poly_exp_block_div_le`).
-/

@[expose] public section

namespace QD.M8Distances

/-- **A failure probability below `ε/D`** for `0 < D ≤ L^B`. -/
lemma poly_exp_div_le (C A B : ℝ) {c' ε : ℝ} (hC : 0 ≤ C) (hc' : 0 < c') (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ D : ℝ, 0 < D → D ≤ L ^ B →
      C * L ^ A * Real.exp (-c' * L ^ (0.001 : ℝ)) ≤ ε / D := by
  obtain ⟨L₀, hL₀, h⟩ := poly_exp_le (C / ε) (A + B) hc' one_pos
  refine ⟨L₀, hL₀, fun L hL D hD hDL => ?_⟩
  have hL0 : 0 < L := by linarith
  have h1 := h L hL
  rw [Real.rpow_add hL0] at h1
  have hX : 0 ≤ C * L ^ A * Real.exp (-c' * L ^ (0.001 : ℝ)) :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hL0.le _)) (Real.exp_pos _).le
  rw [le_div_iff₀ hD]
  calc C * L ^ A * Real.exp (-c' * L ^ (0.001 : ℝ)) * D ≤ C * L ^ A * Real.exp (-c' * L ^ (0.001 : ℝ)) * L ^ B :=
        mul_le_mul_of_nonneg_left hDL hX
    _ = ε * (C / ε * (L ^ A * L ^ B) * Real.exp (-c' * L ^ (0.001 : ℝ))) := by field_simp
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
    _ = ε := mul_one ε

/-- **A block failure probability below `ε/D`** for `0 < D ≤ L^B`, uniformly in `M ≥ 1`. -/
lemma poly_exp_block_div_le {C : ℝ} (hC : 0 ≤ C) (A B : ℝ) {C' c' ε : ℝ} (hC' : 0 ≤ C') (hc' : 0 < c') (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ M : ℝ, 1 ≤ M → ∀ D : ℝ, 0 < D → D ≤ L ^ B →
      C * L ^ A * Real.exp (C' * M - c' * (M * L ^ (0.001 : ℝ))) ≤ ε / D := by
  obtain ⟨L₀, hL₀, h⟩ := poly_exp_block_le (C := C / ε) (by positivity) (A + B) hC' hc' one_pos
  refine ⟨L₀, hL₀, fun L hL M hM D hD hDL => ?_⟩
  have hL0 : 0 < L := by linarith
  have h1 := h L hL M hM
  rw [Real.rpow_add hL0] at h1
  have hX : 0 ≤ C * L ^ A * Real.exp (C' * M - c' * (M * L ^ (0.001 : ℝ))) :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hL0.le _)) (Real.exp_pos _).le
  rw [le_div_iff₀ hD]
  calc C * L ^ A * Real.exp (C' * M - c' * (M * L ^ (0.001 : ℝ))) * D ≤
        C * L ^ A * Real.exp (C' * M - c' * (M * L ^ (0.001 : ℝ))) * L ^ B := mul_le_mul_of_nonneg_left hDL hX
    _ = ε * (C / ε * (L ^ A * L ^ B) * Real.exp (C' * M - c' * (M * L ^ (0.001 : ℝ)))) := by field_simp
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
    _ = ε := mul_one ε

end QD.M8Distances
