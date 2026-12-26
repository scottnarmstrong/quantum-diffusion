module

public import QD.Proofs.M8Distances.CorrInputs
public import QD.Lib.Approx
public import QD.Lib.Walk

/-!
# Lemma 13.8: band approximations and part norms along the insertion segment (proof of Lemma 13.8)

* `segment_band_le`: from (13.19) at `u = 0` (`band_of_stopClauses`) and the change clauses of (13.17), `G_u` has a band
  approximation of range `b' ≥ h̃ℓ_in^{3·10⁻⁸}` and error `ε ≥ |Λ|·2ℓ_in^{-10⁻⁸q_*}` (`segment_bandApprox`, monotonicity).
* `card_mul_rpow_le`: `N·2L^{-10⁻⁸q_*} ≤ L^{-q}` for `N ≤ L^{C}`, `C + q + 1 ≤ 10⁻⁸q_*`, `L ≥ 2` (so `q_*` is chosen after `q`).
* `hsNorm_le_card_mul`: `‖Z‖_HS ≤ (dim)·‖Z‖` (the Hilbert-Schmidt bound of the parts in `segment_farSum_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Band approximations along the insertion segment.** -/
lemma segment_band_le {G Gu : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht : ℝ} {qs Q : ℕ} (hL : 1 < L) (hht : 0 < ht)
    (hq : qs ≤ Q)
    (hG : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
      ht * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G' x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * qs))
    (hch : ∀ k ∈ M8.ordersUpTo Q, ∀ x y : Λ,
      matOpNorm (siteProj M x * orbDisplaceNorm (QD.M3.jumpDenominators L ht qs) k (Gu - G) * siteProj M y) ≤
        L ^ (-1000 : ℝ))
    {b' ε : ℝ} (hb' : ht * L ^ (3 / 10 ^ 8 : ℝ) ≤ b') (hε : Fintype.card Λ * (2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs)) ≤ ε) :
    M3.HasBlockSumBandApprox b' ε Gu :=
  hasBlockSumBandApprox_mono (segment_bandApprox hL hht hq hG hch Gu (Set.mem_insert _ _)) hb' hε

/-- **`N·2L^{-10⁻⁸q_*} ≤ L^{-q}`** once `q_*` is large after `q` and `N ≤ L^C`. -/
lemma card_mul_rpow_le {L C q N : ℝ} {qs : ℕ} (hL : 2 ≤ L) (hN : N ≤ L ^ C)
    (hqs : C + q + 1 ≤ (1 / 10 ^ 8 : ℝ) * qs) : N * (2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs)) ≤ L ^ (-q) := by
  have hL0 : 0 < L := by linarith
  have h0 : 0 ≤ 2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs) := by positivity
  have h1 : 2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs) ≤ L ^ (1 : ℝ) * L ^ (-(1 / 10 ^ 8 : ℝ) * qs) := by
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  calc N * (2 * L ^ (-(1 / 10 ^ 8 : ℝ) * qs)) ≤ L ^ C * (L ^ (1 : ℝ) * L ^ (-(1 / 10 ^ 8 : ℝ) * qs)) :=
        (mul_le_mul_of_nonneg_right hN h0).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = L ^ (C + 1 + -(1 / 10 ^ 8 : ℝ) * qs) := by rw [Real.rpow_add hL0, Real.rpow_add hL0, mul_assoc]
    _ ≤ L ^ (-q) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- **`‖Z‖_HS ≤ (dim)·‖Z‖`.** -/
lemma hsNorm_le_card_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    hsNorm A ≤ Fintype.card n * ‖A‖ := by
  refine QD.Lib.Approx.hsNorm_le_of_sq (by positivity) ?_
  calc ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _i : n, ∑ _j : n, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (QD.Lib.Walk.norm_entry_le_norm A i j) 2
    _ = (Fintype.card n * ‖A‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end QD.M8Distances
