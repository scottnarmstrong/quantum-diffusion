module

public import QD.Proofs.M6Relative.GenericInv
public import QD.Proofs.M6Relative.GenericBand
public import QD.Lib.BlockDecay

/-!
# Lemma 10.7, Step 3 (generic): the hypotheses of Lemma 7.10 at one time from the closed conditions (proof of Lemma 10.7)

"the matrices inverted after `G` in (10.12), (10.26) and (10.28) and their inverses have bounded norms";
  "exponential conjugation of the range-one inverse, with `‖G‖ ≤ Ch₀²` and bounded off-diagonal blocks of `H^Λ_s`";
  "shell summation using `‖G_{xy}‖ ≤ C_op p(x, y)`".

Deterministic, at one time `t ≤ s' < 1` of a horizon `s'` at a real parameter:
* `normInv_mono`: `NormInv W K A Z` is monotone in `A`.
* `normInvs_real`: from the inverse `J` of the Jacobian with `‖J‖ ≤ C` (`Setup.Base`) and the distance
  `‖X⁺ - K_t(1,1)‖ ≤ ε(1 - t)⁻¹` (`matrixCond`, `real_kernel`), the five `NormInv`s of Lemma 7.10 with one constant
  `A ≥ 20 + C`: the Jacobian in both orientations, both continuation factors and the transfer of (10.28).
* `band_near` (the band at `W = M`): the positivity bound `Re X⁺ ≤ C_pos p²` (`locCond`) and the error bound
  `√(M C_pos)·54(1 + C_pr q h)^{q/2}(1 + w)^{(7-q)/2} ≤ ε` give `M3.HasBlockSumBandApprox w ε G`.
* `band_far` (the band at `W = n + M`, `M7aExpConjClaim`): `‖H‖ ≤ C_H` (`locCond`), `‖G‖ ≤ b₂` and
  `|Λ|·2b₂exp(-cw/(1 + 2C_H b₂)) ≤ ε` give `M3.HasBlockSumBandApprox w ε G`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.ContinuationInverses

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A normalized inverse bound is monotone in the constant. -/
lemma normInv_mono {Z : Matrix Λ Λ ℂ} {W K A A' : ℝ} (h : Lib.Locality.NormInv W K A Z) (hA : A ≤ A') :
    Lib.Locality.NormInv W K A' Z := by
  obtain ⟨hU, hI, l, hl, h1, h2⟩ := h
  exact ⟨hU, hI, l, hl, h1.trans hA, h2.trans hA⟩

/-- **The five `NormInv`s of Lemma 7.10** at one time `t ≤ s' < 1` at a real parameter. -/
theorem normInvs_real {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {t s' ε C A W K : ℝ} (ht : 0 ≤ t) (hts : t ≤ s')
    (hs1 : s' < 1) (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {J : Matrix Λ Λ ℂ}
    (hJ : (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) * J = 1) (hJn : ‖J‖ ≤ C)
    (hX : ‖twoRes G Gᴴ - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹) (hK : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹)
    (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε) (hA : 20 + C ≤ A) (hW : A ≤ W ^ K) :
    (∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      Lib.Locality.NormInv W K A (1 - ((1 - t : ℝ) : ℂ) • (twoRes G' G' * cplx S))) ∧
    Lib.Locality.NormInv W K A (1 - ((s' - t : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) ∧
    Lib.Locality.NormInv W K A (1 - ((s' - t : ℝ) : ℂ) • (cplx S * twoRes G Gᴴ)) ∧
    Lib.Locality.NormInv W K A (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) (twoRes G Gᴴ) * (1 - cplx S))) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hJn
  have ht1 : 0 < 1 - t := by linarith
  have hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hJ)
  have hI : matOpNorm (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S))⁻¹ ≤ C + 2 := by
    rw [Matrix.inv_eq_right_inv hJ]
    exact hJn.trans (by linarith)
  have hXn : (1 - t) * ‖twoRes G Gᴴ‖ ≤ C + 2 := by
    have h1 := norm_le_norm_add_norm_sub' (twoRes G Gᴴ) (walkKernel S t 1 1)
    have h2 : ‖twoRes G Gᴴ‖ ≤ (ε + 1) * (1 - t)⁻¹ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 ht1.le
    rw [mul_comm (ε + 1), ← mul_assoc, mul_inv_cancel₀ ht1.ne', one_mul] at h3
    linarith
  have hWC : C + 2 ≤ W ^ K := by linarith
  have hjac := normInv_jacobian hS ht1.le G hU hI hXn hWC
  have hH : 0 ≤ (1 - t)⁻¹ := (inv_pos.2 ht1).le
  obtain ⟨hc1, hc2⟩ := normInv_cont hS (sub_nonneg.2 hts) hH hδH hK hX (hε.trans (by norm_num)) (by linarith : 8 ≤ A) hW
  refine ⟨fun G' hG' => normInv_mono (hjac G' hG') (by linarith), hc1, hc2, ?_⟩
  exact normInv_transfer hS ht hts hs1 hδH hX hK hε hε0 (by linarith) hW

/-- A band approximation with error `ε` also has every larger error. -/
lemma band_mono {w ε ε' : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : M3.HasBlockSumBandApprox w ε G) (hε : ε ≤ ε') :
    M3.HasBlockSumBandApprox w ε' G := by
  obtain ⟨Z, hZ, h1, h2⟩ := h
  exact ⟨Z, hZ, fun x => (h1 x).trans hε, fun y => (h2 y).trans hε⟩

/-- **The band at `W = M`** from the positivity stopping bound, beyond the width `w`. -/
theorem band_near {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Cpr q h Cpos w ε : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q)
    (hh : 0 < h) (hCpos : 0 ≤ Cpos) (hw : 0 ≤ w)
    (hpos : ∀ x y : Λ, (twoRes G Gᴴ x y).re ≤ Cpos * M6.sqProfile Cpr q h x.1 y.1)
    (hε : √(M * Cpos) * (54 * (1 + Cpr * q * h) ^ (q / 2) * (1 + w) ^ ((7 - q) / 2)) ≤ ε) :
    M3.HasBlockSumBandApprox w ε G :=
  band_mono (band_of_profile (Real.sqrt_nonneg _) (by positivity) (by linarith) hw
    (norm_block_le_profile hC hq hh hCpos hpos)) hε

/-- **The band at `W = n + M`** from `M7aExpConjClaim`, for the resolvent of a range-one input with `‖H‖ ≤ C_H`.
-/
theorem band_far (hE : QD.M7aExpConjClaim.Stmt) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), IsRangeOne H →
      ∀ (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ), IsUnit (shiftedArg H S s z g) →
      ∀ CH b₂ w ε : ℝ, 0 ≤ CH → 0 < b₂ → 0 ≤ w → ‖H‖ ≤ CH → ‖shiftedResolvent H S s z g‖ ≤ b₂ →
        Fintype.card Λ * (2 * b₂ * Real.exp (-(c * w) / (1 + 2 * CH * b₂))) ≤ ε →
        M3.HasBlockSumBandApprox w ε (shiftedResolvent H S s z g) := by
  obtain ⟨c, hc, h⟩ := hasBlockSumBandApprox_shiftedResolvent hE
  refine ⟨c, hc, fun Λ M H hH S s z g hu CH b₂ w ε hCH hb₂ hw hHn hG hε => ?_⟩
  have hoff : ‖H - Matrix.of (fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0)‖ ≤ 2 * CH := by
    refine (norm_sub_le _ _).trans ?_
    have := QD.Lib.BlockDecay.norm_blockDiagonal_le H hCH hHn
    linarith
  refine band_mono (h Λ M H hH S s z g hu (2 * CH) b₂ w (by linarith) hb₂ hw hoff hG) hε

end QD.M6Relative
