module

public import QD.Proofs.M8Distances.DispJump
public import QD.Proofs.M8Distances.SegBand

/-!
# Lemma 13.8, Step 4: the displacement jump at a correction, deterministic core (proof of Lemma 13.8)

`displacementError_jump` needs the band bound `ℓ_in^{-10⁻⁸q_*}` at both sides. At the right side of a correction the band comes
from (13.19) at the left side and the change clause of (13.17) (`segment_far_block_le`), with the factor `2`. Here both
far-block bounds are `2ℓ_in^{-10⁻⁸q_*}`, absorbed by applying `farPart_le` to `2B`:
* `disp_jump_core`: `e(X⁺_{t⁺}) ≤ e(X⁺_{t⁻}) + ℓ_in^{-700}` from the band of `G`, the change clause for `G' - G`, (13.18),
  the multiplier bound and the sizes (`2B ≤ ℓ_in^{C_vol}`, `n³ ≤ ℓ_in^{C_vol}`, `10¹⁰C_vol < 10⁻⁸q_*`), while `h̃ ≤ 2h`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

open QD.Lib.CutoffMultiplier

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The jump of a displacement error at a correction** (deterministic core, band at the right side from the change clause). -/
theorem disp_jump_core (hM : 0 < M) {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ)
    (hχ01 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1) {i : Fin 3} {K : ℝ} (hK : MultBound χ i K) (hK0 : 0 ≤ K)
    {L Cvol B τ η : ℝ} {n qstar Q : ℕ} (hKL : K * 2 ^ 200 ≤ L ^ (99 : ℝ)) (hL : 2 ≤ L) (hC : 2 ≤ Cvol) (hn : 1 ≤ n)
    (hn3 : (n : ℝ) ^ 3 ≤ L ^ Cvol) (hcard : (Λ.card : ℝ) ≤ (n : ℝ) ^ 3)
    (hq : (10 : ℝ) ^ (10 : ℕ) * Cvol < (10 : ℝ) ^ (-8 : ℤ) * qstar) (hqQ : qstar ≤ Q)
    (hdiam : ∀ x y : Λ, |(((x.1 - y.1) i : ℤ) : ℝ)| ≤ n)
    (htot : 0 < τ + η) (hh : 1 ≤ heightLength τ η) (ht : 0 < heightLength τ 0)
    (hrh : heightLength τ 0 ≤ 2 * heightLength τ η) {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hB : 2 * B ≤ L ^ Cvol) (hG : ‖G‖ ≤ B) (hG' : ‖G'‖ ≤ B)
    (hb : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
      heightLength τ 0 * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| →
        ‖block G'' x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * qstar))
    (hch : ∀ k ∈ M8.ordersUpTo Q, ∀ x y : Λ,
      matOpNorm (siteProj M x * orbDisplaceNorm (QD.M3.jumpDenominators L (heightLength τ 0) qstar) k (G' - G) *
        siteProj M y) ≤ L ^ (-1000 : ℝ))
    (hX : ‖twoRes G' G'ᴴ - twoRes G Gᴴ‖ ≤ L ^ (-900 : ℝ) * heightLength τ η ^ 2) (Kw : Matrix Λ Λ ℂ) :
    displacementError τ η i (twoRes G' G'ᴴ) Kw ≤ displacementError τ η i (twoRes G Gᴴ) Kw + L ^ (-700 : ℝ) := by
  have hL0 : 0 < L := by linarith
  set β := L ^ (-(1 / 10 ^ 8 : ℝ) * qstar) with hβdef
  have hβ : 0 ≤ β := (Real.rpow_pos_of_pos hL0 _).le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hG
  have hr : 0 < heightLength τ 0 * L ^ (3 / 10 ^ 8 : ℝ) := mul_pos ht (Real.rpow_pos_of_pos hL0 _)
  have hb2 : ∀ (i : Fin 3) (x y : Λ), heightLength τ 0 * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| →
      ‖block G x y‖ ≤ 2 * β := fun i x y hfar => by
    have h := hb G (Set.mem_insert _ _) i x y hfar
    linarith
  have hb2' : ∀ (i : Fin 3) (x y : Λ), heightLength τ 0 * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| →
      ‖block G' x y‖ ≤ 2 * β := fun i x y hfar =>
    segment_far_block_le (by linarith) ht hqQ hb hch G' (Set.mem_insert _ _) i x y hfar
  have hfar := norm_twoRes_sub_far_le hM hr.le (by positivity) hG hG' hb2 hb2'
  have hjump := displacementError_jump_le hχ hχ01 hK hK0 htot hr (by positivity : (0 : ℝ) ≤ 2 * (2 * β * B))
    (twoRes G Gᴴ) (twoRes G' G'ᴴ) Kw hX hfar hdiam
  have hrh' : heightLength τ 0 * L ^ (3 / 10 ^ 8 : ℝ) ≤ 2 * heightLength τ η * L ^ (3 / 10 ^ 8 : ℝ) :=
    mul_le_mul_of_nonneg_right hrh (Real.rpow_pos_of_pos hL0 _).le
  have h1 := cutPart_le (by linarith) (by linarith) hr.le hrh' hK0 hKL
  have h2 := farPart_le (Λ.card : ℝ) hL hC hn hn3 hcard hq (by positivity : (0 : ℝ) ≤ 2 * B) hB hh
  have e : (2 : ℝ) * (2 * β * B) = 2 * (β * (2 * B)) := by ring
  rw [e] at hjump
  rw [← hβdef] at h2
  linarith [two_rpow_neg_le hL]

end QD.M8Distances
