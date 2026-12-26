module

public import QD.Proofs.M8Distances.CircLocApply
public import QD.Proofs.M8Distances.LeftGood
public import QD.Lib.BulkHalf
public import QD.Lib.ModDirection

/-!
# Lemma 13.8: the Jacobians along the insertion segment (proof of Lemma 13.7)

"The inverses of `Id - τX⁺⁺S` are bounded in operator norm by the proof of Lemma 13.7", where
"`‖τX⁺⁺S‖ ≤ μ + Cτ ≤ 1/2`". Along the segment `X⁺⁺_u = 𝒳(G_u, G_u)` moves by `(τ + η)‖X⁺⁺_u - X⁺⁺_0‖ ≤ ℓ_in^{-900}`
((13.18), `(τ + η)h² = 1`), so the bound persists: `tau_half_shift` (from `QD.Lib.BulkHalf.tau_twoRes_le_half`). The
second Jacobian of `M3LocderivClaim` at the conjugate pair is that of `𝒳(G^*, G^*) = 𝒳(G, G)^*`
(`twoRes_conjTranspose_self`).
`segment_normInv` gives both `NormInvAt` hypotheses of `farSum_groups_le`, `specGap_add_ne` its `Δ + τv_* ≠ 0`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `𝒳(G, G)` is symmetric. -/
lemma twoRes_transpose_self (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : (twoRes G G)ᵀ = twoRes G G := by
  ext x y
  simp only [Matrix.transpose_apply, twoRes]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- `𝒳(G^*, G^*) = 𝒳(G, G)^*`. -/
lemma twoRes_conjTranspose_self (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Gᴴ Gᴴ = (twoRes G G)ᴴ := by
  rw [QD.Lib.twoRes_conjTranspose]
  ext x y
  rw [Matrix.map_apply, Matrix.conjTranspose_apply, ← Matrix.transpose_apply (twoRes G G) x y, twoRes_transpose_self]

/-- **`‖τX'S‖ ≤ 1/2` and `‖τX'^*S‖ ≤ 1/2`** for `X'` within `1/8` (in `(τ + η)‖·‖`) of an `X` at distance `≤ μ ≤ 1/8` from `K`
with `τ‖K‖ ≤ 1/4`. -/
lemma tau_half_shift {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ η μ : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    {X X' K : Matrix Λ Λ ℂ} (hd : distSame τ η X K ≤ μ) (hK : τ * ‖K‖ ≤ 1 / 4) (hμ : μ ≤ 1 / 8)
    (hX : (τ + η) * ‖X' - X‖ ≤ 1 / 8) :
    ‖(τ : ℂ) • (X' * cplx S)‖ ≤ 1 / 2 ∧ ‖(τ : ℂ) • (X'ᴴ * cplx S)‖ ≤ 1 / 2 := by
  have hd' : distSame τ η X' K ≤ μ + 1 / 8 := by
    rw [distSame, QD.Lib.ResidualBox.matOpNorm_eq] at hd ⊢
    have h1 : ‖X' - K‖ ≤ ‖X' - X‖ + ‖X - K‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ τ + η)
    linarith
  have hdH : distSame τ η X'ᴴ Kᴴ ≤ μ + 1 / 8 := by
    rwa [distSame, ← Matrix.conjTranspose_sub, QD.Lib.ResidualBox.matOpNorm_eq, Matrix.l2_opNorm_conjTranspose,
      ← QD.Lib.ResidualBox.matOpNorm_eq, ← distSame]
  have hKH : τ * ‖Kᴴ‖ ≤ 1 / 4 := by rwa [Matrix.l2_opNorm_conjTranspose]
  exact ⟨QD.Lib.BulkHalf.tau_twoRes_le_half hS hτ hη hd' hK (by linarith),
    QD.Lib.BulkHalf.tau_twoRes_le_half hS hτ hη hdH hKH (by linarith)⟩

/-- **The two Jacobians of `M3LocderivClaim` at a point of the segment** satisfy `NormInv`. -/
theorem segment_normInv {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {t η μ : ℝ} (ht : t ≤ 1) (hη : 0 ≤ η)
    {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : Matrix Λ Λ ℂ} (hd : distSame (1 - t) η (twoRes G G) K ≤ μ)
    (hK : (1 - t) * ‖K‖ ≤ 1 / 4) (hμ : μ ≤ 1 / 8) (hX : (1 - t + η) * ‖twoRes G' G' - twoRes G G‖ ≤ 1 / 8)
    {Wt Kp A : ℝ} (hW : 2 ≤ Wt) (hKp : 1 ≤ Kp) (hA : 2 ≤ A) :
    NormInvAt Wt Kp A (1 - ((1 - t : ℝ) : ℂ) • (twoRes G' G' * cplx S)) ∧
      NormInvAt Wt Kp A (1 - ((1 - t : ℝ) : ℂ) • (twoRes G'ᴴ G'ᴴ * cplx S)) := by
  obtain ⟨h1, h2⟩ := tau_half_shift hS (by linarith) hη hd hK hμ hX
  rw [twoRes_conjTranspose_self]
  exact ⟨normInv_of_small hW hKp hA h1, normInv_of_small hW hKp hA h2⟩

/-- `Δ + τv_* ≠ 0` at the conjugate pair of a bulk parameter. -/
lemma specGap_add_ne {z : ℂ} (him : 0 < z.im) (hre : |z.re| < 2) {t : ℝ} (ht : t ≤ 1) :
    specGap z (conj z) + ((1 - t : ℝ) : ℂ) * vStarPair (scStieltjes z) (scStieltjes (conj z)) ≠ 0 := by
  have hm := im_scStieltjes_pos_of_re him hre
  rw [specGap_conj_eq, vStar_conj_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  have : 0 ≤ (1 - t) * (scStieltjes z).im := mul_nonneg (by linarith) hm.le
  linarith

end QD.M8Distances
