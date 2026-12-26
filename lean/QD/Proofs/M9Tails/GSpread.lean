module

public import QD.Proofs.M9Tails.PsiSpread

/-!
# Lemma 14.18: the tails of `G' = G̃ - G̃ΨG̃`

"Expand the last inverse with ratio at most `J^{-0.1}` … In the retained terms truncate the factors of `G̃` … The remaining products
have range at most `J^{1+γ₄/20}`. Thus `G'` has both tails to the required precision at this radius."

Here `G̃` has blocks at most `b` and at most `ε` beyond `r₁`, `‖Ψ‖ ≤ ψ`, `‖Υ'‖ ≤ υ` with `ψυ ≤ 1/4`, and `W ≥ 1` bounds the row
sums `2|𝒜|ψ` of `Ψ₀` and `|Λ|b` of `G̃`. The `K` retained terms of `Ψ` have range `K(|𝒜|ρ + r₁) + |𝒜|ρ` and tails at most
`K² W^{2K+2} |Λ| ε`; the last term has norm at most `(2ψυ)^K ψ`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖T^K Y‖ ≤ θ^K ψ`. -/
lemma norm_pow_mul_le {T Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {θ ψ : ℝ} (hT : ‖T‖ ≤ θ) (hY : ‖Y‖ ≤ ψ) (K : ℕ) :
    ‖T ^ K * Y‖ ≤ θ ^ K * ψ := by
  induction K with
  | zero => simpa using hY
  | succ K ih =>
    rw [pow_succ', Matrix.mul_assoc]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hθ : 0 ≤ θ := (norm_nonneg _).trans hT
    calc ‖T‖ * ‖T ^ K * Y‖ ≤ θ * (θ ^ K * ψ) := mul_le_mul hT ih (norm_nonneg _) hθ
      _ = θ ^ (K + 1) * ψ := by ring

section Support

variable {At V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {ρ : ℕ}
  (hAt : IsUnit At) (hA' : IsUnit (At + V)) (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A)
  (hV : IsRangeOne V) (hρ : 1 ≤ ρ)
  {ψ υ b ε r₁ W : ℝ} (hψ : ‖psiOf At V‖ ≤ ψ) (hυ : ‖gBetween ρ A At‖ ≤ υ) (hψυ : ψ * υ ≤ 1 / 4)
  (hb : ∀ x y, ‖block At⁻¹ x y‖ ≤ b) (hε : ∀ x y : Λ, r₁ < (supDist x.1 y.1 : ℝ) → ‖block At⁻¹ x y‖ ≤ ε)
  (hb0 : 0 ≤ b) (hε0 : 0 ≤ ε) (hW : 1 ≤ W) (hWa : A.card * (2 * ψ) ≤ W) (hWb : Λ.card * b ≤ W)

include hAt hA' hVA hV hρ hψ hυ hψυ hb hε hb0 hε0 hW hWa hWb in
/-- **The tails of `Ψ`.** -/
theorem spread_psiOf (hr₁ : 0 ≤ r₁) (K : ℕ) :
    Spread (A.card * ψ) (K * (A.card * ρ + r₁) + A.card * ρ)
      (K * (K * W ^ (2 * K + 2) * (Λ.card * ε)) + Λ.card * ((2 * ψ * υ) ^ K * ψ)) (psiOf At V) := by
  have hψ0 : 0 ≤ ψ := (norm_nonneg _).trans hψ
  have hυ0 : 0 ≤ υ := (norm_nonneg _).trans hυ
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  set a : ℝ := A.card * (2 * ψ)
  set Rg : ℝ := Λ.card * b
  set tg : ℝ := Λ.card * ε
  have ha0 : 0 ≤ a := by positivity
  have hRg0 : 0 ≤ Rg := by positivity
  have htg0 : 0 ≤ tg := by positivity
  set rT : ℝ := A.card * ρ + r₁
  have hrA : (0 : ℝ) ≤ A.card * ρ := by positivity
  -- the pieces
  have hΥ : Spread Rg r₁ tg (gBetween ρ A At) :=
    Spread.of_bounds (fun x y => (norm_block_gBetween_le x y).trans (hb x y))
      (fun x y hxy => (norm_block_gBetween_le x y).trans (hε x y hxy)) hε0
  have hΨ₀ : Spread a (A.card * ρ) 0 (psiInside ρ A At V) :=
    spread_psiInside hVA hV hρ (norm_psiInside_le hAt hA' hVA hψ hυ hψυ)
  have hT : Spread (W * W) rT (W * tg) (-(psiInside ρ A At V * gBetween ρ A At)) :=
    (hΨ₀.mul hΥ).neg.mono (mul_le_mul hWa hWb hRg0 hW0) le_rfl (by
      rw [zero_mul, zero_add]; exact mul_le_mul_of_nonneg_right hWa htg0)
  have hWW : 1 ≤ W * W := by nlinarith
  have hterm : ∀ k ∈ range K, Spread (W ^ (2 * K + 1)) (K * rT + A.card * ρ) (K * W ^ (2 * K + 2) * tg)
      ((-(psiInside ρ A At V * gBetween ρ A At)) ^ k * psiInside ρ A At V) := by
    intro k hk
    have hkK : k ≤ K := (mem_range.1 hk).le
    have hp : (W * W) ^ k ≤ W ^ (2 * K) := by
      rw [← sq, ← pow_mul]
      exact pow_le_pow_right₀ hW (by omega)
    have hp0 : 0 ≤ (W * W) ^ k := pow_nonneg (mul_nonneg hW0 hW0) k
    refine ((hT.pow hWW (mul_nonneg hW0 htg0) k).mul hΨ₀).mono ?_ ?_ ?_
    · calc (W * W) ^ k * a ≤ W ^ (2 * K) * W := mul_le_mul hp hWa ha0 (pow_nonneg hW0 _)
        _ = W ^ (2 * K + 1) := by ring
    · have : (k : ℝ) * rT ≤ K * rT := mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) (add_nonneg hrA hr₁)
      linarith
    · rw [mul_zero, add_zero]
      have hk' : (k : ℝ) ≤ K := by exact_mod_cast hkK
      calc (k : ℝ) * (W * W) ^ k * (W * tg) * a ≤ K * W ^ (2 * K) * (W * tg) * W := by gcongr
        _ = K * W ^ (2 * K + 2) * tg := by ring
  have hsum := Spread.sum (range K) hterm
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  have hrem : Spread (Λ.card * ((2 * ψ * υ) ^ K * ψ)) (K * rT + A.card * ρ) (Λ.card * ((2 * ψ * υ) ^ K * ψ))
      ((-(psiInside ρ A At V * gBetween ρ A At)) ^ K * psiOf At V) := by
    refine Spread.of_norm (norm_pow_mul_le ?_ hψ K) _
    rw [norm_neg]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc ‖psiInside ρ A At V‖ * ‖gBetween ρ A At‖ ≤ 2 * ψ * υ :=
          mul_le_mul (norm_psiInside_le hAt hA' hVA hψ hυ hψυ) hυ (norm_nonneg _) (by positivity)
      _ = 2 * ψ * υ := rfl
  have hall := hsum.add hrem
  rw [← psiOf_series hAt hA' hVA hψ hυ hψυ K] at hall
  obtain ⟨hP1, hP2⟩ := proj_psiOf (At := At) hVA
  refine hall.of_support (fun x y => (QD.Lib.norm_block_le _ x y).trans hψ) fun x y hxy => ⟨?_, ?_⟩
  · by_contra hx
    rw [← hP1, QD.Lib.M9RemovalSupport.block_proj_mul] at hxy
    simp [hx] at hxy
  · by_contra hy
    rw [← hP2, QD.Lib.M9RemovalSupport.block_mul_proj] at hxy
    simp [hy] at hxy

include hAt hA' hVA hV hρ hψ hυ hψυ hb hε hb0 hε0 hW hWa hWb in
/-- **The tails of `G' = (Ã + V)⁻¹`.** -/
theorem spread_inv_add (hr₁ : 0 ≤ r₁) (K : ℕ) :
    Spread (Λ.card * b + Λ.card * b * (A.card * ψ) * (Λ.card * b))
      (r₁ + (K * (A.card * ρ + r₁) + A.card * ρ) + r₁)
      (Λ.card * ε + ((Λ.card * ε * (A.card * ψ) + Λ.card * b *
          (K * (K * W ^ (2 * K + 2) * (Λ.card * ε)) + Λ.card * ((2 * ψ * υ) ^ K * ψ))) * (Λ.card * b) +
        Λ.card * b * (A.card * ψ) * (Λ.card * ε))) (At + V)⁻¹ := by
  have hG : Spread (Λ.card * b) r₁ (Λ.card * ε) At⁻¹ := Spread.of_bounds hb hε hε0
  have hΨ := spread_psiOf hAt hA' hVA hV hρ hψ hυ hψυ hb hε hb0 hε0 hW hWa hWb hr₁ K
  rw [QD.Lib.M9RemovalSupport.inv_add_eq hAt hA', ← psiOf]
  have hrΨ : (0 : ℝ) ≤ K * (A.card * ρ + r₁) + A.card * ρ := by positivity
  exact (hG.mono le_rfl (by linarith) le_rfl).sub ((hG.mul hΨ).mul hG)

end Support

end QD.M9Tails
