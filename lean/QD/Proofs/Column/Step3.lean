module

public import QD.Proofs.Column.Psi
public import QD.Proofs.Column.Mixed
public import QD.Lib.Displacement

/-!
# Lemma 8.19: Step 3, the mixed splits with jumps

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Step 3** (proof of Lemma 8.19): with jumps, at the base order `q`, a mixed split with no middle factor is at
most
`3^{-2q} h̃² h² U`, by (8.11) for `h̃ ≤ h L^{10⁻⁸}` and by `M4WjClaim` otherwise. -/
lemma psiTerm_mixed_jump {S : Matrix Λ Λ ℝ} (hSsymm : ∀ x y, S x y = S y x) (hSnn : ∀ x y, 0 ≤ S x y) (g₀ : Λ → ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) {h ht U R L : ℝ} {q : ℕ}
    (hU0 : 0 < U) (hh0 : 0 < h) (hht0 : 0 < ht) (hL0 : 0 < L) (hR0 : 0 < R)
    (hq0 : q ≠ 0) (hbig : 36 * 9 ^ q ≤ L ^ (1 / 10 ^ 8 : ℝ)) (hR4 : R ^ 4 ≤ L ^ (1 / 10 ^ 8 : ℝ))
    (k₁ k₃ : Fin 3 → ℕ) (hk13 : multiIndexAbs k₁ + multiIndexAbs k₃ = q)
    (hO : ht ≤ h * L ^ (1 / 10 ^ 8 : ℝ) → ∀ y, ∑ x, M4.weightField S g₀ x *
        ((displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k₁) ^ 2) * blockSq G x y ≤
      (3 : ℝ) ^ (-(2 * (q : ℝ))) / 100 *
        ((ht ^ 2) ^ (1 - (multiIndexAbs k₁ : ℝ) / q) * (h ^ 2) ^ ((multiIndexAbs k₁ : ℝ) / q)) * (g₀ y).im)
    (horb : ∑ y, M4.weightField S g₀ y * M3.columnWeight (orbDisplaceNorm γ k₃ G) x₀ ψ y ≤
      12 * ((ht ^ 2) ^ (1 - (multiIndexAbs k₃ : ℝ) / q) * (h ^ 2) ^ ((multiIndexAbs k₃ : ℝ) / q)) * U)
    (hwj : ∀ y, ∑ x, M4.weightField S g₀ x * blockSq G x y *
        ((displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k₁) ^ 2) ≤ 6 * R ^ 2 * h ^ 2 * (g₀ y).im)
    (hcol : ∑ y, M4.weightField S g₀ y * M3.columnWeight (orbDisplaceNorm γ k₃ G) x₀ ψ y ≤ 6 * R ^ 2 * h ^ 2 * U) :
    M4.psiTerm S g₀ G x₀ ψ γ k₁ 0 k₃ ≤ ht ^ 2 * h ^ 2 * U / 9 ^ q := by
  set W : Λ → ℝ := M4.weightField S g₀ with hW
  set gi : Λ → ℝ := fun y => (g₀ y).im with hgi
  set p : Λ → ℝ := fun y => M3.columnWeight G x₀ ψ y with hp
  have hp0 : ∀ y, 0 ≤ p y := QD.Lib.columnWeight_nonneg G x₀ ψ
  have eW : W = S *ᵥ gi := rfl
  have hfac : ∀ B₁ B₃ : ℝ, 0 ≤ B₁ →
      (∀ y, ∑ x, W x * blockSq G x y * ((displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k₁) ^ 2) ≤
        B₁ * gi y) →
      ∑ y, W y * p y * ((displacementMonomial k₃ (y.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k₃) ^ 2) ≤ B₃ →
      M4.psiTerm S g₀ G x₀ ψ γ k₁ 0 k₃ ≤ B₁ * B₃ := by
    intro B₁ B₃ hB1 hx hlast
    rw [psiTerm_zero_eq S g₀ G x₀ ψ hγ0]
    exact sum_factor S hSsymm hSnn (blockSq G)
      (fun x y => (displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k₁) ^ 2) gi p
      (fun y => (displacementMonomial k₃ (y.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k₃) ^ 2) hp0
      (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) hB1 hx hlast
  have hlastsum : ∑ y, W y * p y * ((displacementMonomial k₃ (y.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k₃) ^ 2) =
      ∑ y, W y * M3.columnWeight (orbDisplaceNorm γ k₃ G) x₀ ψ y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [columnWeight_displace, hp]
    ring
  have h9q : (0 : ℝ) < 9 ^ q := by positivity
  rcases le_or_gt ht (h * L ^ (1 / 10 ^ 8 : ℝ)) with hcase | hcase
  · set θ₁ : ℝ := (multiIndexAbs k₁ : ℝ) / q with hθ₁
    set θ₃ : ℝ := (multiIndexAbs k₃ : ℝ) / q with hθ₃
    have hθ13 : θ₁ + θ₃ = 1 := by
      rw [hθ₁, hθ₃, ← add_div, ← Nat.cast_add, hk13, div_self]
      exact_mod_cast hq0
    set B1 : ℝ := (3 : ℝ) ^ (-(2 * (q : ℝ))) / 100 * ((ht ^ 2) ^ (1 - θ₁) * (h ^ 2) ^ θ₁) with hB1
    have hB10 : 0 ≤ B1 := mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num))
      (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (sq_nonneg _) _))
    have hx : ∀ y, ∑ x, W x * blockSq G x y * ((displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 /
        γ (multiIndexAbs k₁) ^ 2) ≤ B1 * gi y := by
      intro y
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hO hcase y)
      rw [mul_right_comm]
    set B3 : ℝ := 12 * ((ht ^ 2) ^ (1 - θ₃) * (h ^ 2) ^ θ₃) * U with hB3
    refine (hfac B1 B3 hB10 hx (hlastsum ▸ horb)).trans ?_
    have h3q : (3 : ℝ) ^ (-(2 * (q : ℝ))) = (9 ^ q)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      norm_num
    have hpow : ((ht ^ 2) ^ (1 - θ₁) * (h ^ 2) ^ θ₁) * ((ht ^ 2) ^ (1 - θ₃) * (h ^ 2) ^ θ₃) = ht ^ 2 * h ^ 2 := by
      rw [mul_mul_mul_comm, ← Real.rpow_add (pow_pos hht0 2), ← Real.rpow_add (pow_pos hh0 2), hθ13]
      have e2 : 1 - θ₁ + (1 - θ₃) = 1 := by linarith only [hθ13]
      rw [e2, Real.rpow_one, Real.rpow_one]
    have e : B1 * B3 = 12 / 100 * (ht ^ 2 * h ^ 2 * U / 9 ^ q) := by
      rw [hB1, hB3, h3q, ← hpow]
      ring
    rw [e]
    have h8 : 0 ≤ ht ^ 2 * h ^ 2 * U / 9 ^ q := div_nonneg (mul_nonneg (by positivity) hU0.le) h9q.le
    linarith only [h8]
  · refine (hfac _ _ (by positivity) hwj (hlastsum ▸ hcol)).trans ?_
    set l : ℝ := L ^ (1 / 10 ^ 8 : ℝ) with hl
    have hl0 : 0 < l := Real.rpow_pos_of_pos hL0 _
    have h11 : 36 * R ^ 4 * 9 ^ q ≤ l ^ 2 := by
      have e : 36 * R ^ 4 * 9 ^ q = R ^ 4 * (36 * 9 ^ q) := by ring
      rw [e, sq]
      exact mul_le_mul hR4 hbig (by positivity) hl0.le
    have h12 : h ^ 2 * l ^ 2 ≤ ht ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hh0.le hl0.le) hcase.le 2
    rw [le_div_iff₀ h9q]
    have h13 := mul_le_mul_of_nonneg_left h11 (mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg h)) hU0.le)
    have h14 := mul_le_mul_of_nonneg_left h12 (mul_nonneg (sq_nonneg h) hU0.le)
    linarith only [h13, h14]

end QD.Column
