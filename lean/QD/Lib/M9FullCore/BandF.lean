module

public import QD.Lib.M9FullCore.LocPoly
public import QD.Defs.M1.Transforms

/-!
# Lemma 14.20: the banded transfer matrix (Step 3)

The transfer `𝓕 = 1 - (1 + τX(1 - S))⁻¹τX` is replaced by `𝓕_L = 1 - P_m(Y_b)τX_b`, where `X_b`
is a truncation of `X` of range `r`, `Y_b = 1 + τX_b(1 - S)` and `P_m = polyInverse β m` is the polynomial inverse of
`PolyinverseClaim`. `𝓕_L` has range `(2m+1)(r+1) + r` (`rng_transferL`); its rows on a ball agree on a cube and a subcube when
those
of `X_b` and `S` agree on a larger ball (`Agr.transferL`); it differs from `𝓕` by
`‖Y⁻¹ - P_m(Y_b)‖‖τX_b‖ + ‖Y⁻¹‖‖τ(X - X_b)‖` (`norm_transfer_sub_transferL_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- The banded transfer matrix `1 - P_m(1 + τX_b(1 - S))τX_b`. -/
noncomputable def transferL {n : Type*} [Fintype n] [DecidableEq n] (Sc : Matrix n n ℂ) (τ : ℝ) (β : ℂ) (m : ℕ)
    (Xb : Matrix n n ℂ) : Matrix n n ℂ :=
  1 - QD.polyInverse β m (1 + (τ : ℂ) • (Xb * (1 - Sc))) * ((τ : ℂ) • Xb)

/-- The matrix `1 + τX_b(1 - S)` inverted in `transferL`. -/
noncomputable def matY {n : Type*} [Fintype n] [DecidableEq n] (Sc : Matrix n n ℂ) (τ : ℝ) (Xb : Matrix n n ℂ) :
    Matrix n n ℂ :=
  1 + (τ : ℂ) • (Xb * (1 - Sc))

lemma transferL_eq {n : Type*} [Fintype n] [DecidableEq n] (Sc : Matrix n n ℂ) (τ : ℝ) (β : ℂ) (m : ℕ)
    (Xb : Matrix n n ℂ) : transferL Sc τ β m Xb = 1 - QD.polyInverse β m (matY Sc τ Xb) * ((τ : ℂ) • Xb) := rfl

lemma rng_matY {r : ℝ} (hr : 0 ≤ r) {Sc Xb : Matrix Λ Λ ℂ} (hS : Rng id 1 Sc) (hX : Rng id r Xb) (τ : ℝ) :
    Rng id (r + 1) (matY Sc τ Xb) :=
  (Rng.one (by linarith)).add (Rng.smul _ (Rng.mul hX (Rng.sub' (Rng.one zero_le_one) hS) le_rfl))

/-- The range of the banded transfer matrix. -/
lemma rng_transferL {r : ℝ} (hr : 0 ≤ r) {Sc Xb : Matrix Λ Λ ℂ} (hS : Rng id 1 Sc) (hX : Rng id r Xb) (τ : ℝ)
    (β : ℂ) (m : ℕ) : Rng id ((2 * m + 1) * (r + 1) + r) (transferL Sc τ β m Xb) := by
  rw [transferL_eq]
  refine Rng.sub' (Rng.one (by positivity)) (Rng.mul ?_ (Rng.smul _ hX) le_rfl)
  exact rng_polyInverse' (by linarith) β m (rng_matY hr hS hX τ)

/-- The banded transfer matrix differs from the transfer matrix by the error of the polynomial inverse and of the truncation. -/
lemma norm_transfer_sub_transferL_le {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (τ : ℝ) (β : ℂ)
    (m : ℕ) (X Xb : Matrix n n ℂ) :
    ‖transfer S τ X - transferL (cplx S) τ β m Xb‖ ≤
      ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ - QD.polyInverse β m (matY (cplx S) τ Xb)‖ * ‖(τ : ℂ) • Xb‖ +
        ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ * ‖(τ : ℂ) • (X - Xb)‖ := by
  have e : ∀ Yi P A B : Matrix n n ℂ, (1 - Yi * A) - (1 - P * B) = -((Yi - P) * B + Yi * (A - B)) := by
    intro Yi P A B
    noncomm_ring
  rw [transfer, transferL_eq, e, ← smul_sub, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- The matrices inverted by the transfer and by its banded form differ by `‖τ(X - X_b)‖‖1 - S‖`. -/
lemma norm_matY_sub_le {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (τ : ℝ) (X Xb : Matrix n n ℂ) :
    ‖(1 + (τ : ℂ) • (X * (1 - cplx S))) - matY (cplx S) τ Xb‖ ≤ ‖(τ : ℂ) • (X - Xb)‖ * ‖1 - cplx S‖ := by
  have e : (1 + (τ : ℂ) • (X * (1 - cplx S))) - matY (cplx S) τ Xb = ((τ : ℂ) • (X - Xb)) * (1 - cplx S) := by
    rw [matY, Matrix.smul_mul, Matrix.sub_mul, smul_sub]
    abel
  rw [e]
  exact norm_mul_le _ _

namespace Agr

variable {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ : ℝ}

/-- Agreement of `1 + τX_b(1 - S)`. -/
lemma matY {r ηX ηS X : ℝ} (hr : 0 ≤ r) (τ : ℝ) {Sc Xb : Matrix Λ Λ ℂ} {Sc₂ Xb₂ : Matrix Λ₂ Λ₂ ℂ}
    (hX₂r : Rng id r Xb₂) (hX₂n : ‖Xb₂‖ ≤ X) (hSn : ‖1 - Sc‖ ≤ 2) (hR : ∀ y : Λ, y.1 ∈ ball x (ρ + r) → y.1 ∈ Λ₂)
    (hX : Agr h x ρ ηX Xb Xb₂) (hS : Agr h x (ρ + r) ηS Sc Sc₂) :
    Agr h x ρ (‖(τ : ℂ)‖ * (ηX * 2 + X * ηS)) (QD.Lib.M9FullCore.matY Sc τ Xb) (QD.Lib.M9FullCore.matY Sc₂ τ Xb₂) := by
  have h1 : Agr h x ρ 0 1 1 := one fun y hy => hR y (ball_mono (by linarith) hy)
  have h2 := (one hR).sub hS
  have h3 := hX.mul h2 hX₂r hX₂n hSn
  have h4 := h1.add (h3.smul (τ : ℂ))
  refine h4.mono (le_of_eq ?_)
  ring

/-- **Agreement of the banded transfer matrix** (proof of Lemma 14.20). -/
lemma transferL {r ηX ηS X y p tX : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (τ : ℝ) (β : ℂ) (m : ℕ) {Sc Xb : Matrix Λ Λ ℂ}
    {Sc₂ Xb₂ : Matrix Λ₂ Λ₂ ℂ} (hS₁ : Rng id 1 Sc) (hS₂ : Rng id 1 Sc₂) (hXr : Rng id r Xb) (hX₂r : Rng id r Xb₂)
    (hX₂n : ‖Xb₂‖ ≤ X) (hSn : ‖1 - Sc‖ ≤ 2) (hYn : ‖QD.Lib.M9FullCore.matY Sc τ Xb‖ ≤ y)
    (hY₂n : ‖QD.Lib.M9FullCore.matY Sc₂ τ Xb₂‖ ≤ y) (hPn : ‖QD.polyInverse β m (QD.Lib.M9FullCore.matY Sc₂ τ Xb₂)‖ ≤ p)
    (htX : ‖(τ : ℂ) • Xb‖ ≤ tX)
    (hR : ∀ w : Λ, w.1 ∈ ball x (ρ + (2 * m + 1) * (r + 1) + r) → w.1 ∈ Λ₂)
    (hX : Agr h x (ρ + (2 * m + 1) * (r + 1)) ηX Xb Xb₂)
    (hS : Agr h x (ρ + (2 * m + 1) * (r + 1) + r) ηS Sc Sc₂) :
    Agr h x ρ (‖β‖ * (m * ((1 + ‖β‖ * y ^ 2) ^ m * (2 * m * ‖β‖ * y ^ 2 + 1) *
        (‖(τ : ℂ)‖ * (ηX * 2 + X * ηS)))) * tX + p * (‖(τ : ℂ)‖ * ηX))
      (QD.Lib.M9FullCore.transferL Sc τ β m Xb) (QD.Lib.M9FullCore.transferL Sc₂ τ β m Xb₂) := by
  have hm : (0 : ℝ) ≤ (2 * m + 1) * (r + 1) := by positivity
  have hY := matY hr τ hX₂r hX₂n hSn hR hX hS
  have hP := polyInverse (by linarith : (0 : ℝ) ≤ r + 1) hy β m (rng_matY hr hS₁ hXr τ) (rng_matY hr hS₂ hX₂r τ)
    hYn hY₂n (fun w hw => hR w (ball_mono (by linarith) hw)) hY
  have hM := hP.mul (hX.smul (τ : ℂ)) (rng_polyInverse' (by linarith) β m (rng_matY hr hS₂ hX₂r τ)) hPn htX
  have h1 : Agr h x ρ 0 1 1 := one fun w hw => hR w (ball_mono (by linarith) hw)
  have h2 := h1.sub hM
  rw [transferL_eq, transferL_eq]
  refine h2.mono (le_of_eq ?_)
  ring

end Agr

end QD.Lib.M9FullCore
