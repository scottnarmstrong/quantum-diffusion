module

public import QD.Lib.DMGood
public import QD.Defs.M13.Solution
public import QD.Lib.DMGoodQuad

/-!
# Proposition 21.1: the quadratic form of a `GoodDM` matrix

`0 ≤ q·𝒟q ≤ 3|q|²` and `|q·𝒟q - q'·𝒟q'| ≤ 3|q - q'| |q + q'|` (Cauchy–Schwarz for the positive form `𝒟`), used to move the
frequency from a mesh point to `q` in `e^{-|t| q·𝒟q}` (proof of Proposition 21.1).
-/

@[expose] public section

open QD.Lib.DMGood
open scoped Matrix

namespace QD.Blocks

lemma dotProduct_self_eq_norm_sq (ξ : R3) : dotProduct (WithLp.ofLp ξ) (WithLp.ofLp ξ) = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, ← sq, sq_abs]

lemma dotProduct_mulVec_comm {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) (x y : Fin 3 → ℝ) :
    dotProduct x (D *ᵥ y) = dotProduct y (D *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD.eq, dotProduct_comm]

/-- Cauchy–Schwarz for the form of a `GoodDM` matrix. -/
lemma sq_dotProduct_mulVec_le {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) (x y : Fin 3 → ℝ) :
    dotProduct x (D *ᵥ y) ^ 2 ≤ dotProduct x (D *ᵥ x) * dotProduct y (D *ᵥ y) := by
  set P := dotProduct x (D *ᵥ x)
  set Q := dotProduct y (D *ᵥ y)
  set B := dotProduct x (D *ᵥ y)
  have hexp : ∀ s : ℝ, dotProduct (x + s • y) (D *ᵥ (x + s • y)) = P + 2 * s * B + s ^ 2 * Q := by
    intro s
    have hc := dotProduct_mulVec_comm hD.1 y x
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at *
    rw [hc]
    ring
  have hnn : ∀ s : ℝ, 0 ≤ P + 2 * s * B + s ^ 2 * Q := fun s => (hexp s) ▸ (hD.2 _).1
  have hQ0 : 0 ≤ Q := (hD.2 y).1
  have hP0 : 0 ≤ P := (hD.2 x).1
  rcases hQ0.lt_or_eq with hQ | hQ
  · have h := hnn (-B / Q)
    have : P + 2 * (-B / Q) * B + (-B / Q) ^ 2 * Q = P - B ^ 2 / Q := by field_simp; ring
    rw [this, sub_nonneg, div_le_iff₀ hQ] at h
    linarith
  · by_cases hB : B = 0
    · rw [hB]
      nlinarith
    · exfalso
      have h := hnn (-(P + 1) / (2 * B))
      rw [← hQ] at h
      have : P + 2 * (-(P + 1) / (2 * B)) * B + (-(P + 1) / (2 * B)) ^ 2 * 0 = -1 := by field_simp; ring
      linarith

/-- `|q·𝒟q - q'·𝒟q'| ≤ 3|q - q'| |q + q'|`. -/
lemma abs_quadForm_sub_le {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) (a b : R3) :
    |quadForm D a - quadForm D b| ≤ 3 * ‖a - b‖ * ‖a + b‖ := by
  have heq : quadForm D a - quadForm D b = dotProduct (WithLp.ofLp (a - b)) (D *ᵥ WithLp.ofLp (a + b)) := by
    have hc := dotProduct_mulVec_comm hD.1 (WithLp.ofLp a) (WithLp.ofLp b)
    simp only [quadForm, WithLp.ofLp_sub, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, sub_dotProduct]
    rw [hc]
    ring
  rw [heq]
  have h := sq_dotProduct_mulVec_le hD (WithLp.ofLp (a - b)) (WithLp.ofLp (a + b))
  have h1 := (hD.2 (WithLp.ofLp (a - b))).2
  have h2 := (hD.2 (WithLp.ofLp (a + b))).2
  rw [dotProduct_self_eq_norm_sq] at h1 h2
  have h0a := (hD.2 (WithLp.ofLp (a - b))).1
  have h0b := (hD.2 (WithLp.ofLp (a + b))).1
  have hsq : dotProduct (WithLp.ofLp (a - b)) (D *ᵥ WithLp.ofLp (a + b)) ^ 2 ≤ (3 * ‖a - b‖ * ‖a + b‖) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ (3 * ‖a - b‖ ^ 2) * (3 * ‖a + b‖ ^ 2) := mul_le_mul h1 h2 h0b (by positivity)
      _ = (3 * ‖a - b‖ * ‖a + b‖) ^ 2 := by ring
  exact abs_le_of_sq_le_sq' hsq (by positivity) |> fun h => abs_le.2 h

end QD.Blocks
