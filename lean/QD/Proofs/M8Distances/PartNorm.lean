module

public import QD.Defs.M8.Insertion
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order

/-!
# Lemma 13.8: the norm of a truncated part (proof of Lemma 13.6)

"`T` cuts the eigenvalues of modulus greater than `ℓ_in^{-10000}`": with `Ψ_Q ⪰ Id`, the part
`Ψ_Q^{-1/2} T_θ(Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}) Ψ_Q^{-1/2}` has norm at most `θ`.
* `boxWeight_sub_one_posSemidef`: `Ψ_Q - Id = ∑ 𝒮^* ι^*Ψ̂ι 𝒮 ⪰ 0` for `Ψ̂ ⪰ 0`;
* `posDef_of_sub_one`: `Ψ ⪰ Id` is positive definite;
* `norm_cfc_invSqrt_le_one`: `‖Ψ^{-1/2}‖ ≤ 1` for `Ψ ⪰ Id` (the spectrum lies in `[1, ∞)`);
* `norm_spectralTruncate_le`: `‖T_θ(A)‖ ≤ θ`;
* `norm_truncatedBoxPart_le`: `‖Ψ^{-1/2} T_θ(…) Ψ^{-1/2}‖ ≤ θ`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QD.M8Distances

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- `Ψ ⪰ Id` is positive definite. -/
lemma posDef_of_sub_one {W : Matrix n n ℂ} (hW : (W - 1).PosSemidef) : W.PosDef := by
  have h := Matrix.PosDef.one.add_posSemidef hW
  rwa [add_sub_cancel] at h

/-- `‖Ψ^{-1/2}‖ ≤ 1` for `Ψ ⪰ Id`. -/
lemma norm_cfc_invSqrt_le_one {W : Matrix n n ℂ} (hW : (W - 1).PosSemidef) :
    ‖cfc (fun t : ℝ => (Real.sqrt t)⁻¹) W‖ ≤ 1 := by
  have hH : IsSelfAdjoint W := by
    have h := hW.isHermitian
    have e : W = (W - 1) + 1 := by abel
    rw [e]
    exact h.add Matrix.isHermitian_one
  have hle : algebraMap ℝ (Matrix n n ℂ) 1 ≤ W := by
    rw [map_one, Matrix.le_iff]
    exact hW
  have hspec := (algebraMap_le_iff_le_spectrum (ha := hH)).1 hle
  refine norm_cfc_le zero_le_one fun x hx => ?_
  have hx1 : 1 ≤ x := hspec x hx
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg x))]
  exact inv_le_one_of_one_le₀ hs

/-- `‖T_θ(A)‖ ≤ θ`. -/
lemma norm_spectralTruncate_le {A : Matrix n n ℂ} {θ : ℝ} (hθ : 0 ≤ θ) : ‖M8.spectralTruncate θ A‖ ≤ θ := by
  refine norm_cfc_le hθ fun x _ => ?_
  rw [Real.norm_eq_abs]
  split_ifs with h
  · exact h
  · rwa [abs_zero]

/-- **The norm of a truncated part**: `‖Ψ^{-1/2} T_θ(Ψ^{1/2} Y Ψ^{1/2}) Ψ^{-1/2}‖ ≤ θ` for `Ψ ⪰ Id`. -/
lemma norm_truncatedBoxPart_le {W Y : Matrix n n ℂ} (hW : (W - 1).PosSemidef) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖M8.truncatedBoxPart θ W Y‖ ≤ θ := by
  have hP := norm_cfc_invSqrt_le_one hW
  have hT := norm_spectralTruncate_le (A := cfc Real.sqrt W * Y * cfc Real.sqrt W) hθ
  unfold M8.truncatedBoxPart
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  calc _ ≤ 1 * θ * 1 := by gcongr
    _ = θ := by ring

/-- `Ψ_Q - Id ⪰ 0` for `Ψ̂ ⪰ 0` (proof of Lemma 13.6). -/
lemma boxWeight_sub_one_posSemidef {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Q : Finset (Fin 3 → ℤ)} {xQ : Fin 3 → ℤ}
    {γ : ℕ → ℝ} {q : ℕ} {Ψh : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨ : Ψh.PosSemidef) :
    (M8.boxWeight Q xQ γ q Ψh - 1).PosSemidef := by
  rw [M8.boxWeight, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun k _ => (hΨ.submatrix _).conjTranspose_mul_mul_same _

end QD.M8Distances
