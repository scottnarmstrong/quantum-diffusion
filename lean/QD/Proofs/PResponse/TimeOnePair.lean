module

public import QD.Proofs.PResponse.TimeOne
public import QD.Proofs.PResponse.PairLemmas

/-!
# Proposition 17.1, Step 4 at one pair: `‖X_1 - 𝒴‖ ≤ CJ^{-0.1}/η` (proof of Proposition 17.1)

"In the distance of (5.28) the multiplier of the operator norm at time one is `|Δ| ≥ η` for opposite signs and `η` for
equal signs. The estimate from this starting time in Proposition 11.1 gives `‖X_1 - 𝒴‖ ≤ CJ^{-0.1}/η`."

From the time-one clauses `QD.Lib.ContMeasurable.contBody` (both parameters of `U` upper):
* `mixed_x1_le`: at `(z₁, w̄)` (`z₁, w ∈ U`), `‖X_1(z₁, w̄) - 𝒴‖ ≤ b/|Δ|`, `X_1` built from `(H_1 - z)⁻¹` (the adjoint at `w`
  is the resolvent at `w̄`, `PairLemmas.matResolvent_conj`);
* `equal_x1_le`: at `(z₁, z₂)`, `‖X_1(z₁, z₂) - 𝒴‖ ≤ b/η`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PResponse

variable {Λ : Finset Site} {M : ℕ}

/-- **Opposite signs**: `‖X_1(z₁, w̄) - 𝒴‖ ≤ b/|Δ|`. -/
lemma mixed_x1_le {S : Matrix Λ Λ ℝ} {sJ : ℝ} {U : List ℂ} {b : ℝ} {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {ga : ℂ → Λ → ℂ} (hH₁ : H₁.IsHermitian) (hc : QD.Lib.ContMeasurable.contBody S sJ U b H₀ H₁ ga) {z₁ w : ℂ}
    (h₁ : z₁ ∈ U) (hw : w ∈ U) (hΔ : 0 < ‖specGap z₁ (conj w)‖) :
    matOpNorm (twoRes (matResolvent H₁ z₁) (matResolvent H₁ (conj w)) -
        continuation S (1 - sJ) (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ w (ga w))ᴴ)) ≤
      b / ‖specGap z₁ (conj w)‖ := by
  obtain ⟨-, -, ho, -⟩ := hc z₁ h₁ w hw
  have e : (matResolvent H₁ w)ᴴ = matResolvent H₁ (conj w) := (matResolvent_conj hH₁ w).symm
  rw [le_div_iff₀ hΔ, mul_comm, ← e]
  exact ho

/-- **Equal signs**: `‖X_1(z₁, z₂) - 𝒴‖ ≤ b/η`. -/
lemma equal_x1_le {S : Matrix Λ Λ ℝ} {sJ : ℝ} {U : List ℂ} {b : ℝ} {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {ga : ℂ → Λ → ℂ} (hc : QD.Lib.ContMeasurable.contBody S sJ U b H₀ H₁ ga) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ U) (h₂ : z₂ ∈ U)
    (hη : 0 < z₁.im) :
    matOpNorm (twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂) -
        continuation S (1 - sJ) (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ z₂ (ga z₂)))) ≤
      b / z₁.im := by
  obtain ⟨-, -, -, hs⟩ := hc z₁ h₁ z₂ h₂
  rw [le_div_iff₀ hη, mul_comm]
  exact hs

end QD.PResponse
