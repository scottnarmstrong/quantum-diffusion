module

public import QD.Proofs.M8Distances.MeshForm
public import QD.Proofs.M8Distances.DistOpNorm
public import QD.Lib.RelNorm

/-!
# Lemma 13.8: the distance from the walk at two horizons

"Take the next point of a deterministic polynomial mesh for the horizon of each comparison. ... Thus a sufficiently fine
polynomial mesh leaves an error below `ℓ_in^{-100}` in the distance, including the variation of the relative norm by spectral
calculus."

For horizons with `τ₁ ≤ τ₂` (`τ = 1 - s'`) and `a = |Δ|`, put `κ = (a + τ₂)/(a + τ₁) ≥ 1`. Each of the three terms of `dist_{τ₂}`
is at most `κ` times the term of `dist_{τ₁}` plus the change of the data: the diagonal term does not depend on the horizon; the
second term changes by `(τ₂ + a)(‖ΔX‖ + ‖ΔX'‖)`; the relative norm changes by `‖·‖_{τ₂,a} ≤ κ‖·‖_{τ₁,a}`
(`relNorm_energyForm_le_ratio`, spectral calculus) and by the relative norm of the change of `C_τ`, which is at most its
operator norm times `(a + τ₂)/a` (`relNorm_energyForm_le_norm`). `norm_centredC_sub_le_two` bounds that operator norm.

* `relNorm_energyForm_le_ratio'`: the comparison of the relative norms in `ℝ≥0∞` (also when infinite).
* `distOpp_mesh_le`: `dist_{τ₂}(v, X₂; v', X₂') ≤ κ dist_{τ₁}(v, X₁; v', X₁') + (τ₂ + a)(‖X₂ - X₁‖ + ‖X₂' - X₁'‖) + ‖ΔC - ΔC'‖_{τ₂,a}`.
* `distOpp_mesh_le_norm`: the same with the last term replaced by `‖ΔC - ΔC'‖(a + τ₂)/a` for `a > 0`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Distances

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The relative norms at two horizons**, in `ℝ≥0∞`: `‖Y‖_{τ₂,a} ≤ (a + τ₂)/(a + τ₁)·‖Y‖_{τ₁,a}` for `τ₁ ≤ τ₂`. -/
lemma relNorm_energyForm_le_ratio' {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {a τ₁ τ₂ : ℝ} (ha : 0 ≤ a)
    (h₁ : 0 < a + τ₁) (h₁₂ : τ₁ ≤ τ₂) (Y : Matrix n n ℂ) :
    relNorm (energyForm S τ₂ a) Y ≤ ENNReal.ofReal ((a + τ₂) / (a + τ₁)) * relNorm (energyForm S τ₁ a) Y := by
  have hκ : 0 < (a + τ₂) / (a + τ₁) := div_pos (by linarith) h₁
  rcases eq_or_ne (relNorm (energyForm S τ₁ a) Y) ⊤ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']
    exact le_top
  · have h' := relNorm_energyForm_le_ratio hL ha h₁ h₁₂ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal h).ge
    rwa [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_toReal h] at h'

/-- **The distance from the walk at two horizons.** -/
lemma distOpp_mesh_le {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ₁ τ₂ : ℝ} {Δ vs : ℂ}
    (h₁ : 0 < ‖Δ‖ + τ₁) (h₁₂ : τ₁ ≤ τ₂) (𝒬 : Matrix n n ℂ) (v v' : n → ℂ) (X₁ X₂ X₁' X₂' : Matrix n n ℂ) :
    distOpp S 𝒬 τ₂ Δ vs v X₂ v' X₂' ≤
      ENNReal.ofReal ((‖Δ‖ + τ₂) / (‖Δ‖ + τ₁)) * distOpp S 𝒬 τ₁ Δ vs v X₁ v' X₁' +
        ENNReal.ofReal ((τ₂ + ‖Δ‖) * (‖X₂ - X₁‖ + ‖X₂' - X₁'‖)) +
        relNorm (energyForm S τ₂ ‖Δ‖)
          ((centredC S τ₂ X₂ (transformT 𝒬 τ₂ Δ vs v) - centredC S τ₁ X₁ (transformT 𝒬 τ₁ Δ vs v)) -
            (centredC S τ₂ X₂' (transformT 𝒬 τ₂ Δ vs v') - centredC S τ₁ X₁' (transformT 𝒬 τ₁ Δ vs v'))) := by
  set a := ‖Δ‖ with ha_def
  have ha : 0 ≤ a := norm_nonneg _
  set κ := (a + τ₂) / (a + τ₁) with hκ_def
  have hκ1 : 1 ≤ κ := (one_le_div h₁).2 (by linarith)
  have hκ0 : 0 ≤ κ := by linarith
  have hκτ : κ * (τ₁ + a) = τ₂ + a := by
    rw [hκ_def, div_mul_eq_mul_div, div_eq_iff h₁.ne']
    ring
  set C₁ := centredC S τ₁ X₁ (transformT 𝒬 τ₁ Δ vs v)
  set C₂ := centredC S τ₂ X₂ (transformT 𝒬 τ₂ Δ vs v)
  set C₁' := centredC S τ₁ X₁' (transformT 𝒬 τ₁ Δ vs v')
  set C₂' := centredC S τ₂ X₂' (transformT 𝒬 τ₂ Δ vs v')
  set A := matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬)
  have hA : 0 ≤ A := norm_nonneg _
  have t1 : ENNReal.ofReal A ≤ ENNReal.ofReal κ * ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_mul hκ0]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hA hκ1)
  have hX : ‖X₂ - X₂'‖ ≤ ‖X₁ - X₁'‖ + (‖X₂ - X₁‖ + ‖X₂' - X₁'‖) := by
    calc ‖X₂ - X₂'‖ = ‖(X₁ - X₁' + (X₂ - X₁)) - (X₂' - X₁')‖ := by congr 1; abel
      _ ≤ ‖X₁ - X₁' + (X₂ - X₁)‖ + ‖X₂' - X₁'‖ := norm_sub_le _ _
      _ ≤ ‖X₁ - X₁'‖ + ‖X₂ - X₁‖ + ‖X₂' - X₁'‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by ring
  have t2 : ENNReal.ofReal ((τ₂ + a) * matOpNorm (X₂ - X₂')) ≤
      ENNReal.ofReal κ * ENNReal.ofReal ((τ₁ + a) * matOpNorm (X₁ - X₁')) +
        ENNReal.ofReal ((τ₂ + a) * (‖X₂ - X₁‖ + ‖X₂' - X₁'‖)) := by
    have hn : 0 ≤ matOpNorm (X₁ - X₁') := norm_nonneg _
    rw [← ENNReal.ofReal_mul hκ0, ← ENNReal.ofReal_add (mul_nonneg hκ0 (mul_nonneg (by linarith) hn))
      (mul_nonneg (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    change (τ₂ + a) * ‖X₂ - X₂'‖ ≤ κ * ((τ₁ + a) * ‖X₁ - X₁'‖) + (τ₂ + a) * (‖X₂ - X₁‖ + ‖X₂' - X₁'‖)
    rw [← mul_assoc, hκτ, ← mul_add]
    exact mul_le_mul_of_nonneg_left hX (by linarith)
  have t3 : relNorm (energyForm S τ₂ a) (C₂ - C₂') ≤
      ENNReal.ofReal κ * relNorm (energyForm S τ₁ a) (C₁ - C₁') + relNorm (energyForm S τ₂ a) ((C₂ - C₁) - (C₂' - C₁')) := by
    have e : C₂ - C₂' = (C₁ - C₁') + ((C₂ - C₁) - (C₂' - C₁')) := by abel
    rw [e]
    exact (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans
      (add_le_add (relNorm_energyForm_le_ratio' hL ha h₁ h₁₂ _) le_rfl)
  rw [distOpp, distOpp]
  calc ENNReal.ofReal A + ENNReal.ofReal ((τ₂ + a) * matOpNorm (X₂ - X₂')) + relNorm (energyForm S τ₂ a) (C₂ - C₂')
      ≤ ENNReal.ofReal κ * ENNReal.ofReal A +
          (ENNReal.ofReal κ * ENNReal.ofReal ((τ₁ + a) * matOpNorm (X₁ - X₁')) +
            ENNReal.ofReal ((τ₂ + a) * (‖X₂ - X₁‖ + ‖X₂' - X₁'‖))) +
          (ENNReal.ofReal κ * relNorm (energyForm S τ₁ a) (C₁ - C₁') +
            relNorm (energyForm S τ₂ a) ((C₂ - C₁) - (C₂' - C₁'))) := add_le_add (add_le_add t1 t2) t3
    _ = _ := by rw [mul_add, mul_add]; ring

/-- **The distance from the walk at two horizons**, with the change of `C_τ` in operator norm (`|Δ| > 0`). -/
lemma distOpp_mesh_le_norm {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ₁ τ₂ : ℝ} {Δ vs : ℂ} (h0 : 0 ≤ τ₁)
    (hΔ : 0 < ‖Δ‖) (h₁₂ : τ₁ ≤ τ₂) (𝒬 : Matrix n n ℂ) (v v' : n → ℂ) (X₁ X₂ X₁' X₂' : Matrix n n ℂ) :
    distOpp S 𝒬 τ₂ Δ vs v X₂ v' X₂' ≤
      ENNReal.ofReal ((‖Δ‖ + τ₂) / (‖Δ‖ + τ₁)) * distOpp S 𝒬 τ₁ Δ vs v X₁ v' X₁' +
        ENNReal.ofReal ((τ₂ + ‖Δ‖) * (‖X₂ - X₁‖ + ‖X₂' - X₁'‖)) +
        ENNReal.ofReal (‖(centredC S τ₂ X₂ (transformT 𝒬 τ₂ Δ vs v) - centredC S τ₁ X₁ (transformT 𝒬 τ₁ Δ vs v)) -
            (centredC S τ₂ X₂' (transformT 𝒬 τ₂ Δ vs v') - centredC S τ₁ X₁' (transformT 𝒬 τ₁ Δ vs v'))‖ *
          ((‖Δ‖ + τ₂) / ‖Δ‖)) :=
  (distOpp_mesh_le hL (by linarith) h₁₂ 𝒬 v v' X₁ X₂ X₁' X₂').trans
    (add_le_add le_rfl (relNorm_energyForm_le_norm hL hΔ (by linarith) _))

end QD.M8Distances
