module

public import QD.Proofs.PResponse.MixedCore
public import QD.Proofs.PResponse.PairParams
public import QD.Defs.M11.Response

/-!
# Proposition 17.1: Steps 2-3 at one mixed pair, in the objects of Lemma 16.5, Lemma 17.3 and Proposition 16.3

proof of Proposition 17.1. `mixed_pair` instantiates `mixed_vec_bound` with
`Φ = ℰ_τ` (`τ = J^{-2}`, the walk of a field under (C3)), `T` the sliding transform of `υ = Im g/v_*`, `𝒞` the sliding comparison,
`X`, `Δ`, `T' = transformT …` and `𝒞' = comparisonC T' (transfer S τ X)` as in `QD.M12Averages.Stmt`, `ζ = r²Δ/v_*` and
`a = J^{-ν}`, `Z = (3/2)J^ν/v_*`, `ε₄ = (9/4)J^{2ν}/(r²τv_*²)` (`pair_params`). The hypotheses are the clauses of
`QD.M11Form.Stmt` (`δ`, `ε₂`) and `QD.M12Averages.Stmt` (`d`, `ε₁`), and the cube equation of `QD.PHomresp.Stmt`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PResponse

variable {Λ : Finset Site} {M : ℕ}

/-- **Steps 2-3 at a mixed pair** (proof of Proposition 17.1). -/
theorem mixed_pair {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J r ν E : ℝ} (hJ : 0 < J)
    (hr : 0 < r) {z₁ z₂ : ℂ} (hpair : IsM12Pair J r ν E z₁ z₂) (hv : 0 < vStarReal E) (hv1 : vStarReal E ≤ 1)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₁ g₂ : Λ → ℂ} {δ ε₁ ε₂ d : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hd1 : d ≤ 1 / 4) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    let G := shiftedResolvent H' S s (E : ℂ) g
    let 𝒬 := slidingAverage Λ (ellOf J)
    let T := slidingTransform 𝒬 (massRatio g vs)
    let 𝒞 := slidingComparison S 𝒬 τ vs g G
    let X := twoRes (shiftedResolvent H' S s z₁ g₁) (shiftedResolvent H' S s (conj z₂) g₂)ᴴ
    let v : Λ → ℂ := fun x => (g₁ x - conj (g₂ x)) / (2 * Complex.I)
    let Δ : ℂ := (z₁ - z₂) / (2 * Complex.I)
    let T' := transformT 𝒬 τ Δ (vs : ℂ) v
    let 𝒞' := comparisonC T' (transfer S τ X)
    let ζ : ℂ := ((r ^ 2 : ℝ) : ℂ) * Δ / (vs : ℂ)
    let e := ε₁ + ε₂ / 2 + 3 * (9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * J ^ ν / vs * d
    e ≤ J ^ (-ν) / 4 → J ^ (-ν) ≤ 1 →
    ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
      relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ →
    relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂ →
    IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
    matOpNorm (T' - T) + (⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖) ≤ d →
    relNorm (energyForm S τ 0) (𝒞' - alphaTau τ Δ (vs : ℂ) • Matrix.diagonal (transposeSum T') - 𝒞) ≤
      ENNReal.ofReal ε₁ →
    ∀ (f : EuclideanSpace ℝ (Fin 3) → ℂ) (u : Λ → ℂ), IsCubeResponse r τ (symPart 𝒞) T ζ f u →
      IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧
      √(∑ x, ‖((((r ^ (-2 : ℤ) : ℝ) : ℂ)) • (continuation S τ X *ᵥ fun y : Λ => sampleScaled r f y.1) - T *ᵥ u) x‖ ^ 2) ≤
        (16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹) * √(∑ x : Λ, ‖sampleScaled r f x.1‖ ^ 2) ∧
      √(∑ x, ‖((((r ^ (-2 : ℤ) : ℝ) : ℂ)) • ((continuation S τ X)ᵀ *ᵥ fun y : Λ => sampleScaled r f y.1) -
          T *ᵥ u) x‖ ^ 2) ≤
        (16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹) * √(∑ x : Λ, ‖sampleScaled r f x.1‖ ^ 2) := by
  intro S τ s vs G 𝒬 T 𝒞 X v Δ T' 𝒞' ζ e he ha1 hM11 hCC hN hd hC' f u hu
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  obtain ⟨-, -, -, hζre, hζn, hα⟩ := pair_params (τ := τ) hr hJ hpair hτ hv hv1
  have ha : 0 < J ^ (-ν) := Real.rpow_pos_of_pos hJ _
  have hsplit : ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) ≤ ENNReal.ofReal δ ∧
      relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ :=
    ⟨le_trans le_self_add hM11, le_trans le_add_self hM11⟩
  have hTϖ := (ENNReal.ofReal_le_ofReal_iff hδ0).1 hsplit.1
  have hsup0 : 0 ≤ ⨆ x : Λ, ‖transposeSum T x - 1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  have hm0 : 0 ≤ matOpNorm (T - 1) := by unfold matOpNorm; exact norm_nonneg _
  have hT1 : matOpNorm (T - 1) ≤ 1 / 2 := by linarith
  have hϖ1 : ∀ x, ‖transposeSum T x - 1‖ ≤ 1 / 2 := fun x =>
    (le_ciSup (Set.finite_range fun x : Λ => ‖transposeSum T x - 1‖).bddAbove x).trans (by linarith)
  exact mixed_vec_bound (energyForm_re_nonneg hc hdeg hJ) (formLen_energyForm_star hc hdeg hJ) hr hτ ha ha1 hζre hζn
    hα hδ0 hδ hsplit.2 hT1 hϖ1 (QD.Lib.ResponseForms.transposeSum_im _ _) hε₂ hCC hd hd1 hε₁ hC' he hN hu

end QD.PResponse
