module

public import QD.Proofs.PResponse.MixedPair
public import QD.Proofs.PResponse.PairLines

/-!
# Proposition 17.1: both lines for `𝒴` and `X_1` at one mixed pair of a datum (Steps 2-4)

proof of Proposition 17.1. `mixed_triple`: at the datum `U = [z₁, w]` (`z₁, w` upper, the pair `(z₁, w̄)`), from
the clauses of Lemma 16.5 (`δ`, `ε₂`), Lemma 17.3 (`d`, `ε₁`), the estimates of Proposition 16.3 at `ζ = r²Δ/v_*` (`γ`) and
the time-one clauses `contBody` (`b`): `1 - τXS` is invertible, and both lines hold for `𝒴`, `𝒴ᵗ`, `X_1(z₁, w̄)` and
`X_1(w̄, z₁)`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PResponse

variable {Λ : Finset Site} {M : ℕ}

/-- **One mixed pair of a datum** (proof of Proposition 17.1). -/
theorem mixed_triple {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J r ν E : ℝ} (hJ : 0 < J)
    (hr : 0 < r) {z₁ w : ℂ} (hpair : IsM12Pair J r ν E z₁ (conj w)) (hv : 0 < vStarReal E) (hv1 : vStarReal E ≤ 1)
    {H' H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH₁ : H₁.IsHermitian) {g : Λ → ℂ} {ga : ℂ → Λ → ℂ}
    {U : List ℂ} (h₁ : z₁ ∈ U) (hw : w ∈ U) {δ ε₁ ε₂ d γ F b : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hd1 : d ≤ 1 / 4) (hb : 0 ≤ b) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    let G := shiftedResolvent H' S s (E : ℂ) g
    let 𝒬 := slidingAverage Λ (ellOf J)
    let T := slidingTransform 𝒬 (massRatio g vs)
    let 𝒞 := slidingComparison S 𝒬 τ vs g G
    let X := twoRes (shiftedResolvent H' S s z₁ (ga z₁)) (shiftedResolvent H' S s (conj (conj w)) (ga w))ᴴ
    let v : Λ → ℂ := fun x => (ga z₁ x - conj (ga w x)) / (2 * Complex.I)
    let Δ : ℂ := (z₁ - conj w) / (2 * Complex.I)
    let T' := transformT 𝒬 τ Δ (vs : ℂ) v
    let 𝒞' := comparisonC T' (transfer S τ X)
    let ζ : ℂ := ((r ^ 2 : ℝ) : ℂ) * Δ / (vs : ℂ)
    let e := ε₁ + ε₂ / 2 + 3 * (9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * J ^ ν / vs * d
    let β := 16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹
    e ≤ J ^ (-ν) / 4 → J ^ (-ν) ≤ 1 →
    ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
      relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ →
    relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂ →
    IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
    matOpNorm (T' - T) + (⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖) ≤ d →
    relNorm (energyForm S τ 0) (𝒞' - alphaTau τ Δ (vs : ℂ) • Matrix.diagonal (transposeSum T') - 𝒞) ≤
      ENNReal.ofReal ε₁ →
    QD.Lib.ContMeasurable.contBody S s U b H' H₁ ga → 1 - s = τ →
    ∀ (f₁ f₂ ubar : EuclideanSpace ℝ (Fin 3) → ℂ) (u : Λ → ℂ) (target : ℂ),
      IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u →
      scaledNorm r (T *ᵥ u - fun x => (massRatio g vs x : ℂ) * sampleScaled r ubar x.1) ≤ γ →
      ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (massRatio g vs x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 -
        target‖ ≤ γ →
      scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F →
      scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F →
      let wv : Λ → ℂ := fun x => (massRatio g vs x : ℂ) * sampleScaled r ubar x.1
      let P := F * (β * F + γ) + γ
      let V := 2 * (β * F + γ)
      let δ₁ := b / ‖specGap z₁ (conj w)‖
      IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧
        Lines r f₁ f₂ (continuation S τ X) target wv P V ∧ Lines r f₁ f₂ (continuation S τ X)ᵀ target wv P V ∧
        Lines r f₁ f₂ (twoRes (matResolvent H₁ z₁) (matResolvent H₁ (conj w))) target wv
          (P + r ^ (-2 : ℤ) * δ₁ * F * F) (V + 2 * (r ^ (-2 : ℤ) * δ₁ * F)) ∧
        Lines r f₁ f₂ (twoRes (matResolvent H₁ (conj w)) (matResolvent H₁ z₁)) target wv
          (P + r ^ (-2 : ℤ) * δ₁ * F * F) (V + 2 * (r ^ (-2 : ℤ) * δ₁ * F)) := by
  intro S τ s vs G 𝒬 T 𝒞 X v Δ T' 𝒞' ζ e β he ha1 hM11 hCC hN hd hC' hcont hτs f₁ f₂ ubar u target hu hhom havg
    hf₁ hf₂ wv P V δ₁
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  obtain ⟨hA, hv1', hv2'⟩ := mixed_pair (g₁ := ga z₁) (g₂ := ga w) hc hdeg hJ hr hpair hv hv1 hδ0 hδ hε₁ hε₂ hd1
    he ha1 hM11 hCC hN hd hC' f₁ u hu
  -- `β ≥ 0`
  have hd0 : 0 ≤ d := le_trans (add_nonneg (by unfold matOpNorm; exact norm_nonneg _)
    (Real.iSup_nonneg fun _ => norm_nonneg _)) hd
  have ha : 0 < J ^ (-ν) := Real.rpow_pos_of_pos hJ _
  have he0 : 0 ≤ e := by
    have : 0 ≤ 9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2) := by positivity
    have : 0 ≤ 3 / 2 * J ^ ν / vs * d := by positivity
    simp only [e]
    linarith
  have hβ : 0 ≤ β := by positivity
  obtain ⟨hY, hYT⟩ := lines_of_vec hr hβ hv1' hv2' hhom havg hf₁ hf₂
  refine ⟨hA, hY, hYT, ?_⟩
  -- Step 4: time one
  have hΔ : 0 < ‖specGap z₁ (conj w)‖ := by
    obtain ⟨E₁, E₂, η, rfl, h2, -, hη, -⟩ := hpair
    have hη0 : 0 < η := by
      have : 0 < r ^ 2 * η := lt_of_lt_of_le ha hη
      exact pos_of_mul_pos_right this (by positivity)
    have hre : (specGap ((E₁ : ℂ) + (η : ℂ) * Complex.I) (conj w)).re = η := by
      rw [h2]
      simp [specGap, Complex.div_re, Complex.normSq]
      ring_nf
    have := Complex.re_le_norm (specGap ((E₁ : ℂ) + (η : ℂ) * Complex.I) (conj w))
    rw [hre] at this
    linarith
  simp only [Complex.conj_conj] at hY hYT
  have eτ : tauOf J = 1 - timeOf J := hτs.symm
  rw [eτ] at hY hYT
  exact mixed_x1_lines hH₁ hcont h₁ hw hΔ hb hr hY hYT hf₁ hf₂

end QD.PResponse
