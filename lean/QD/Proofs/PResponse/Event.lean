module

public import QD.Proofs.PResponse.Body
public import QD.Proofs.PResponse.GoodFacts
public import QD.Proofs.PResponse.PairLemmas

/-!
# Proposition 17.1: the event at one sample from `Good` at the net triples

`event_body`: the hypotheses of `body_of_facts` that concern the input at `s_J` are read off `Good` at the data of the triples of
`𝒯` (Lemma 16.5 at the datum `[]`, Lemma 17.3 at `[E₁+iη, E₂+iη]`, (G1), (G5)) and the clauses of Proposition 5.1; the
numerical conditions are bundled in `NumOK`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The numerical conditions of `body_of_facts` (`nΛ` is the number of sites). -/
def NumOK (J r ν vs nΛ ρ δ ε₁ ε₂ d γ F b b₅ k Υ Lip h Err : ℝ) : Prop :=
  let τ := tauOf J
  let e := ε₁ + ε₂ / 2 + 3 * (9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * J ^ ν / vs * d
  let β := 16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹
  let ηi := J ^ ν * r ^ 2
  let δ₁ := b * ηi
  let δ₅ := 2 * (2 * h) * (ηi * ηi * ηi)
  let cU := Lip * (r ^ 2 * (2 * h) / vs)
  0 ≤ δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ d ≤ 1 / 4 ∧ 0 ≤ b ∧ 0 ≤ h ∧ 0 ≤ Lip ∧ 0 ≤ F ∧ 0 ≤ Υ ∧
    e ≤ J ^ (-ν) / 4 ∧ J ^ (-ν) ≤ 1 ∧ τ * k + b₅ ≤ 1 / 2 ∧
    F * (β * F + γ) + γ + r ^ (-2 : ℤ) * δ₁ * F * F + r ^ (-2 : ℤ) * δ₅ * F * F +
      |ρ| * (J ^ ν * cU * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (J ^ ν))).toReal) ≤ Err ∧
    2 * (β * F + γ) + 2 * (r ^ (-2 : ℤ) * δ₁ * F) + 2 * (r ^ (-2 : ℤ) * δ₅ * F) +
      2 * (r ^ (-(3 / 2 : ℝ)) * (√nΛ * (Υ * cU))) ≤ Err ∧
    r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F * F ≤ Err ∧ 2 * (r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F) ≤ Err

/-- **The event at one sample from the input facts** (proof of Proposition 17.1). -/
theorem event_body {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {B : ℝ}
    {j : ℕ} {J r ν E : ℝ} (hJdef : lengthJ M B j = J) (hJ : 0 < J) (hr : 0 < r) (hv : 0 < vStarReal E)
    (hv1 : vStarReal E ≤ 1) {Cpr ν₀ Cemp q₀ γ₃ CG a e : ℝ} {𝒢 : Finpartition Λ}
    {Hs H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : H1.IsHermitian) {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ δ ε₁ ε₂ d γ F b b₅ k Υ Lip h Err : ℝ} (𝒯 : Finset (ℝ × ℝ × ℝ)) (L : Finset (ℂ × ℂ))
    (hnum : NumOK J r ν (vStarReal E) (Fintype.card Λ) ρ δ ε₁ ε₂ d γ F b b₅ k Υ Lip h Err)
    (hτs : 1 - timeOf J = tauOf J) (h𝒯 : 𝒯.Nonempty)
    (hb₅ : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ b₅) (hΥ : J ^ (ν₀ / 2) / vStarReal E ≤ Υ) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    let 𝒬 := slidingAverage Λ (ellOf J)
    let R := 3 / 2 * J ^ ν / vs
    let Test : (EuclideanSpace ℝ (Fin 3) → ℂ) → Prop := IsTestFunctionWithin (J ^ ν)
    (GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 [] a e Hs → ∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g →
      let G := shiftedResolvent Hs S s (E : ℂ) g
      let T := slidingTransform 𝒬 (massRatio g vs)
      let 𝒞 := slidingComparison S 𝒬 τ vs g G
      ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
        relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ ∧
      relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂) →
    (∀ t ∈ 𝒯, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 [up₁ t, conj (conj (up₂ t))] a e Hs →
      ∀ g g₁ g₂ : Λ → ℂ, IsPositiveBranch Hs S s E g → IsUpperSolution Hs S s (up₁ t) g₁ →
      IsUpperSolution Hs S s (conj (conj (up₂ t))) g₂ →
      let G := shiftedResolvent Hs S s (E : ℂ) g
      let T := slidingTransform 𝒬 (massRatio g vs)
      let 𝒞 := slidingComparison S 𝒬 τ vs g G
      let z₁ := up₁ t
      let z₂ := conj (up₂ t)
      let X := twoRes (shiftedResolvent Hs S s z₁ g₁) (shiftedResolvent Hs S s (conj z₂) g₂)ᴴ
      let v : Λ → ℂ := fun x => (g₁ x - conj (g₂ x)) / (2 * Complex.I)
      let Δ : ℂ := (z₁ - z₂) / (2 * Complex.I)
      let T' := transformT 𝒬 τ Δ (vs : ℂ) v
      let 𝒞' := comparisonC T' (transfer S τ X)
      IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧
      matOpNorm (T' - T) + (⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖) ≤ d ∧
      relNorm (energyForm S τ 0) (𝒞' - alphaTau τ Δ (vs : ℂ) • Matrix.diagonal (transposeSum T') - 𝒞) ≤
        ENNReal.ofReal ε₁) →
    ((∃ g : Λ → ℂ, IsPositiveBranch Hs S s E g) ∧
    ∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g →
      let G := shiftedResolvent Hs S s (E : ℂ) g
      let υ := massRatio g vs
      let T := slidingTransform 𝒬 υ
      let 𝒞 := slidingComparison S 𝒬 τ vs g G
      ∀ (ζ : ℂ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R → Test f₁ → Test f₂ →
      (∃ u : Λ → ℂ, IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u) ∧
      ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ), IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u →
        IsDecayingSolution A ρ ζ f₁ ubar →
        scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ γ ∧
        ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 -
          (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ) →
    (∀ t ∈ 𝒯, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 [up₁ t, up₂ t] a e Hs) →
    (∀ z : ℂ, ∀ g g' : Λ → ℂ, IsUpperSolution Hs S s z g → IsUpperSolution Hs S s z g' → g = g') →
    (∀ z : ℂ, 0 < z.im → ∃ g' : Λ → ℂ, IsUpperSolution Hs S s z g') →
    (∀ g g' : Λ → ℂ, IsPositiveBranch Hs S s E g → IsPositiveBranch Hs S s E g' → g' = g) →
    (∀ t ∈ 𝒯, ‖walkKernel S s (scStieltjes (up₁ t)) (scStieltjes (up₂ t))‖ ≤ k) →
    (∀ t ∈ 𝒯, QD.Lib.ContMeasurable.contClauses S s [up₁ t, up₂ t] b Hs H1) →
    (∀ t ∈ 𝒯, IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) →
    (∀ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      ∃ t' ∈ 𝒯, |t.1 - t'.1| ≤ h ∧ |t.2.1 - t'.2.1| ≤ h ∧ |t.2.2 - t'.2.2| ≤ h) →
    (∀ zz ∈ L, ∀ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      (zz = (up₁ t, conj (up₂ t)) ∨ zz = (conj (up₂ t), up₁ t) ∨ zz = (up₁ t, up₂ t) ∨
        zz = (conj (up₁ t), conj (up₂ t))) → t ∈ 𝒯) →
    (∀ zz ∈ L, (IsM12Pair J r ν E zz.1 zz.2 ∨ IsM12Pair J r ν E zz.2 zz.1) ∨
      (IsM12Pair J r ν E zz.1 (conj zz.2) ∨ IsM12Pair J r ν E (conj zz.1) zz.2)) →
    (∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, Test f → scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ F) →
    (∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, Test f₁ → ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ ζ : ℂ, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ (Ub ζ)) ∧
      (∀ (ζ : ℂ) ubar, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ ubar → ubar = Ub ζ) ∧
      ∀ ζ ζ' : ℂ, J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R → J ^ (-ν) ≤ ζ'.re → ‖ζ'‖ ≤ R →
        ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤ Lip * ‖ζ' - ζ‖) →
    (∃ g : Λ → ℂ, IsPositiveBranch Hs S s E g) ∧
    ∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g →
      let υ := massRatio g vs
      (∀ z₁ z₂ : ℂ, ((IsM12Pair J r ν E z₁ z₂ ∨ IsM12Pair J r ν E z₂ z₁) ∨
        (IsM12Pair J r ν E z₁ (conj z₂) ∨ IsM12Pair J r ν E (conj z₁) z₂)) →
        RespAt J r ν E A ρ Err υ (twoRes (matResolvent H1 z₁) (matResolvent H1 z₂)) z₁ z₂) ∧
      (∃ gU : ℂ → Λ → ℂ, ∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S s z (gU z)) ∧
      ∀ gU : ℂ → Λ → ℂ, (∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S s z (gU z)) →
        let Gs : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z =>
          if 0 < z.im then shiftedResolvent Hs S s z (gU z)
          else (shiftedResolvent Hs S s (conj z) (gU (conj z)))ᴴ
        ∀ zz ∈ L,
          let Xs := twoRes (Gs zz.1) (Gs zz.2)
          IsUnit (1 - (τ : ℂ) • (Xs * cplx S)) ∧
          RespAt J r ν E A ρ Err υ ((1 - (τ : ℂ) • (Xs * cplx S))⁻¹ * Xs) zz.1 zz.2 := by
  subst hJdef
  intro S τ s vs 𝒬 R Test h11 h12 hPH hGd hU hEx hP hK hcont hTr hnet hLT hLp hF hDec
  obtain ⟨hδ0, hδ, hε₁, hε₂, hd1, hb, hh, hLip, hF0, hΥ0, he, ha1, hk, hE1, hE2, hE3, hE4⟩ := hnum
  obtain ⟨t₀, ht₀⟩ := h𝒯
  have hM11 := fun (_ : 𝒯.Nonempty) => h11 (goodAtLevel_nil (hGd t₀ ht₀))
  have hM12 := fun t (ht : t ∈ 𝒯) => h12 t ht (by simpa only [Complex.conj_conj] using hGd t ht)
  have hυ : ∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g → ∀ x, |massRatio g vs x| ≤ Υ := fun g hg x =>
    (upsilon_fact hv hP (hGd t₀ ht₀) g hg x).trans hΥ
  have hG5 : ∀ t ∈ 𝒯, ∀ ga : ℂ → Λ → ℂ, (∀ z ∈ [up₁ t, up₂ t], IsUpperSolution Hs S s z (ga z)) →
      ∃ K : Matrix Λ Λ ℂ, sameSignError τ t.2.2
        (twoRes (shiftedResolvent Hs S s (up₁ t) (ga (up₁ t))) (shiftedResolvent Hs S s (up₂ t) (ga (up₂ t)))) K ≤ b₅ ∧
        ‖K‖ ≤ k := by
    intro t ht ga hga
    obtain ⟨K, hK1, hK2⟩ := g5_fact hU (hK t ht) (hGd t ht) ga hga
    exact ⟨K, hK1.trans hb₅, hK2⟩
  exact body_of_facts hc hdeg hM hJ hr hv hv1 hH1 𝒯 L hδ0 hδ hε₁ hε₂ hd1 hb hh hLip hF0 hΥ0 hτs he ha1 hM11 hM12
    hPH.1 hPH.2 hυ hG5 hk hcont hEx hTr hnet hLT hLp hF hDec hE1 hE2 hE3 hE4

end QD.PResponse
