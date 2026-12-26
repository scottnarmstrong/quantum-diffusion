module

public import QD.Proofs.PResponse.NetPair
public import QD.Proofs.PResponse.ListPair

/-!
# Proposition 17.1: the event of (17.4) at one sample (Steps 1-5, deterministic)

proof of Proposition 17.1. `body_of_facts`: from the facts at the triples of a finite set `𝒯` (an `h`-net of the
range that also contains every triple of the prescribed list `L`), the clauses of Lemma 16.5 and Proposition 16.3 at the
positive
branch, the existence of upper solutions, a solution map of Proposition 16.2, and the error inequalities, the body of the
event of
`QD.PResponse.Stmt` holds (with `Resp` written `RespAt`): for every positive branch `g`, both lines for `X_1` at every pair,
the upper solutions exist, and on the list `1 - τX_{s_J}S` is invertible and both lines hold for `𝒴`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The event at one sample** (proof of Proposition 17.1). -/
theorem body_of_facts {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {J r ν E : ℝ}
    (hJ : 0 < J) (hr : 0 < r) (hv : 0 < vStarReal E) (hv1 : vStarReal E ≤ 1)
    {Hs H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : H1.IsHermitian) {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ δ ε₁ ε₂ d γ F b b₅ k Υ Lip h Err : ℝ} (𝒯 : Finset (ℝ × ℝ × ℝ)) (L : Finset (ℂ × ℂ))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hd1 : d ≤ 1 / 4) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hLip : 0 ≤ Lip) (hF0 : 0 ≤ F) (hΥ0 : 0 ≤ Υ) (hτs : 1 - timeOf J = tauOf J) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    let 𝒬 := slidingAverage Λ (ellOf J)
    let e := ε₁ + ε₂ / 2 + 3 * (9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * J ^ ν / vs * d
    let β := 16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹
    let ηi := J ^ ν * r ^ 2
    let δ₁ := b * ηi
    let δ₅ := 2 * (2 * h) * (ηi * ηi * ηi)
    let cU := Lip * (r ^ 2 * (2 * h) / vs)
    let R := 3 / 2 * J ^ ν / vs
    let Test : (EuclideanSpace ℝ (Fin 3) → ℂ) → Prop := IsTestFunctionWithin (J ^ ν)
    e ≤ J ^ (-ν) / 4 → J ^ (-ν) ≤ 1 →
    (𝒯.Nonempty → ∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g →
      let G := shiftedResolvent Hs S s (E : ℂ) g
      let T := slidingTransform 𝒬 (massRatio g vs)
      let 𝒞 := slidingComparison S 𝒬 τ vs g G
      ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
        relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ ∧
      relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂) →
    (∀ t ∈ 𝒯, ∀ g g₁ g₂ : Λ → ℂ, IsPositiveBranch Hs S s E g → IsUpperSolution Hs S s (up₁ t) g₁ →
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
    (∃ g : Λ → ℂ, IsPositiveBranch Hs S s E g) →
    (∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g →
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
    (∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g → ∀ x, |massRatio g vs x| ≤ Υ) →
    (∀ t ∈ 𝒯, ∀ ga : ℂ → Λ → ℂ, (∀ z ∈ [up₁ t, up₂ t], IsUpperSolution Hs S s z (ga z)) →
      ∃ K : Matrix Λ Λ ℂ, sameSignError τ t.2.2
        (twoRes (shiftedResolvent Hs S s (up₁ t) (ga (up₁ t))) (shiftedResolvent Hs S s (up₂ t) (ga (up₂ t)))) K ≤ b₅ ∧
        ‖K‖ ≤ k) →
    τ * k + b₅ ≤ 1 / 2 →
    (∀ t ∈ 𝒯, QD.Lib.ContMeasurable.contClauses S s [up₁ t, up₂ t] b Hs H1) →
    (∀ z : ℂ, 0 < z.im → ∃ g' : Λ → ℂ, IsUpperSolution Hs S s z g') →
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
    F * (β * F + γ) + γ + r ^ (-2 : ℤ) * δ₁ * F * F + r ^ (-2 : ℤ) * δ₅ * F * F +
      |ρ| * (J ^ ν * cU * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (J ^ ν))).toReal) ≤ Err →
    2 * (β * F + γ) + 2 * (r ^ (-2 : ℤ) * δ₁ * F) + 2 * (r ^ (-2 : ℤ) * δ₅ * F) +
      2 * (r ^ (-(3 / 2 : ℝ)) * (√(Fintype.card Λ) * (Υ * cU))) ≤ Err →
    r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F * F ≤ Err → 2 * (r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F) ≤ Err →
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
  intro S τ s vs 𝒬 e β ηi δ₁ δ₅ cU R Test he ha1 hM11 hM12 hPHg hPH hυ hG5 hk hcont hEx hTr hnet hLT hLp hF hDec
    hErrP hErrV hErrE1 hErrE2
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  have hK0 : 0 ≤ τ⁻¹ := inv_nonneg.2 hτ.le
  have hηi : 0 ≤ ηi := by have := Real.rpow_pos_of_pos hJ ν; positivity
  have hr2 : 0 ≤ r ^ (-2 : ℤ) := zpow_nonneg hr.le _
  refine ⟨hPHg, fun g hg => ⟨fun z₁ z₂ hz => ?_, ?_, fun gU hgU zz hzz => ?_⟩⟩
  · -- a pair has a triple in the range, so `𝒯` is not empty
    have hne : 𝒯.Nonempty := by
      have : ∃ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) := by
        rcases hz with (h' | h') | (h' | h') <;> obtain ⟨t, ht, -⟩ := isM12Pair_iff.1 h' <;> exact ⟨t, ht⟩
      obtain ⟨t, ht⟩ := this
      obtain ⟨t', ht', -⟩ := hnet t ht
      exact ⟨t', ht'⟩
    obtain ⟨hA, hB⟩ := hM11 hne g hg
    exact respAt_x1 hc hdeg hM hJ hr hv hv1 hH1 𝒯 hδ0 hδ hε₁ hε₂ hd1 hb hh hLip hF0 hτs he ha1 hA hB
      (fun t ht g₁ g₂ h₁ h₂ => hM12 t ht g g₁ g₂ hg h₁ h₂) (hPH g hg) hG5 hk hcont hEx hTr hnet hF hDec (hυ g hg)
      hErrP hErrV hErrE1 hErrE2 z₁ z₂ hz
  · refine ⟨fun z => if hz : 0 < z.im then Classical.choose (hEx z hz) else 0, fun z hz => ?_⟩
    simp only [hz, ↓reduceDIte]
    exact Classical.choose_spec (hEx z hz)
  · have hne : 𝒯.Nonempty := by
      rcases hLp zz hzz with (h' | h') | (h' | h')
      · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 h'
        exact ⟨t, hLT zz hzz t ht (Or.inl (Prod.ext h1 h2))⟩
      · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 h'
        exact ⟨t, hLT zz hzz t ht (Or.inr (Or.inl (Prod.ext h2 h1)))⟩
      · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 h'
        exact ⟨t, hLT zz hzz t ht (Or.inr (Or.inr (Or.inl (Prod.ext h1 (by simpa using congrArg conj h2)))))⟩
      · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 h'
        exact ⟨t, hLT zz hzz t ht (Or.inr (Or.inr (Or.inr (Prod.ext (by simpa using congrArg conj h1) h2))))⟩
    obtain ⟨hA, hB⟩ := hM11 hne g hg
    have e1 : F * (β * F + γ) + γ ≤ Err := by
      have : 0 ≤ r ^ (-2 : ℤ) * δ₁ * F * F := by positivity
      have : 0 ≤ r ^ (-2 : ℤ) * δ₅ * F * F := by positivity
      have : 0 ≤ |ρ| * (J ^ ν * cU * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (J ^ ν))).toReal) := by
        positivity
      linarith
    have e2 : 2 * (β * F + γ) ≤ Err := by
      have : 0 ≤ r ^ (-2 : ℤ) * δ₁ * F := by positivity
      have : 0 ≤ r ^ (-2 : ℤ) * δ₅ * F := by positivity
      have : 0 ≤ r ^ (-(3 / 2 : ℝ)) * (√(Fintype.card Λ) * (Υ * cU)) := by
        have := hΥ0
        positivity
      linarith
    have e3 : r ^ (-2 : ℤ) * τ⁻¹ * F * F ≤ Err := by
      have : r ^ (-2 : ℤ) * τ⁻¹ * F * F ≤ r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F * F := by
        have : 0 ≤ δ₁ + δ₅ := by positivity
        gcongr
        linarith
      linarith
    have e4 : 2 * (r ^ (-2 : ℤ) * τ⁻¹ * F) ≤ Err := by
      have : 2 * (r ^ (-2 : ℤ) * τ⁻¹ * F) ≤ 2 * (r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F) := by
        have : 0 ≤ δ₁ + δ₅ := by positivity
        gcongr
        linarith
      linarith
    exact respAt_list hc hdeg hJ hr hv hv1 𝒯 L hδ0 hδ hε₁ hε₂ hd1 he ha1 hA hB
      (fun t ht g₁ g₂ h₁ h₂ => hM12 t ht g g₁ g₂ hg h₁ h₂) (hPH g hg) hG5 hk hF hLT hLp e1 e2 e3 e4 gU hgU zz hzz

end QD.PResponse
