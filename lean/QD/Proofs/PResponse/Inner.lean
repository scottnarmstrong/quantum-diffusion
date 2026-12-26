module

public import QD.Proofs.PResponse.Event
public import QD.Proofs.PResponse.Datum
public import QD.Proofs.PResponse.PhFact
public import QD.Proofs.PResponse.TripleSet
public import QD.Proofs.PResponse.Prob
public import QD.Proofs.PResponse.ContAverage
public import QD.Proofs.PResponse.TimeOne
public import QD.Lib.LevelGrid
public import QD.Lib.GridDiameter
public import QD.Lib.CubeBox
public import QD.Proofs.PResponse.Large

/-!
# Proposition 17.1: the event of (17.4) and its probability at fixed parameters (proof of Proposition 17.1)

`inner_bound`: at fixed `M, j, E, r, a₀`, coefficients `(ρ_J, a_J)`, list `L` and Brownian family, the failure probability of
the event of `QD.PResponse.Stmt` is at most `C_D r^{-D}`, given the specialized clauses of the inputs (Theorem 3.3 per datum,
Lemma 16.5, Lemma 17.3, Proposition 16.3, Proposition 11.1 to time one, Proposition 5.1, Proposition 16.2) and the numerical
conditions. The event is: the event of Proposition 16.3, ellipticity, and at each triple of `𝒯` (`TripleSet.exists_triples`)
`Good`
at `s_J` and the time-one clauses; on it `event_body` gives (17.4).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.PResponse

/-- **The bound at fixed parameters** (proof of Proposition 17.1). -/
theorem inner_bound (hStab : QD.Stability.Stmt) {cstar lo hi : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hlo : -2 < lo) (hhi : hi < 2) {M : ℕ} (hM1 : 1 ≤ M) {B Cbulk : ℝ} (hB : 1 < B) (hCb : 0 ≤ Cbulk) {j : ℕ}
    {E r : ℝ} (hE : E ∈ Set.Icc lo hi) (a₀ : Site) {μ : Measure Cond} {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {ρJ : ℝ} {Cpr ν₀ Cemp q₀ γ₃ CG a e ν c C : ℝ}
    {δ ε₁ ε₂ d γ F b b₅ k Υ Lip Cp μ' D₀ CDh CD D kL νh ah bh : ℝ} (L : Finset (ℂ × ℂ))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {cr : Ω → Cond} (hW : IsBrownianFamily P ℱ W) (hcr : Measurable[ℱ 0] cr) (hlaw : P.map cr = μ) :
    let J := lengthJ M B j
    let n := ⌈r ^ 4⌉₊
    let Λ := cube a₀ n
    let sJ : ℝ≥0 := (timeOf J).toNNReal
    let vs := vStarReal E
    let τ := tauOf J
    let Mixed : ℂ → ℂ → Prop := fun z₁ z₂ => IsM12Pair J r ν E z₁ z₂ ∨ IsM12Pair J r ν E z₂ z₁
    let Equal : ℂ → ℂ → Prop := fun z₁ z₂ => IsM12Pair J r ν E z₁ (conj z₂) ∨ IsM12Pair J r ν E (conj z₁) z₂
    let Test : (EuclideanSpace ℝ (Fin 3) → ℂ) → Prop := IsTestFunctionWithin (J ^ ν)
    -- numerical facts
    18 ≤ J → J ^ (200 : ℝ) ≤ r → (n : ℝ) ≤ J ^ (B ^ 3) → 0 ≤ ν → ν ≤ 1 →
    3 / 2 * J ^ (2 * ν) ≤ J ^ (0.005 : ℝ) → J ^ ν * r ^ (-2 : ℝ) ≤ 1 → 0 < vs → vs ≤ 1 →
    0 ≤ ν₀ → 0 ≤ Cpr → 0 ≤ q₀ → CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ' →
    CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ' →
    (∀ x : ℝ, |x - E| ≤ J ^ (-10 : ℝ) → x ∈ Set.Icc ah bh) →
    (∀ η : ℝ, 0 < η → r ^ 2 * η ≤ J ^ ν → Cp * heightLength (1 - (sJ : ℝ)) η ^ (-0.1 : ℝ) ≤ b) →
    CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ b₅ → J ^ (ν₀ / 2) / vs ≤ Υ →
    (∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, Test f → scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ F) →
    J ^ ν ≤ J ^ νh → J ^ (-νh) ≤ J ^ (-ν) → 3 / 2 * J ^ ν / vs ≤ J ^ νh →
    NumOK J r ν vs (Fintype.card Λ) ρJ δ ε₁ ε₂ d γ F b b₅ k Υ Lip (r ^ (-10 : ℝ)) (C * J ^ (-c)) →
    (L.card : ℝ) ≤ r ^ kL →
    0 ≤ CDh * r ^ (-D) → 0 ≤ (n : ℝ) ^ (-D₀) →
    CDh * r ^ (-D) + ((6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ kL) *
      ((n : ℝ) ^ (-D₀) + Real.exp (-(J ^ (0.00003 : ℝ)))) ≤ CD * r ^ (-D) →
    -- the kernel at the triples
    (∀ cf : Cond, (∀ x j, 0 ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ t : ℝ × ℝ × ℝ,
      IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      ‖walkKernel (walkMatrix cf Λ) (timeOf J) (scStieltjes (up₁ t)) (scStieltjes (up₂ t))‖ ≤ k) →
    -- Theorem 3.3 per datum
    (∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ (𝒢 : Finpartition Λ) (Z : List ℂ),
      IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 Z →
      P {ω | ¬ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 Z a e (hermitianBM (walkMatrix cf Λ) W sJ ω)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-D₀))) →
    -- Lemma 16.5
    (∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [] →
      ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] a e H' →
      ∀ g : Λ → ℂ, IsPositiveBranch H' (walkMatrix cf Λ) (timeOf J) E g →
        let S := walkMatrix cf Λ
        let G := shiftedResolvent H' S (timeOf J) (E : ℂ) g
        let 𝒬 := slidingAverage Λ (ellOf J)
        let T := slidingTransform 𝒬 (massRatio g vs)
        let 𝒞 := slidingComparison S 𝒬 τ vs g G
        ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
          relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ ∧
        relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂) →
    -- Lemma 17.3
    (∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ z₁ z₂ : ℂ, IsM12Pair J r ν E z₁ z₂ →
      ∀ 𝒢 : Finpartition Λ, IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [z₁, conj z₂] →
      ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [z₁, conj z₂] a e H' →
      let S := walkMatrix cf Λ
      let s := timeOf J
      ∀ g g₁ g₂ : Λ → ℂ, IsPositiveBranch H' S s E g → IsUpperSolution H' S s z₁ g₁ →
        IsUpperSolution H' S s (conj z₂) g₂ →
        let G := shiftedResolvent H' S s (E : ℂ) g
        let 𝒬 := slidingAverage Λ (ellOf J)
        let T := slidingTransform 𝒬 (massRatio g vs)
        let 𝒞 := slidingComparison S 𝒬 τ vs g G
        let X := twoRes (shiftedResolvent H' S s z₁ g₁) (shiftedResolvent H' S s (conj z₂) g₂)ᴴ
        let v : Λ → ℂ := fun x => (g₁ x - conj (g₂ x)) / (2 * Complex.I)
        let Δ : ℂ := (z₁ - z₂) / (2 * Complex.I)
        let T' := transformT 𝒬 τ Δ (vs : ℂ) v
        let 𝒞' := comparisonC T' (transfer S τ X)
        IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧
        matOpNorm (T' - T) + (⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖) ≤ d ∧
        relNorm (energyForm S τ 0) (𝒞' - alphaTau τ Δ (vs : ℂ) • Matrix.diagonal (transposeSum T') - 𝒞) ≤
          ENNReal.ofReal ε₁) →
    -- Proposition 16.3
    P {ω | ¬ (
      let S := walkMatrix (cr ω) Λ
      let Hs := hermitianBM S W sJ ω
      (∃ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g) ∧
      ∀ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g →
        let G := shiftedResolvent Hs S (timeOf J) (E : ℂ) g
        let 𝒬 := slidingAverage Λ (ellOf J)
        let υ := massRatio g vs
        let T := slidingTransform 𝒬 υ
        let ϖ := transposeSum T
        let Cs := symPart (slidingComparison S 𝒬 τ vs g G)
        IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
        ∀ (ζ : ℂ) (f f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), ‖ζ‖ ≤ J ^ νh → 1 * J ^ (-νh) ≤ ζ.re →
          IsTestFunctionWithin (J ^ νh) f → IsTestFunctionWithin (J ^ νh) f₂ →
          (∃! u : Λ → ℂ, IsCubeResponse r τ Cs T ζ f u) ∧
          ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ),
            IsCubeResponse r τ Cs T ζ f u → IsDecayingSolution A ρJ ζ f ubar →
            let ubr : Λ → ℂ := fun x => sampleScaled r ubar x.1
            let avg : (Λ → ℂ) → ℂ := fun m =>
              ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, m x * sampleScaled r (fun y => f₂ y * ubar y) x.1
            scaledNorm r (u - ubr) + scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * ubr x) ≤ γ ∧
            ‖avg ϖ - (ρJ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ ∧
            ‖avg (fun x => (υ x : ℂ)) - (ρJ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ)} ≤
      ENNReal.ofReal (CDh * r ^ (-D)) →
    -- Proposition 11.1 to time one
    (∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J → ∀ (η : ℝ) (U : List ℂ), 0 < η → M6.IsInitialParams J n U →
      (∀ z ∈ U, z.im = η) → (∀ z ∈ U, z.re ∈ Set.Icc ah bh) →
      P {ω | M6.InitialEstimateUpper (walkMatrix cf Λ) Cpr ν₀ Cemp q₀ J μ' 𝒢 U (hermitianBM (walkMatrix cf Λ) W sJ ω) ∧
        ¬ QD.Lib.ContMeasurable.contClauses (walkMatrix cf Λ) (sJ : ℝ) U
          (Cp * heightLength (1 - (sJ : ℝ)) η ^ (-0.1 : ℝ)) (hermitianBM (walkMatrix cf Λ) W sJ ω)
          (hermitianBM (walkMatrix cf Λ) W 1 ω)} ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ))))) →
    -- Proposition 16.2
    (∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, Test f₁ → ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ ζ : ℂ, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρJ ζ f₁ (Ub ζ)) ∧
      (∀ (ζ : ℂ) ubar, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρJ ζ f₁ ubar → ubar = Ub ζ) ∧
      ∀ ζ ζ' : ℂ, J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ 3 / 2 * J ^ ν / vs → J ^ (-ν) ≤ ζ'.re → ‖ζ'‖ ≤ 3 / 2 * J ^ ν / vs →
        ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤ Lip * ‖ζ' - ζ‖) →
    -- the list
    (∀ zz ∈ L, Mixed zz.1 zz.2 ∨ Equal zz.1 zz.2) →
    P {ω | ¬ (
      let S := walkMatrix (cr ω) Λ
      let H1 := hermitianBM S W 1 ω
      let Hs := hermitianBM S W sJ ω
      let G1 : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z => (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
      (∃ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g) ∧
      ∀ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g →
        let υ := massRatio g vs
        (∀ z₁ z₂ : ℂ, Mixed z₁ z₂ ∨ Equal z₁ z₂ → RespAt J r ν E A ρJ (C * J ^ (-c)) υ (twoRes (G1 z₁) (G1 z₂)) z₁ z₂) ∧
        (∃ gU : ℂ → Λ → ℂ, ∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S (timeOf J) z (gU z)) ∧
        ∀ gU : ℂ → Λ → ℂ, (∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S (timeOf J) z (gU z)) →
          let Gs : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z =>
            if 0 < z.im then shiftedResolvent Hs S (timeOf J) z (gU z)
            else (shiftedResolvent Hs S (timeOf J) (conj z) (gU (conj z)))ᴴ
          ∀ zz ∈ L,
            let Xs := twoRes (Gs zz.1) (Gs zz.2)
            IsUnit (1 - (τ : ℂ) • (Xs * cplx S)) ∧
            RespAt J r ν E A ρJ (C * J ^ (-c)) υ ((1 - (τ : ℂ) • (Xs * cplx S))⁻¹ * Xs) zz.1 zz.2)} ≤
      ENNReal.ofReal (CD * r ^ (-D)) := by
  intro J n Λ sJ vs τ Mixed Equal Test hJ18 hrJ hnB hν0 hν1 hsep hJr hv hv1 hν₀ hCpr hq₀ hform hsame hre hbη hb₅ hΥ hF
    hνK hνre hR hnum hL hCD0 hn0 hprob hker hInd h11 h12 hPH htime hDec hLp
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hM0 : 0 < M := hM1
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hrJ
  have hr0 : 0 < r := by linarith
  obtain ⟨hn4, -⟩ := ceil_four_bounds hr1
  have hrn : r ≤ (n : ℝ) := (le_self_pow₀ hr1 (by norm_num)).trans hn4
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := hr1.trans hrn
    exact_mod_cast this
  have hΛ : IsCubeOfSide Λ n := ⟨a₀, rfl⟩
  have h90 : J ^ (90 : ℝ) ≤ n :=
    ((Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hrJ).trans hrn
  have hE2 : |E| ≤ 2 := abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
  -- the grid
  have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hℓJ : (ellOf J : ℝ) ≤ 2 * J := by
    have k1 : (ellOf J : ℝ) ≤ J ^ Numbers.cellExp + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
    have k2 : J ^ Numbers.cellExp ≤ J := by
      refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans_eq (Real.rpow_one J)
      unfold Numbers.cellExp
      norm_num
    linarith
  have hℓn : ellOf J ≤ n := by
    have k : 2 * J ≤ J ^ (90 : ℝ) := by
      calc 2 * J ≤ J * J := mul_le_mul_of_nonneg_right (by linarith) hJ0.le
        _ = J ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
        _ ≤ J ^ (90 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have : (ellOf J : ℝ) ≤ n := hℓJ.trans (k.trans h90)
    exact_mod_cast this
  obtain ⟨𝒢, h𝒢⟩ := QD.Lib.LevelGrid.exists_isGridOfLevel a₀ hℓ0 hℓn
  have hdiam : (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J := by
    have := QD.Lib.GridDiameter.gridDiameter_le h𝒢
    have : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by exact_mod_cast this
    linarith
  -- the triples
  have hh : (0 : ℝ) < r ^ (-10 : ℝ) := Real.rpow_pos_of_pos hr0 _
  obtain ⟨𝒯, h𝒯ne, hTr, hnet, hLT, hcard⟩ := exists_triples hJ1 hν0 hr0 hE2 hJr hh L
  -- the time `s_J`
  have hτ0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hs0 : 0 ≤ timeOf J := by unfold timeOf; linarith
  have hs1 : timeOf J ≤ 1 := by unfold timeOf; linarith
  have hsJ : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ hs0
  have hsJ0 : 0 < sJ := by
    rw [← NNReal.coe_pos, hsJ]
    unfold timeOf
    linarith
  have hsJ1 : sJ < 1 := by
    rw [← NNReal.coe_lt_coe, hsJ, NNReal.coe_one]
    unfold timeOf
    linarith
  have hτs : 1 - timeOf J = tauOf J := by unfold timeOf tauOf; ring
  -- facts at a triple
  have hsep' := hsep
  have hpos : ∀ t ∈ 𝒯, 0 < t.2.2 := fun t ht => by
    obtain ⟨-, hη, -⟩ := triple_bounds (hTr t ht)
    have : 0 < J ^ (-ν) := Real.rpow_pos_of_pos hJ0 _
    nlinarith [sq_nonneg r]
  have hdat : ∀ t ∈ 𝒯, IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [up₁ t, up₂ t] := fun t ht =>
    datum_pair hlo hhi hCb hE hΛ hJ1 hrJ hν1 hsep h90 hnB h𝒢 (hTr t ht)
  have hUt : ∀ t ∈ 𝒯, ∀ z ∈ [up₁ t, up₂ t], 0 < z.im := fun t ht z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simpa using hpos t ht
  -- the probabilities
  have hGd : ∀ t ∈ 𝒯, P {ω | ¬ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (cr ω) j E 𝒢 [up₁ t, up₂ t] a e
      (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-D₀)) := fun t ht =>
    prob_not_good_le hμ hW hcr hlaw hM0 hB hΛ hJ18 (hUt t ht) hsJ hsJ0
      fun cf hcf hdeg => hInd cf hcf hdeg 𝒢 _ (hdat t ht)
  have hCt : ∀ t ∈ 𝒯, P {ω | GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (cr ω) j E 𝒢 [up₁ t, up₂ t] a e
      (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω) ∧
      ¬ QD.Lib.ContMeasurable.contClauses (walkMatrix (cr ω) Λ) (sJ : ℝ) [up₁ t, up₂ t]
        (Cp * heightLength (1 - (sJ : ℝ)) t.2.2 ^ (-0.1 : ℝ))
        (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω) (hermitianBM (walkMatrix (cr ω) Λ) W 1 ω)} ≤
      ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
    intro t ht
    obtain ⟨-, -, -, d4, d5, -⟩ := pair_data hJ1 hrJ hν1 hsep (hTr t ht)
    rw [Complex.conj_conj] at d5
    refine prob_good_not_cont_le hStab hμ hW hcr hlaw hM0 hB hΛ hn1 hJ18 (hUt t ht) hsJ hsJ0 hsJ1
      (fun cf H => M6.InitialEstimateUpper (walkMatrix cf Λ) Cpr ν₀ Cemp q₀ J μ' 𝒢 [up₁ t, up₂ t] H)
      (fun cf _ _ H hG => init_of_good hJ1 hν₀ hCpr hq₀ hform hsame hG) fun cf hcf hdeg => ?_
    refine htime cf hcf hdeg 𝒢 hdiam t.2.2 _ (hpos t ht) (initialParams_pair hJ1 hrJ hν1 hsep (hTr t ht)) ?_ ?_
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hre _ d4
      · exact hre _ d5
  have hC := prob_not_elliptic hμ ((hcr.mono (ℱ.le 0) le_rfl).aemeasurable) hlaw
  have hTot := prob_total P 𝒯 _ _ _ _ (by positivity) hn0 (Real.exp_pos _).le hPH hC hGd hCt
  refine (measure_mono ?_).trans (hTot.trans ?_)
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hev
    apply hω
    obtain ⟨hA, hCω, -, hT⟩ := hev
    have hc : ∀ x j, 0 ≤ cr ω x j := fun x j => hc0.le.trans (hCω.1 x j)
    have hH1 := QD.Lib.M8Stretch.isHermitian_hermitianBM (walkMatrix (cr ω) Λ) W 1 ω
    have hHs := QD.Lib.M8Stretch.isHermitian_hermitianBM (walkMatrix (cr ω) Λ) W sJ ω
    have hst := hStab cstar hc0 hc12 Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn1) (cr ω) hCω.1 hCω.2 M hM0
      _ hHs (timeOf J) hs0 hs1
    have hτpos : 0 < 1 - timeOf J := by rw [hτs]; unfold tauOf; exact hτ0
    have hU : ∀ z : ℂ, ∀ g g' : Λ → ℂ, IsUpperSolution (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)
        (walkMatrix (cr ω) Λ) (timeOf J) z g → IsUpperSolution (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)
        (walkMatrix (cr ω) Λ) (timeOf J) z g' → g = g' := by
      intro z g g' hg hg'
      have hz : 0 < z.im := hg.1
      exact (hst.1 z hz).unique hg hg'
    have hEx : ∀ z : ℂ, 0 < z.im → ∃ g' : Λ → ℂ, IsUpperSolution (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)
        (walkMatrix (cr ω) Λ) (timeOf J) z g' := fun z hz => (hst.1 z hz).exists
    have hP : ∀ g g' : Λ → ℂ, IsPositiveBranch (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)
        (walkMatrix (cr ω) Λ) (timeOf J) E g → IsPositiveBranch (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)
        (walkMatrix (cr ω) Λ) (timeOf J) E g' → g' = g := fun g g' hg hg' =>
      (hst.2.2 hτpos E g hg).1 g' hg'
    have hcont : ∀ t ∈ 𝒯, QD.Lib.ContMeasurable.contClauses (walkMatrix (cr ω) Λ) (timeOf J) [up₁ t, up₂ t] b
        (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω) (hermitianBM (walkMatrix (cr ω) Λ) W 1 ω) := by
      intro t ht
      have h2 : QD.Lib.ContMeasurable.contClauses (walkMatrix (cr ω) Λ) (sJ : ℝ) [up₁ t, up₂ t]
          (Cp * heightLength (1 - (sJ : ℝ)) t.2.2 ^ (-0.1 : ℝ))
          (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω) (hermitianBM (walkMatrix (cr ω) Λ) W 1 ω) := (hT t ht).2
      obtain ⟨-, -, hη2⟩ := triple_bounds (hTr t ht)
      have h3 := contClauses_mono h2 (hbη _ (hpos t ht) hη2)
      rwa [hsJ] at h3
    have key := event_body hc hCω.2 hM1 rfl hJ0 hr0 hv hv1 hH1 (Hs := hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)
      (𝒢 := 𝒢) (a := a) (e := e) 𝒯 L hnum hτs h𝒯ne hb₅ hΥ
      (h11 (cr ω) hCω.1 hCω.2 𝒢 (datum_nil hlo hhi hCb hE hΛ hJ1 h90 hnB h𝒢) _)
      (fun t ht hG => h12 (cr ω) hCω.1 hCω.2 (up₁ t) (conj (up₂ t)) (hTr t ht) 𝒢
          (by rw [Complex.conj_conj]; exact hdat t ht) _ hG)
      (ph_fact (c := cr ω) (Hs := hermitianBM (walkMatrix (cr ω) Λ) W sJ ω) (A := A) (ρ := ρJ) (γ := γ)
        (E := E) hr0 hνK hνre hR hA) (fun t ht => (hT t ht).1) hU hEx hP
      (fun t ht => hker (cr ω) hc hCω.2 t (hTr t ht))
      hcont hTr hnet hLT hLp hF hDec
    exact key
  · refine ENNReal.ofReal_le_ofReal (le_trans ?_ hprob)
    have hy : 0 ≤ (n : ℝ) ^ (-D₀) + Real.exp (-(J ^ (0.00003 : ℝ))) := by positivity
    have : (𝒯.card : ℝ) ≤ (6 / r ^ (-10 : ℝ) + 2) ^ 3 + 3 * r ^ kL := by linarith
    gcongr

end QD.PResponse
