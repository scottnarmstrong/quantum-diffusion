module

public import QD.Proofs.PResponse.TripleMixed
public import QD.Proofs.PResponse.TripleEqual
public import QD.Proofs.PResponse.Shift
public import QD.Proofs.PResponse.Triples
public import QD.Lib.MomentKernel

/-!
# Proposition 17.1: (17.4) for `X_1` at every pair, from the data at the net (Steps 2-5)

proof of Proposition 17.1. `respAt_x1`: if every triple of the range has a triple of the finite set `𝒯` within
`h` in each coordinate (the net of Step 1), and at every triple of `𝒯` the clauses of Lemma 17.3, (G5), and the time-one
clauses hold, together with the clauses of Lemma 16.5 and Proposition 16.3 at the positive branch `g`, a solution map of
Proposition 16.2 with a Lipschitz bound in `ζ` and `|υ| ≤ Υ`, then `Resp υ X_1 z₁ z₂` holds for all pairs in (17.2), in
either order and of either sign type, with any error `Err` above the explicit sums of Steps 3-5.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The lower bound `η ≥ η₀ = (J^νr²)⁻¹` on a triple of the range. -/
lemma eta0_le {J r ν E : ℝ} (hJ : 0 < J) (hr : 0 < r) {t : ℝ × ℝ × ℝ}
    (h : IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) : (J ^ ν * r ^ 2)⁻¹ ≤ t.2.2 := by
  have h2 := (triple_bounds h).2.1
  rw [Real.rpow_neg hJ.le] at h2
  rw [mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact h2

/-- `b/|Δ| ≤ bJ^νr²` on a triple of the range. -/
lemma div_gap_le {J r ν E b : ℝ} (hJ : 0 < J) (hr : 0 < r) (hb : 0 ≤ b) {t : ℝ × ℝ × ℝ}
    (h : IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) :
    b / ‖specGap (up₁ t) (conj (up₂ t))‖ ≤ b * (J ^ ν * r ^ 2) := by
  have h0 := eta0_le hJ hr h
  have hη : 0 < (J ^ ν * r ^ 2)⁻¹ := by have := Real.rpow_pos_of_pos hJ ν; positivity
  have hre : (specGap (up₁ t) (conj (up₂ t))).re = t.2.2 := by
    simp only [specGap, up₁, conj_up₂]
    exact delta_re _ _ _
  have hn : (J ^ ν * r ^ 2)⁻¹ ≤ ‖specGap (up₁ t) (conj (up₂ t))‖ :=
    h0.trans (hre ▸ Complex.re_le_norm _)
  calc b / ‖specGap (up₁ t) (conj (up₂ t))‖ ≤ b / (J ^ ν * r ^ 2)⁻¹ :=
        div_le_div_of_nonneg_left hb hη hn
    _ = b * (J ^ ν * r ^ 2) := by rw [div_inv_eq_mul]

/-- Step 5 at a mixed pair (proof of Proposition 17.1): from the net triple to any triple of the
range. -/
theorem x1_mixed_lines {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {J r ν E : ℝ}
    (hJ : 0 < J) (hr : 0 < r) (hv : 0 < vStarReal E) (hv1 : vStarReal E ≤ 1)
    {Hs H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : H1.IsHermitian) {g : Λ → ℂ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ δ ε₁ ε₂ d γ F b Υ Lip h Err : ℝ} {ga : ℂ → Λ → ℂ} (𝒯 : Finset (ℝ × ℝ × ℝ))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hd1 : d ≤ 1 / 4) (hb : 0 ≤ b)
    (hLip : 0 ≤ Lip) (hF0 : 0 ≤ F) (hτs : 1 - timeOf J = tauOf J) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    let G := shiftedResolvent Hs S s (E : ℂ) g
    let 𝒬 := slidingAverage Λ (ellOf J)
    let υ := massRatio g vs
    let T := slidingTransform 𝒬 υ
    let 𝒞 := slidingComparison S 𝒬 τ vs g G
    let e := ε₁ + ε₂ / 2 + 3 * (9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * J ^ ν / vs * d
    let β := 16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹
    let ηi := J ^ ν * r ^ 2
    let δ₁ := b * ηi
    let δ₅ := 2 * (2 * h) * (ηi * ηi * ηi)
    let cU := Lip * (r ^ 2 * (2 * h) / vs)
    let R := 3 / 2 * J ^ ν / vs
    let Test : (EuclideanSpace ℝ (Fin 3) → ℂ) → Prop := IsTestFunctionWithin (J ^ ν)
    e ≤ J ^ (-ν) / 4 → J ^ (-ν) ≤ 1 →
    ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
      relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ →
    relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂ →
    (∀ t ∈ 𝒯, ∀ g₁ g₂ : Λ → ℂ, IsUpperSolution Hs S s (up₁ t) g₁ →
      IsUpperSolution Hs S s (conj (conj (up₂ t))) g₂ →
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
    (∀ (ζ : ℂ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R → Test f₁ → Test f₂ →
      (∃ u : Λ → ℂ, IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u) ∧
      ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ), IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u →
        IsDecayingSolution A ρ ζ f₁ ubar →
        scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ γ ∧
        ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 -
          (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ) →
    (∀ t ∈ 𝒯, QD.Lib.ContMeasurable.contClauses S s [up₁ t, up₂ t] b Hs H1) →
    (∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S s z (ga z)) →
    (∀ t ∈ 𝒯, IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) →
    (∀ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      ∃ t' ∈ 𝒯, |t.1 - t'.1| ≤ h ∧ |t.2.1 - t'.2.1| ≤ h ∧ |t.2.2 - t'.2.2| ≤ h) →
    (∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, Test f → scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ F) →
    (∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, Test f₁ → ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ ζ : ℂ, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ (Ub ζ)) ∧
      (∀ (ζ : ℂ) ubar, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ ubar → ubar = Ub ζ) ∧
      ∀ ζ ζ' : ℂ, J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R → J ^ (-ν) ≤ ζ'.re → ‖ζ'‖ ≤ R →
        ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤ Lip * ‖ζ' - ζ‖) →
    (∀ x, |υ x| ≤ Υ) →
    F * (β * F + γ) + γ + r ^ (-2 : ℤ) * δ₁ * F * F + r ^ (-2 : ℤ) * δ₅ * F * F +
      |ρ| * (J ^ ν * cU * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (J ^ ν))).toReal) ≤ Err →
    2 * (β * F + γ) + 2 * (r ^ (-2 : ℤ) * δ₁ * F) + 2 * (r ^ (-2 : ℤ) * δ₅ * F) +
      2 * (r ^ (-(3 / 2 : ℝ)) * (√(Fintype.card Λ) * (Υ * cU))) ≤ Err →
    ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → ∀ f₁ f₂, Test f₁ → Test f₂ →
    ∀ ubar, IsDecayingSolution A ρ (((r ^ 2 : ℝ) : ℂ) * ((up₁ t - conj (up₂ t)) / (2 * Complex.I)) / (vs : ℂ))
      f₁ ubar →
      Lines r f₁ f₂ (twoRes (matResolvent H1 (up₁ t)) (matResolvent H1 (conj (up₂ t))))
        ((ρ : ℂ) * ∫ y, f₂ y * ubar y) (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) Err Err ∧
      Lines r f₁ f₂ (twoRes (matResolvent H1 (conj (up₂ t))) (matResolvent H1 (up₁ t)))
        ((ρ : ℂ) * ∫ y, f₂ y * ubar y) (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) Err Err := by
  intro S τ s vs G 𝒬 υ T 𝒞 e β ηi δ₁ δ₅ cU R Test he ha1 hM11 hCC hM12 hPH hcont hga hTr hnet hF hDec hυ
    hErrP hErrV
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  have hηi : 0 < ηi := by have := Real.rpow_pos_of_pos hJ ν; positivity
  have hη₀ : 0 < ηi⁻¹ := inv_pos.2 hηi
  have hr2 : 0 ≤ r ^ (-2 : ℤ) := zpow_nonneg hr.le _
  have him : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → 0 < t.2.2 := fun t ht => by
    have := (im_pos_of_pair hJ ht).1
    simpa using this
  have hgaU : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → ∀ z ∈ [up₁ t, up₂ t], IsUpperSolution Hs S s z (ga z) :=
    fun t ht z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> exact hga _ (by simpa using him t ht)
  -- `η ≥ η₀` on the range
  have hη0 : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → ηi⁻¹ ≤ t.2.2 := fun t ht => eta0_le hJ hr ht
  -- **mixed pairs**
  intro t ht f₁ f₂ h₁ h₂ ubar hu
  obtain ⟨t', ht', d1, d2, d3⟩ := hnet t ht
  have hT' := hTr t' ht'
  obtain ⟨-, -, -, hζre', hζn', -⟩ := pair_params hr hJ hT' hτ hv hv1
  obtain ⟨-, -, -, hζre, hζn, -⟩ := pair_params hr hJ ht hτ hv hv1
  obtain ⟨Ub, hUb, hUq, hUL⟩ := hDec f₁ h₁
  have hu' := hUq _ ubar hζre hu
  subst hu'
  have hup1 : IsUpperSolution Hs S s (up₁ t') (ga (up₁ t')) := hgaU t' hT' _ (by simp)
  have hup2 : IsUpperSolution Hs S s (conj (conj (up₂ t'))) (ga (up₂ t')) := by
    rw [Complex.conj_conj]; exact hgaU t' hT' _ (by simp)
  obtain ⟨hN, hdd, hC'⟩ := hM12 t' ht' _ _ hup1 hup2
  obtain ⟨⟨u, hcube⟩, hbd⟩ := hPH _ f₁ f₂ hζre' hζn' h₁ h₂
  obtain ⟨hhom, havg⟩ := hbd u _ hcube (hUb _ hζre')
  have hcb := hcont t' ht' ga (hgaU t' hT')
  obtain ⟨-, -, -, hL1, hL2⟩ := mixed_triple (z₁ := up₁ t') (w := up₂ t') (U := [up₁ t', up₂ t']) hc hdeg hJ hr hT'
    hv hv1 hH1 (by simp) (by simp) hδ0 hδ hε₁ hε₂ hd1 hb he ha1 hM11 hCC hN hdd hC' hcb hτs f₁ f₂ _ u _ hcube
    hhom havg (hF f₁ h₁) (hF f₂ h₂)
  have hgap := div_gap_le hJ hr hb hT'
  have m1 : r ^ (-2 : ℤ) * (b / ‖specGap (up₁ t') (conj (up₂ t'))‖) * F * F ≤ r ^ (-2 : ℤ) * δ₁ * F * F := by
    gcongr
  have m2 : 2 * (r ^ (-2 : ℤ) * (b / ‖specGap (up₁ t') (conj (up₂ t'))‖) * F) ≤ 2 * (r ^ (-2 : ℤ) * δ₁ * F) := by
    gcongr
  -- the shift from `t'` to `t`
  have hc1 : ‖up₁ t - up₁ t'‖ ≤ 2 * h := norm_up₁_sub_le d1 d3
  have hc2 : ‖conj (up₂ t) - conj (up₂ t')‖ ≤ 2 * h := by rw [norm_conj_sub]; exact norm_up₂_sub_le d2 d3
  have i1 : ηi⁻¹ ≤ |(up₁ t).im| := by rw [up₁_im, abs_of_pos (him t ht)]; exact hη0 t ht
  have i2 : ηi⁻¹ ≤ |(conj (up₂ t)).im| := by
    rw [Complex.conj_im, up₂_im, abs_neg, abs_of_pos (him t ht)]; exact hη0 t ht
  have i1' : ηi⁻¹ ≤ |(up₁ t').im| := by rw [up₁_im, abs_of_pos (him t' hT')]; exact hη0 t' hT'
  have i2' : ηi⁻¹ ≤ |(conj (up₂ t')).im| := by
    rw [Complex.conj_im, up₂_im, abs_neg, abs_of_pos (him t' hT')]; exact hη0 t' hT'
  have hdiff : ∀ y, ‖Ub (((r ^ 2 : ℝ) : ℂ) * ((up₁ t' - conj (up₂ t')) / (2 * Complex.I)) / (vs : ℂ)) y -
      Ub (((r ^ 2 : ℝ) : ℂ) * ((up₁ t - conj (up₂ t)) / (2 * Complex.I)) / (vs : ℂ)) y‖ ≤ cU := by
    intro y
    refine (hUL _ _ hζre hζn hζre' hζn' y).trans (mul_le_mul_of_nonneg_left ?_ hLip)
    rw [← sub_div, ← mul_sub, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hv, abs_of_nonneg (sq_nonneg r)]
    gcongr
    exact norm_gap_sub_le (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
  have hcont1 := (hUb _ hζre).1.continuous
  have hcont2 := (hUb _ hζre').1.continuous
  have hηi3 : ηi⁻¹⁻¹ = ηi := inv_inv ηi
  refine ⟨?_, ?_⟩
  · have := mixed_shift hM hH1 hη₀ i1 i2 i1' i2' hc1 hc2 hr (Real.rpow_nonneg hJ.le ν) h₂ hcont1 hcont2 hdiff hυ
      (lines_mono (P' := F * (β * F + γ) + γ + r ^ (-2 : ℤ) * δ₁ * F * F)
        (V' := 2 * (β * F + γ) + 2 * (r ^ (-2 : ℤ) * δ₁ * F)) hL1 (by linarith) (by linarith)) (hF f₁ h₁) (hF f₂ h₂)
    rw [hηi3] at this
    exact lines_mono this (by linarith) (by linarith)
  · have := mixed_shift hM hH1 hη₀ i2 i1 i2' i1' hc2 hc1 hr (Real.rpow_nonneg hJ.le ν) h₂ hcont1 hcont2 hdiff hυ
      (lines_mono (P' := F * (β * F + γ) + γ + r ^ (-2 : ℤ) * δ₁ * F * F)
        (V' := 2 * (β * F + γ) + 2 * (r ^ (-2 : ℤ) * δ₁ * F)) hL2 (by linarith) (by linarith)) (hF f₁ h₁) (hF f₂ h₂)
    rw [hηi3] at this
    exact lines_mono this (by linarith) (by linarith)

/-- Step 5 at an equal pair (proof of Proposition 17.1): `‖X_1‖ ≤ τ⁻¹ + bJ^νr² + 4h(J^νr²)³` on the
range. -/
theorem x1_equal_norm {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {J r ν E : ℝ}
    (hJ : 0 < J) (hr : 0 < r) {Hs H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : H1.IsHermitian)
    {ga : ℂ → Λ → ℂ} {b b₅ k h : ℝ} (𝒯 : Finset (ℝ × ℝ × ℝ)) (hb : 0 ≤ b)
    (hτs : 1 - timeOf J = tauOf J) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let ηi := J ^ ν * r ^ 2
    let δ₁ := b * ηi
    let δ₅ := 2 * (2 * h) * (ηi * ηi * ηi)
    (∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S s z (ga z)) →
    (∀ t ∈ 𝒯, ∀ ga : ℂ → Λ → ℂ, (∀ z ∈ [up₁ t, up₂ t], IsUpperSolution Hs S s z (ga z)) →
      ∃ K : Matrix Λ Λ ℂ, sameSignError τ t.2.2
        (twoRes (shiftedResolvent Hs S s (up₁ t) (ga (up₁ t))) (shiftedResolvent Hs S s (up₂ t) (ga (up₂ t)))) K ≤ b₅ ∧
        ‖K‖ ≤ k) →
    τ * k + b₅ ≤ 1 / 2 →
    (∀ t ∈ 𝒯, QD.Lib.ContMeasurable.contClauses S s [up₁ t, up₂ t] b Hs H1) →
    (∀ t ∈ 𝒯, IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) →
    (∀ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      ∃ t' ∈ 𝒯, |t.1 - t'.1| ≤ h ∧ |t.2.1 - t'.2.1| ≤ h ∧ |t.2.2 - t'.2.2| ≤ h) →
    ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
    matOpNorm (twoRes (matResolvent H1 (up₁ t)) (matResolvent H1 (up₂ t))) ≤ τ⁻¹ + δ₁ + δ₅ ∧
    matOpNorm (twoRes (matResolvent H1 (conj (up₁ t))) (matResolvent H1 (conj (up₂ t)))) ≤ τ⁻¹ + δ₁ + δ₅ := by
  intro S τ s ηi δ₁ δ₅ hga hG5 hk hcont hTr hnet
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  have hηi : 0 < ηi := by have := Real.rpow_pos_of_pos hJ ν; positivity
  have hη₀ : 0 < ηi⁻¹ := inv_pos.2 hηi
  have him : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → 0 < t.2.2 := fun t ht => by
    have := (im_pos_of_pair hJ ht).1
    simpa using this
  have hgaU : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → ∀ z ∈ [up₁ t, up₂ t], IsUpperSolution Hs S s z (ga z) :=
    fun t ht z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> exact hga _ (by simpa using him t ht)
  -- `η ≥ η₀` on the range
  have hη0 : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → ηi⁻¹ ≤ t.2.2 := fun t ht => eta0_le hJ hr ht
  -- **equal pairs**
  intro t ht
  obtain ⟨t', ht', d1, d2, d3⟩ := hnet t ht
  have hT' := hTr t' ht'
  obtain ⟨K, hK5, hKn⟩ := hG5 t' ht' ga (hgaU t' hT')
  have hcb := hcont t' ht' ga (hgaU t' hT')
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg
  obtain ⟨-, -, -, -, n1, n2⟩ := equal_triple hS hτ hτs hH1 hcb (z₁ := up₁ t') (z₂ := up₂ t') (by simp) (by simp)
    (up₁_im t') (him t' hT') hK5 hKn hk
  have hbη : b / t'.2.2 ≤ δ₁ := by
    calc b / t'.2.2 ≤ b / ηi⁻¹ := div_le_div_of_nonneg_left hb hη₀ (hη0 t' hT')
      _ = δ₁ := by rw [div_inv_eq_mul]
  have hc1 : ‖up₁ t - up₁ t'‖ ≤ 2 * h := norm_up₁_sub_le d1 d3
  have hc2 : ‖up₂ t - up₂ t'‖ ≤ 2 * h := norm_up₂_sub_le d2 d3
  have him1 : ∀ u : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ u) (conj (up₂ u)) →
      ηi⁻¹ ≤ |(up₁ u).im| ∧ ηi⁻¹ ≤ |(up₂ u).im| ∧ ηi⁻¹ ≤ |(conj (up₁ u)).im| ∧ ηi⁻¹ ≤ |(conj (up₂ u)).im| :=
    fun u hu => by
      simp only [Complex.conj_im, up₁_im, up₂_im, abs_neg, abs_of_pos (him u hu)]
      exact ⟨hη0 u hu, hη0 u hu, hη0 u hu, hη0 u hu⟩
  obtain ⟨a1, a2, a3, a4⟩ := him1 t ht
  obtain ⟨b1, b2, b3, b4⟩ := him1 t' hT'
  have hL : ‖twoRes (matResolvent H1 (up₁ t)) (matResolvent H1 (up₂ t)) -
      twoRes (matResolvent H1 (up₁ t')) (matResolvent H1 (up₂ t'))‖ ≤
      (‖up₁ t - up₁ t'‖ + ‖up₂ t - up₂ t'‖) * (ηi⁻¹⁻¹ * ηi⁻¹⁻¹ * ηi⁻¹⁻¹) :=
    norm_twoRes_res_sub_le hM hH1 hη₀ a1 a2 b1 b2
  have hL' : ‖twoRes (matResolvent H1 (conj (up₁ t))) (matResolvent H1 (conj (up₂ t))) -
      twoRes (matResolvent H1 (conj (up₁ t'))) (matResolvent H1 (conj (up₂ t')))‖ ≤
      (‖conj (up₁ t) - conj (up₁ t')‖ + ‖conj (up₂ t) - conj (up₂ t')‖) * (ηi⁻¹⁻¹ * ηi⁻¹⁻¹ * ηi⁻¹⁻¹) :=
    norm_twoRes_res_sub_le hM hH1 hη₀ a3 a4 b3 b4
  rw [inv_inv] at hL hL'
  rw [norm_conj_sub] at hL'
  rw [norm_conj_sub] at hL'
  have hδ5 : (‖up₁ t - up₁ t'‖ + ‖up₂ t - up₂ t'‖) * (ηi * ηi * ηi) ≤ δ₅ := by
    have : 0 ≤ ηi * ηi * ηi := by positivity
    simp only [δ₅]
    nlinarith
  have tri : ∀ X X' : Matrix Λ Λ ℂ, matOpNorm X ≤ matOpNorm X' + ‖X - X'‖ := fun X X' => by
    change ‖X‖ ≤ ‖X'‖ + ‖X - X'‖
    have := norm_add_le X' (X - X')
    rwa [add_sub_cancel] at this
  refine ⟨(tri _ (twoRes (matResolvent H1 (up₁ t')) (matResolvent H1 (up₂ t')))).trans ?_,
    (tri _ (twoRes (matResolvent H1 (conj (up₁ t'))) (matResolvent H1 (conj (up₂ t'))))).trans ?_⟩
  · have := hL.trans hδ5; linarith only [this, n1, hbη]
  · have := hL'.trans hδ5; linarith only [this, n2, hbη]

/-- **(17.4) for `X_1` at every pair** (proof of Proposition 17.1). -/
theorem respAt_x1 {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {J r ν E : ℝ}
    (hJ : 0 < J) (hr : 0 < r) (hv : 0 < vStarReal E) (hv1 : vStarReal E ≤ 1)
    {Hs H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : H1.IsHermitian) {g : Λ → ℂ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ δ ε₁ ε₂ d γ F b b₅ k Υ Lip h Err : ℝ} (𝒯 : Finset (ℝ × ℝ × ℝ))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hd1 : d ≤ 1 / 4) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hLip : 0 ≤ Lip) (hF0 : 0 ≤ F) (hτs : 1 - timeOf J = tauOf J) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    let G := shiftedResolvent Hs S s (E : ℂ) g
    let 𝒬 := slidingAverage Λ (ellOf J)
    let υ := massRatio g vs
    let T := slidingTransform 𝒬 υ
    let 𝒞 := slidingComparison S 𝒬 τ vs g G
    let e := ε₁ + ε₂ / 2 + 3 * (9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2)) + 3 / 2 * J ^ ν / vs * d
    let β := 16 * d / J ^ (-ν) + 48 * e / (J ^ (-ν)) ^ 2 + (r ^ 2 * τ)⁻¹
    let ηi := J ^ ν * r ^ 2
    let δ₁ := b * ηi
    let δ₅ := 2 * (2 * h) * (ηi * ηi * ηi)
    let cU := Lip * (r ^ 2 * (2 * h) / vs)
    let R := 3 / 2 * J ^ ν / vs
    let Test : (EuclideanSpace ℝ (Fin 3) → ℂ) → Prop := IsTestFunctionWithin (J ^ ν)
    e ≤ J ^ (-ν) / 4 → J ^ (-ν) ≤ 1 →
    ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
      relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ →
    relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂ →
    (∀ t ∈ 𝒯, ∀ g₁ g₂ : Λ → ℂ, IsUpperSolution Hs S s (up₁ t) g₁ →
      IsUpperSolution Hs S s (conj (conj (up₂ t))) g₂ →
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
    (∀ (ζ : ℂ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R → Test f₁ → Test f₂ →
      (∃ u : Λ → ℂ, IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u) ∧
      ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ), IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u →
        IsDecayingSolution A ρ ζ f₁ ubar →
        scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ γ ∧
        ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 -
          (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ) →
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
    (∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, Test f → scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ F) →
    (∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, Test f₁ → ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ ζ : ℂ, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ (Ub ζ)) ∧
      (∀ (ζ : ℂ) ubar, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ ubar → ubar = Ub ζ) ∧
      ∀ ζ ζ' : ℂ, J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R → J ^ (-ν) ≤ ζ'.re → ‖ζ'‖ ≤ R →
        ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤ Lip * ‖ζ' - ζ‖) →
    (∀ x, |υ x| ≤ Υ) →
    F * (β * F + γ) + γ + r ^ (-2 : ℤ) * δ₁ * F * F + r ^ (-2 : ℤ) * δ₅ * F * F +
      |ρ| * (J ^ ν * cU * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (J ^ ν))).toReal) ≤ Err →
    2 * (β * F + γ) + 2 * (r ^ (-2 : ℤ) * δ₁ * F) + 2 * (r ^ (-2 : ℤ) * δ₅ * F) +
      2 * (r ^ (-(3 / 2 : ℝ)) * (√(Fintype.card Λ) * (Υ * cU))) ≤ Err →
    r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F * F ≤ Err → 2 * (r ^ (-2 : ℤ) * (τ⁻¹ + δ₁ + δ₅) * F) ≤ Err →
    ∀ z₁ z₂ : ℂ, ((IsM12Pair J r ν E z₁ z₂ ∨ IsM12Pair J r ν E z₂ z₁) ∨
      (IsM12Pair J r ν E z₁ (conj z₂) ∨ IsM12Pair J r ν E (conj z₁) z₂)) →
      RespAt J r ν E A ρ Err υ (twoRes (matResolvent H1 z₁) (matResolvent H1 z₂)) z₁ z₂ := by
  intro S τ s vs G 𝒬 υ T 𝒞 e β ηi δ₁ δ₅ cU R Test he ha1 hM11 hCC hM12 hPH hG5 hk hcont hEx hTr hnet hF hDec hυ
    hErrP hErrV hErrE1 hErrE2
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  have hηi : 0 < ηi := by have := Real.rpow_pos_of_pos hJ ν; positivity
  have him : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → 0 < t.2.2 := fun t ht => by
    have := (im_pos_of_pair hJ ht).1
    simpa using this
  let ga : ℂ → Λ → ℂ := fun z => if hz : 0 < z.im then Classical.choose (hEx z hz) else 0
  have hga : ∀ z, 0 < z.im → IsUpperSolution Hs S s z (ga z) := fun z hz => by
    simp only [ga, hz, ↓reduceDIte]
    exact Classical.choose_spec (hEx z hz)
  have keyM := x1_mixed_lines hc hdeg hM hJ hr hv hv1 hH1 𝒯 hδ0 hδ hε₁ hε₂ hd1 hb hLip hF0 hτs he ha1 hM11 hCC hM12
    hPH hcont hga hTr hnet hF hDec hυ hErrP hErrV
  have keyE := x1_equal_norm hc hdeg hM hJ hr hH1 𝒯 hb hτs hga hG5 hk hcont hTr hnet
  -- **the four forms**
  have hK0 : 0 ≤ τ⁻¹ + δ₁ + δ₅ := by have := hh; positivity
  intro z₁ z₂ hz
  rcases hz with (hm | hm) | (he' | he')
  · obtain ⟨t, ht, rfl, rfl⟩ := isM12Pair_iff.1 hm
    refine respAt_of_mixed hJ (Or.inl hm) fun f₁ f₂ h₁ h₂ ubar hu => ?_
    simp only [show 0 < (up₁ t).im by simpa using him t ht, ↓reduceIte] at hu
    exact (keyM t ht f₁ f₂ h₁ h₂ ubar hu).1
  · obtain ⟨t, ht, rfl, rfl⟩ := isM12Pair_iff.1 hm
    refine respAt_of_mixed hJ (Or.inr hm) fun f₁ f₂ h₁ h₂ ubar hu => ?_
    simp only [show ¬ 0 < (conj (up₂ t)).im by simp only [Complex.conj_im, up₂_im]; linarith [him t ht],
      ↓reduceIte] at hu
    exact (keyM t ht f₁ f₂ h₁ h₂ ubar hu).2
  · obtain ⟨t, ht, rfl, h2⟩ := isM12Pair_iff.1 he'
    have h2' : z₂ = up₂ t := by simpa using congrArg conj h2
    subst h2'
    refine respAt_of_equal hJ (Or.inl he') fun f₁ f₂ h₁ h₂ => ?_
    exact lines_mono (lines_of_norm hr hK0 (keyE t ht).1 (hF f₁ h₁) (hF f₂ h₂)) hErrE1 hErrE2
  · obtain ⟨t, ht, h1, rfl⟩ := isM12Pair_iff.1 he'
    have h1' : z₁ = conj (up₁ t) := by simpa using congrArg conj h1
    subst h1'
    refine respAt_of_equal hJ (Or.inr he') fun f₁ f₂ h₁ h₂ => ?_
    exact lines_mono (lines_of_norm hr hK0 (keyE t ht).2 (hF f₁ h₁) (hF f₂ h₂)) hErrE1 hErrE2

end QD.PResponse
