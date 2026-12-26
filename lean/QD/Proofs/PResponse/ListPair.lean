module

public import QD.Proofs.PResponse.TripleEqual
public import QD.Proofs.PResponse.MixedPair
public import QD.Proofs.PResponse.Triples
public import QD.Lib.MomentKernel
public import QD.Lib.Cplx
public import QD.Lib.M8TailShared

/-!
# Proposition 17.1: (17.4) for `𝒴` on the prescribed list (Steps 2-4)

proof of Proposition 17.1: "Given one prescribed list of pairs of either sign type of polynomial size in `r`,
the event can be chosen to give (17.4) also for `𝒴` on that list." `respAt_list`: if every triple of a pair of the list
lies in `𝒯` and the clauses of Lemma 16.5, Lemma 17.3, (G5) and Proposition 16.3 hold there, then for every choice `gU` of
upper solutions at `s_J` and every pair of the list, `1 - τX_{s_J}S` is invertible and `Resp υ 𝒴` holds. Opposite signs:
`mixed_pair`; the reversed order transposes `X_{s_J}` and `𝒴` (`QD.Lib.ContinuationReverse`); equal signs: `equal_cont`,
two lower parameters by adjunction.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The zero test. -/
lemma test_zero {K : ℝ} (hK : 0 ≤ K) : IsTestFunctionWithin K (0 : EuclideanSpace ℝ (Fin 3) → ℂ) :=
  ⟨contDiff_const, by simp, fun k _ x => by simp [hK]⟩

/-- **A mixed pair of the list** (proof of Proposition 17.1), upper parameter first. -/
theorem list_mixed {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J r ν E : ℝ}
    (hJ : 0 < J) (hr : 0 < r) (hv : 0 < vStarReal E) (hv1 : vStarReal E ≤ 1)
    {Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₁ g₂ : Λ → ℂ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ δ ε₁ ε₂ d γ F Err : ℝ} {t : ℝ × ℝ × ℝ} (ht : IsM12Pair J r ν E (up₁ t) (conj (up₂ t)))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hd1 : d ≤ 1 / 4) :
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
    let R := 3 / 2 * J ^ ν / vs
    let Test : (EuclideanSpace ℝ (Fin 3) → ℂ) → Prop := IsTestFunctionWithin (J ^ ν)
    let z₁ := up₁ t
    let z₂ := conj (up₂ t)
    let X := twoRes (shiftedResolvent Hs S s z₁ g₁) (shiftedResolvent Hs S s (conj z₂) g₂)ᴴ
    let v : Λ → ℂ := fun x => (g₁ x - conj (g₂ x)) / (2 * Complex.I)
    let Δ : ℂ := (z₁ - z₂) / (2 * Complex.I)
    let T' := transformT 𝒬 τ Δ (vs : ℂ) v
    let 𝒞' := comparisonC T' (transfer S τ X)
    e ≤ J ^ (-ν) / 4 → J ^ (-ν) ≤ 1 →
    ENNReal.ofReal (matOpNorm (T - 1) + ⨆ x : Λ, ‖transposeSum T x - 1‖) +
      relNorm (energyForm S τ 0) (formRemainder S τ (symPart 𝒞)) ≤ ENNReal.ofReal δ →
    relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ε₂ →
    IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
    matOpNorm (T' - T) + (⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖) ≤ d →
    relNorm (energyForm S τ 0) (𝒞' - alphaTau τ Δ (vs : ℂ) • Matrix.diagonal (transposeSum T') - 𝒞) ≤
      ENNReal.ofReal ε₁ →
    (∀ (ζ : ℂ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R → Test f₁ → Test f₂ →
      (∃ u : Λ → ℂ, IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u) ∧
      ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ), IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u →
        IsDecayingSolution A ρ ζ f₁ ubar →
        scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ γ ∧
        ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 -
          (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ) →
    (∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, Test f → scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ F) →
    F * (β * F + γ) + γ ≤ Err → 2 * (β * F + γ) ≤ Err →
    IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧
    ∀ f₁ f₂, Test f₁ → Test f₂ →
    ∀ ubar, IsDecayingSolution A ρ (((r ^ 2 : ℝ) : ℂ) * Δ / (vs : ℂ)) f₁ ubar →
      Lines r f₁ f₂ (continuation S τ X) ((ρ : ℂ) * ∫ y, f₂ y * ubar y)
        (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) Err Err ∧
      Lines r f₁ f₂ (continuation S τ X)ᵀ ((ρ : ℂ) * ∫ y, f₂ y * ubar y)
        (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) Err Err := by
  intro S τ s vs G 𝒬 υ T 𝒞 e β R Test z₁ z₂ X v Δ T' 𝒞' he ha1 hM11 hCC hN hd hC' hPH hF hErrP hErrV
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  obtain ⟨-, -, -, hζre, hζn, -⟩ := pair_params hr hJ ht hτ hv hv1
  have hd0 : 0 ≤ d := le_trans (add_nonneg (by unfold matOpNorm; exact norm_nonneg _)
    (Real.iSup_nonneg fun _ => norm_nonneg _)) hd
  have ha : 0 < J ^ (-ν) := Real.rpow_pos_of_pos hJ _
  have he0 : 0 ≤ e := by
    have : 0 ≤ 9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * vs ^ 2) := by positivity
    have : 0 ≤ 3 / 2 * J ^ ν / vs * d := by positivity
    simp only [e]
    linarith
  have hβ : 0 ≤ β := by positivity
  have h0 : Test 0 := test_zero (Real.rpow_nonneg hJ.le ν)
  obtain ⟨⟨u₀, hu₀⟩, -⟩ := hPH _ 0 0 hζre hζn h0 h0
  refine ⟨(mixed_pair hc hdeg hJ hr ht hv hv1 hδ0 hδ hε₁ hε₂ hd1 he ha1 hM11 hCC hN hd hC' 0 u₀ hu₀).1, ?_⟩
  intro f₁ f₂ h₁ h₂ ubar hu
  obtain ⟨⟨u, hcube⟩, hbd⟩ := hPH _ f₁ f₂ hζre hζn h₁ h₂
  obtain ⟨hhom, havg⟩ := hbd u ubar hcube hu
  obtain ⟨-, hv1', hv2'⟩ := mixed_pair hc hdeg hJ hr ht hv hv1 hδ0 hδ hε₁ hε₂ hd1 he ha1 hM11 hCC hN hd hC' f₁ u hcube
  obtain ⟨hY, hYT⟩ := lines_of_vec hr hβ hv1' hv2' hhom havg (hF f₁ h₁) (hF f₂ h₂)
  exact ⟨lines_mono hY hErrP hErrV, lines_mono hYT hErrP hErrV⟩

/-- **(17.4) for `𝒴` on the prescribed list** (Proposition 17.1, proof of Proposition 17.1). -/
theorem respAt_list {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J r ν E : ℝ}
    (hJ : 0 < J) (hr : 0 < r) (hv : 0 < vStarReal E) (hv1 : vStarReal E ≤ 1)
    {Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ δ ε₁ ε₂ d γ F b₅ k Err : ℝ} (𝒯 : Finset (ℝ × ℝ × ℝ)) (L : Finset (ℂ × ℂ))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hd1 : d ≤ 1 / 4) :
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
    (∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, Test f → scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ F) →
    (∀ zz ∈ L, ∀ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      (zz = (up₁ t, conj (up₂ t)) ∨ zz = (conj (up₂ t), up₁ t) ∨ zz = (up₁ t, up₂ t) ∨
        zz = (conj (up₁ t), conj (up₂ t))) → t ∈ 𝒯) →
    (∀ zz ∈ L, (IsM12Pair J r ν E zz.1 zz.2 ∨ IsM12Pair J r ν E zz.2 zz.1) ∨
      (IsM12Pair J r ν E zz.1 (conj zz.2) ∨ IsM12Pair J r ν E (conj zz.1) zz.2)) →
    F * (β * F + γ) + γ ≤ Err → 2 * (β * F + γ) ≤ Err →
    r ^ (-2 : ℤ) * τ⁻¹ * F * F ≤ Err → 2 * (r ^ (-2 : ℤ) * τ⁻¹ * F) ≤ Err →
    ∀ gU : ℂ → Λ → ℂ, (∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S s z (gU z)) →
      let Gs : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z =>
        if 0 < z.im then shiftedResolvent Hs S s z (gU z)
        else (shiftedResolvent Hs S s (conj z) (gU (conj z)))ᴴ
      ∀ zz ∈ L,
        let Xs := twoRes (Gs zz.1) (Gs zz.2)
        IsUnit (1 - (τ : ℂ) • (Xs * cplx S)) ∧
        RespAt J r ν E A ρ Err υ ((1 - (τ : ℂ) • (Xs * cplx S))⁻¹ * Xs) zz.1 zz.2 := by
  intro S τ s vs G 𝒬 υ T 𝒞 e β R Test he ha1 hM11 hCC hM12 hPH hG5 hk hF hLT hLp hErrP hErrV hErrE1 hErrE2 gU hgU
    Gs zz hzz Xs
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ _
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg
  have hST := QD.Lib.M8TailShared.walk_symm (Λ := Λ) c
  have him : ∀ t, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) → 0 < t.2.2 := fun t ht => by
    have := (im_pos_of_pair hJ ht).1
    simpa using this
  have hK0 : (0 : ℝ) ≤ τ⁻¹ := inv_nonneg.2 hτ.le
  -- the mixed core at a triple of `𝒯`
  have core : ∀ t ∈ 𝒯, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      let X := twoRes (shiftedResolvent Hs S s (up₁ t) (gU (up₁ t)))
        (shiftedResolvent Hs S s (conj (conj (up₂ t))) (gU (conj (conj (up₂ t)))))ᴴ
      IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧
      ∀ f₁ f₂, Test f₁ → Test f₂ →
      ∀ ubar, IsDecayingSolution A ρ (((r ^ 2 : ℝ) : ℂ) * ((up₁ t - conj (up₂ t)) / (2 * Complex.I)) / (vs : ℂ))
        f₁ ubar →
        Lines r f₁ f₂ (continuation S τ X) ((ρ : ℂ) * ∫ y, f₂ y * ubar y)
          (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) Err Err ∧
        Lines r f₁ f₂ (continuation S τ X)ᵀ ((ρ : ℂ) * ∫ y, f₂ y * ubar y)
          (fun x => (υ x : ℂ) * sampleScaled r ubar x.1) Err Err := by
    intro t htT ht
    have p1 : 0 < (up₁ t).im := by simpa using him t ht
    have p2 : 0 < (conj (conj (up₂ t))).im := by simpa using him t ht
    obtain ⟨hN, hd, hC'⟩ := hM12 t htT _ _ (hgU _ p1) (hgU _ p2)
    exact list_mixed hc hdeg hJ hr hv hv1 ht hδ0 hδ hε₁ hε₂ hd1 he ha1 hM11 hCC hN hd hC' hPH hF hErrP hErrV
  -- the equal core at a triple of `𝒯`
  have coreE : ∀ t ∈ 𝒯, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
      let X := twoRes (shiftedResolvent Hs S s (up₁ t) (gU (up₁ t))) (shiftedResolvent Hs S s (up₂ t) (gU (up₂ t)))
      (IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧ matOpNorm (continuation S τ X) ≤ τ⁻¹) ∧
      (IsUnit (1 - (τ : ℂ) • (Xᴴ * cplx S)) ∧ matOpNorm (continuation S τ Xᴴ) ≤ τ⁻¹) := by
    intro t htT ht
    have hU : ∀ z ∈ [up₁ t, up₂ t], IsUpperSolution Hs S s z (gU z) := fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> exact hgU _ (by simpa using him t ht)
    obtain ⟨K, hK5, hKn⟩ := hG5 t htT gU hU
    have hG5' : sameSignError τ t.2.2 (twoRes (shiftedResolvent Hs S s (up₁ t) (gU (up₁ t)))
        (shiftedResolvent Hs S s (up₂ t) (gU (up₂ t))))ᴴ Kᴴ ≤ b₅ := by rwa [sameSignError_conjTranspose]
    have hKn' : ‖Kᴴ‖ ≤ k := by rwa [norm_conjTranspose_eq]
    exact ⟨equal_cont hS hτ (him t ht).le hK5 hKn hk, equal_cont hS hτ (him t ht).le hG5' hKn' hk⟩
  obtain ⟨z₁, z₂⟩ := zz
  rcases hLp _ hzz with (hm | hm) | (he' | he')
  · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 hm
    simp only at h1 h2 hm
    have htT := hLT _ hzz t ht (Or.inl (by rw [h1, h2]))
    subst h1 h2
    have p1 : 0 < (up₁ t).im := by simpa using him t ht
    have p2 : ¬ 0 < (conj (up₂ t)).im := by simp only [Complex.conj_im, up₂_im]; linarith [him t ht]
    obtain ⟨hU, hl⟩ := core t htT ht
    have hXs : Xs = twoRes (shiftedResolvent Hs S s (up₁ t) (gU (up₁ t)))
        (shiftedResolvent Hs S s (conj (conj (up₂ t))) (gU (conj (conj (up₂ t)))))ᴴ := by
      simp only [Xs, Gs, p1, p2, ↓reduceIte]
    rw [hXs]
    refine ⟨hU, respAt_of_mixed hJ (Or.inl hm) fun f₁ f₂ h₁ h₂ ubar hu => ?_⟩
    simp only [p1, ↓reduceIte] at hu
    exact (hl f₁ f₂ h₁ h₂ ubar hu).1
  · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 hm
    simp only at h1 h2 hm
    have htT := hLT _ hzz t ht (Or.inr (Or.inl (by rw [h1, h2])))
    subst h1 h2
    have p1 : 0 < (up₁ t).im := by simpa using him t ht
    have p2 : ¬ 0 < (conj (up₂ t)).im := by simp only [Complex.conj_im, up₂_im]; linarith [him t ht]
    obtain ⟨hU, hl⟩ := core t htT ht
    have hXs : Xs = (twoRes (shiftedResolvent Hs S s (up₁ t) (gU (up₁ t)))
        (shiftedResolvent Hs S s (conj (conj (up₂ t))) (gU (conj (conj (up₂ t)))))ᴴ)ᵀ := by
      simp only [Xs, Gs, p1, p2, ↓reduceIte]
      rw [QD.Lib.ResidualBox.transpose_twoRes]
    rw [hXs]
    have hU' := QD.Lib.ContinuationReverse.isUnit_one_sub_transpose hST hU
    refine ⟨hU', ?_⟩
    change RespAt J r ν E A ρ Err υ (continuation S τ _) _ _
    rw [QD.Lib.ContinuationReverse.continuation_transpose hST hU]
    refine respAt_of_mixed hJ (Or.inr hm) fun f₁ f₂ h₁ h₂ ubar hu => ?_
    simp only [p2, ↓reduceIte] at hu
    exact (hl f₁ f₂ h₁ h₂ ubar hu).2
  · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 he'
    simp only at h1 h2 he'
    have h2' : z₂ = up₂ t := by simpa using congrArg conj h2
    subst h1 h2'
    have htT := hLT _ hzz t ht (Or.inr (Or.inr (Or.inl rfl)))
    have p1 : 0 < (up₁ t).im := by simpa using him t ht
    have p2 : 0 < (up₂ t).im := by simpa using him t ht
    obtain ⟨⟨hU, hn⟩, -⟩ := coreE t htT ht
    have hXs : Xs = twoRes (shiftedResolvent Hs S s (up₁ t) (gU (up₁ t)))
        (shiftedResolvent Hs S s (up₂ t) (gU (up₂ t))) := by
      simp only [Xs, Gs, p1, p2, ↓reduceIte]
    rw [hXs]
    exact ⟨hU, respAt_of_equal hJ (Or.inl he') fun f₁ f₂ h₁ h₂ =>
      lines_mono (lines_of_norm hr hK0 hn (hF f₁ h₁) (hF f₂ h₂)) hErrE1 hErrE2⟩
  · obtain ⟨t, ht, h1, h2⟩ := isM12Pair_iff.1 he'
    simp only at h1 h2 he'
    have h1' : z₁ = conj (up₁ t) := by simpa using congrArg conj h1
    subst h1' h2
    have htT := hLT _ hzz t ht (Or.inr (Or.inr (Or.inr rfl)))
    have p1 : ¬ 0 < (conj (up₁ t)).im := by simp only [Complex.conj_im, up₁_im]; linarith [him t ht]
    have p2 : ¬ 0 < (conj (up₂ t)).im := by simp only [Complex.conj_im, up₂_im]; linarith [him t ht]
    obtain ⟨-, hU, hn⟩ := coreE t htT ht
    have hXs : Xs = (twoRes (shiftedResolvent Hs S s (up₁ t) (gU (up₁ t)))
        (shiftedResolvent Hs S s (up₂ t) (gU (up₂ t))))ᴴ := by
      simp only [Xs, Gs, p1, p2, ↓reduceIte, Complex.conj_conj]
      exact QD.Lib.OppositeSigns.twoRes_conjTranspose_conjTranspose _ _
    rw [hXs]
    exact ⟨hU, respAt_of_equal hJ (Or.inr he') fun f₁ f₂ h₁ h₂ =>
      lines_mono (lines_of_norm hr hK0 hn (hF f₁ h₁) (hF f₂ h₂)) hErrE1 hErrE2⟩

end QD.PResponse
