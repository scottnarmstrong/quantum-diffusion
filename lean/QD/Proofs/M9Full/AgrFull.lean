module

public import QD.Proofs.M9Full.OrdAt
public import QD.Lib.GridDiameter
public import QD.Proofs.M9Full.Forms

/-!
# Lemma 14.20: the band data and the agreement of the comparison forms

`band_pair`: the band data of `PolyinverseClaim` (`band_consts`) on the full cube and on every inward subcube at
`z₀ = E + iJ^{-10}`. `agr_full`: near every site `x`, the comparison matrix `𝒞` and the form `𝒰` of the pair `(z₀, z̄₀)` on
the full cube agree with those on the inward subcube `Λₓ` (`agrC_site`, `agrU_consts`; Lemma 6.17 within `R_b`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- The first summand of a sum of three nonnegative terms. -/
lemma first_of_sum {a b c η : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ η) : a ≤ η := by linarith

/-- **The band data at `z₀`** on the full cube and on every inward subcube. -/
theorem band_pair {M : ℕ} (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m : ℕ} {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {mdeg : ℕ}
    {J A E γ₄ N₀ Nb εa εc β₀ c₁ Cb εb : ℝ} (hJ2 : 2 ≤ J) (hEA : |E| ≤ A) (hA : A < 2)
    (hE : E ^ 2 ≤ 4) (hκ : J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) (hn1 : 1 ≤ (n : ℝ)) (hNb : N₀ ≤ Nb)
    (hεc : εc ≤ εa / 40) (hm1 : 1 ≤ mdeg)
    (hBand : ∀ {M : ℕ}, 1 ≤ M → ∀ (c : Cond), (∀ x j, 0 ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (Λ : Finset (Fin 3 → ℤ)) (s τ E : ℝ), 0 ≤ s → s < 1 → 1 - s = τ → E ^ 2 ≤ 4 →
      ∀ (m : ℕ) (r tl Gb : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 1 ≤ m → 0 ≤ tl → ‖G‖ ≤ Gb →
        BlockTailsAtMost r tl G →
        τ * ‖twoRes G Gᴴ - walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 / 12 →
        2 * (τ * (Gb * tl)) ≤ εb → CubeBand c Λ τ (β₀ : ℂ) m r 2 6 Cb c₁ tl Gb G)
    (hεb : 2 * (tauOf J * (J ^ (10 : ℝ) * (n : ℝ) ^ (-N₀))) ≤ εb)
    (H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (g₁ : cube a₀ n → ℂ)
    (Hs : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (g' : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hG₁ : matOpNorm (shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁) ≤ J ^ (10 : ℝ))
    (hG₂ : ∀ x : cube a₀ n, matOpNorm (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m))
        (1 - J ^ (-2 : ℝ)) ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) ≤ J ^ (10 : ℝ))
    (h8 : BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-N₀))
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁))
    (htl : ∀ x : cube a₀ n, BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-Nb))
      (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)))
    (h4 : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) ≤ εa)
    (hXs : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))ᴴ -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I))
        (conj (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I)))) ≤ 3 * εc)
    (ha5 : tauOf J * (J ^ (-5 : ℝ) + 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ εa / 4)
    (hεa : εa ≤ 1 / 96) :
    CubeBand c (cube a₀ n) (tauOf J) (β₀ : ℂ) mdeg (J ^ (1 + γ₄ / 5)) 2 6 Cb c₁ ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ))
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) ∧
    ∀ x : cube a₀ n, CubeBand c (inwardSubcube a₀ n x.1 m) (tauOf J) (β₀ : ℂ) mdeg (J ^ (1 + γ₄ / 5)) 2 6 Cb c₁
      ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ))
      (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (g' x)) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτs : 1 - timeOf J = tauOf J := one_sub_timeOf J
  have hs0 : 0 ≤ timeOf J := by
    have : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    linarith
  have hs1 : timeOf J < 1 := by linarith
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have ht : (1 : ℝ) - J ^ (-2 : ℝ) = timeOf J := rfl
  simp only [upper_eq, ht] at hG₁ hG₂ htl hXs
  simp only [QD.Lib.Moment.matOpNorm_eq_norm] at hG₁ hG₂ h4 hXs
  have hks := fun Λ' : Finset (Fin 3 → ℤ) => kernel_shift_le (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ') hc hdeg)
    hs0 hs1 hEA hA hη0 hη1 hκ
  rw [hτs] at hks
  have hsm : εa + tauOf J * (32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ 1 / 12 := by
    have : 0 ≤ tauOf J * J ^ (-5 : ℝ) := by positivity
    rw [mul_add] at ha5; linarith
  have hεc0 : 3 * εc ≤ εa := by
    have := (mul_nonneg hτ0.le (norm_nonneg _)).trans h4; linarith
  have hN : (n : ℝ) ^ (-Nb) ≤ (n : ℝ) ^ (-N₀) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hn0 : 0 ≤ (n : ℝ) ^ (-N₀) := Real.rpow_nonneg (by linarith) _
  refine ⟨hBand hM c hc hdeg (cube a₀ n) (timeOf J) (tauOf J) E hs0 hs1 hτs hE mdeg (J ^ (1 + γ₄ / 5))
    ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ)) _ hm1 hn0 hG₁ h8 ((chain2 hτ0.le h4 (hks _).1).trans (by linarith)) hεb,
    fun x => hBand hM c hc hdeg (inwardSubcube a₀ n x.1 m) (timeOf J) (tauOf J) E hs0 hs1 hτs
    hE mdeg (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ)) _ hm1 hn0 (hG₂ x)
    (QD.Lib.BlockTails.blockTails_mono (htl x) le_rfl hN)
    ((chain2 hτ0.le (hXs x) (hks _).1).trans (by linarith)) hεb⟩

/-- **The agreement of `𝒞` and `𝒰` at `z₀`** between the full cube and the inward subcubes, near every site. -/
theorem agr_full {M : ℕ} (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m Ls Lu mdeg : ℕ} (hk : m ≤ n) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J E γ₄ N₀ CN N' εa εc β₁ c₁ Cb β₂ c₂ Cu εu v₀ Rb : ℝ} (hJ2 : 2 ≤ J) (hv₀ : 0 < v₀)
    (hm₀ : v₀ ≤ (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩).im) (hεa : εa ≤ v₀ / 16) (hεc : εc ≤ εa / 40) (hεc0 : 0 ≤ εc)
    (hm1 : 1 ≤ mdeg) (hCb : 0 < Cb) (hc₁ : 0 < c₁) (hCN : 0 ≤ CN) (hn1 : 1 ≤ (n : ℝ))
    (ht1 : tauOf J * (J ^ (10 : ℝ) * (n : ℝ) ^ (-N₀)) ≤ 1)
    (𝒢 : Finpartition (cube a₀ n)) (h𝒢 : IsGridOfLevel (ellOf J) (cube a₀ n) 𝒢)
    (𝒢s : ∀ x : Fin 3 → ℤ, Finpartition (inwardSubcube a₀ n x m))
    (h𝒢s : ∀ x ∈ cube a₀ n, IsGridOfLevel (ellOf J) _ (𝒢s x))
    (hpart : ∀ x ∈ cube a₀ n, ∀ y ∈ cube a₀ n, (supDist y x : ℝ) + 6 * ellOf J + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ) →
      (𝒢s x).part y = 𝒢.part y)
    (hAgU : ∀ {Λ Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) (x : Fin 3 → ℤ) (c : Cond) (τ : ℝ) (m L : ℕ) (ρ d ηg δ Rb P : ℝ)
        (𝒢 : Finpartition Λ) (𝒢₂ : Finpartition Λ₂) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g : Λ → ℂ) (g₂ : Λ₂ → ℂ),
        ‖cplx (walkMatrix c Λ)‖ ≤ 1 → ‖cplx (walkMatrix c Λ₂)‖ ≤ 1 → 0 < τ → 1 ≤ m → 0 ≤ d → 0 ≤ ηg →
        ‖resK (cplx (walkMatrix c Λ)) τ - resL (cplx (walkMatrix c Λ)) τ L‖ ≤ δ →
        ‖resK (cplx (walkMatrix c Λ₂)) τ - resL (cplx (walkMatrix c Λ₂)) τ L‖ ≤ δ → δ ≤ εu → δ ≤ 1 →
        (M3.gridDiameter 𝒢 : ℝ) ≤ d → (M3.gridDiameter 𝒢₂ : ℝ) ≤ d →
        ‖pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w)) - 1‖ ≤ 1 / 8 →
        ‖pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)) - 1‖ ≤ 1 / 8 →
        ρ + (2 * d + ((2 * m + 1) * (L + 2 * d) + L)) + L + d + 1 ≤ Rb →
        (∀ w ∈ Λ, (supDist w x : ℝ) ≤ Rb → w ∈ Λ₂) →
        (∀ y : Λ, (supDist y.1 x : ℝ) ≤ Rb → 𝒢₂.part y.1 = 𝒢.part y.1) →
        (∀ y : Λ, ∀ hy : y.1 ∈ Λ₂, (supDist y.1 x : ℝ) ≤ Rb → ‖g y - g₂ ⟨y.1, hy⟩‖ ≤ ηg) →
        pairErr s z₁ z₂ m₁ m₂ ηg ≤ P →
        Agr h x ρ (P * 4 + ((P * 4 * ((2 + Cu * 2) * 2) + 4 * (β₂ * (m * ((1 + β₂ * 3 ^ 2) ^ m *
            (2 * m * β₂ * 3 ^ 2 + 1) * (2 * (P * 4)))) * 2)) * 4 + 4 * (2 + Cu * 2) * 2 * (P * 4)) +
            2 * (4 * (Cu * (δ + Real.exp (-(c₂ * m))) + (2 + Cu * 2) * δ) * 4))
          (formU (walkMatrix c Λ) τ (pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w))))
          (formU (walkMatrix c Λ₂) τ
            (pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)))))
    (H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (g₁ : cube a₀ n → ℂ)
    (Hs : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (g' : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hB₁ : CubeBand c (cube a₀ n) (tauOf J) (β₁ : ℂ) mdeg (J ^ (1 + γ₄ / 5)) 2 6 Cb c₁ ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ))
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁))
    (hB₂ : ∀ x : cube a₀ n, CubeBand c (inwardSubcube a₀ n x.1 m) (tauOf J) (β₁ : ℂ) mdeg (J ^ (1 + γ₄ / 5)) 2 6 Cb c₁
      ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ))
      (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (g' x)))
    (hagr : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ Ls →
      ‖g' x y - g₁ ⟨y.1, inwardSubcube_subset x.1 hk y.2⟩‖ +
        matOpNorm (siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n) *
          (shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁ -
          extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)))) +
        matOpNorm ((shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁ -
          extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (1 - J ^ (-2 : ℝ))
            ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))) *
          siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n)) ≤ CN * (n : ℝ) ^ (-N'))
    (h6 : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g₁ (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) ≤ εa)
    (hrms : ∀ x : cube a₀ n, ∀ Q ∈ (𝒢s x.1).parts,
      rmsDeviation Q (g' x) (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I)) ≤ 3 * εc)
    (hRb1 : 2 * J ^ (1.05 : ℝ) + (3 * ellOf J : ℕ) + ((2 * mdeg + 1) * (J ^ (1 + γ₄ / 5) + 1) + J ^ (1 + γ₄ / 5)) + 1 ≤ Rb)
    (hRb2 : 2 * J ^ (1.05 : ℝ) + (2 * ((3 * ellOf J : ℕ) : ℝ) + ((2 * mdeg + 1) * (Lu + 2 * ((3 * ellOf J : ℕ) : ℝ)) +
      Lu)) + Lu + ((3 * ellOf J : ℕ) : ℝ) + 1 ≤ Rb)
    (hRbL : Rb ≤ Ls) (hRbm : Rb + 6 * ellOf J + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (hδ1 : tauOf J * ((1 / (1 + tauOf J)) ^ Lu / tauOf J) ≤ εu) (hδ2 : tauOf J * ((1 / (1 + tauOf J)) ^ Lu / tauOf J) ≤ 1)
    (hηC : ((CN * (n : ℝ) ^ (-N') / v₀) * (1 + (6 + Cb * 3) * 3) +
        2 * (‖(β₁ : ℂ)‖ * (mdeg * ((1 + ‖(β₁ : ℂ)‖ * 7 ^ 2) ^ mdeg * (2 * mdeg * ‖(β₁ : ℂ)‖ * 7 ^ 2 + 1) *
          (1 * (((cube a₀ n).card * (CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')))) * 2)))) * 3 +
          (6 + Cb * (2 * 1 + 1)) * (1 * ((cube a₀ n).card * (CN * (n : ℝ) ^ (-N') *
            (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N'))))))) * 2 +
        2 * (1 + (6 + Cb * 3) * 3) * (CN * (n : ℝ) ^ (-N') / v₀) +
        8 * (Cb * (2 * (tauOf J * (J ^ (10 : ℝ) * (n : ℝ) ^ (-N₀))) + Real.exp (-(c₁ * mdeg))) * 3 +
          6 * (tauOf J * (J ^ (10 : ℝ) * (n : ℝ) ^ (-N₀)))) ≤ J ^ (-1 : ℝ))
    (hηU : (CN * (n : ℝ) ^ (-N') / v₀) * 4 + (((CN * (n : ℝ) ^ (-N') / v₀) * 4 * ((2 + Cu * 2) * 2) +
        4 * (β₂ * (mdeg * ((1 + β₂ * 3 ^ 2) ^ mdeg * (2 * mdeg * β₂ * 3 ^ 2 + 1) *
          (2 * ((CN * (n : ℝ) ^ (-N') / v₀) * 4)))) * 2)) * 4 +
          4 * (2 + Cu * 2) * 2 * ((CN * (n : ℝ) ^ (-N') / v₀) * 4)) +
        2 * (4 * (Cu * (tauOf J * ((1 / (1 + tauOf J)) ^ Lu / tauOf J) + Real.exp (-(c₂ * mdeg))) +
          (2 + Cu * 2) * (tauOf J * ((1 / (1 + tauOf J)) ^ Lu / tauOf J))) * 4) ≤ J ^ (-1 : ℝ)) :
    let z₀ : ℂ := ⟨E, J ^ (-10 : ℝ)⟩
    let T' := pairT (cellAverage 𝒢) (timeOf J) z₀ (conj z₀) (scStieltjes z₀) (conj (scStieltjes z₀)) g₁
      (fun w => conj (g₁ w))
    let T₂ := fun x : cube a₀ n => pairT (cellAverage (𝒢s x.1)) (timeOf J) z₀ (conj z₀) (scStieltjes z₀)
      (conj (scStieltjes z₀)) (g' x) (fun w => conj (g' x w))
    ∀ x : cube a₀ n,
      Agr (inwardSubcube_subset x.1 hk) x.1 (2 * J ^ (1.05 : ℝ)) (J ^ (-1 : ℝ))
        (comparisonC T' (transfer (walkMatrix c (cube a₀ n)) (tauOf J)
          (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) z₀ g₁)
            (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) z₀ g₁)ᴴ)))
        (comparisonC (T₂ x) (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
          (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) z₀ (g' x))
            (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) z₀ (g' x))ᴴ))) ∧
      Agr (inwardSubcube_subset x.1 hk) x.1 (2 * J ^ (1.05 : ℝ)) (J ^ (-1 : ℝ))
        (formU (walkMatrix c (cube a₀ n)) (tauOf J) T') (formU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J) (T₂ x)) := by
  intro z₀ T' T₂ x
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs1 : timeOf J < 1 := by have := one_sub_timeOf J; linarith
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have ht : (1 : ℝ) - J ^ (-2 : ℝ) = timeOf J := rfl
  simp only [upper_eq, ht] at hagr hrms
  simp only [QD.Lib.Moment.matOpNorm_eq_norm] at hagr
  have hz : 0 ≤ z₀.im := hη0.le
  have hm0 : 0 < (scStieltjes z₀).im := lt_of_lt_of_le hv₀ hm₀
  have hη : 0 ≤ CN * (n : ℝ) ^ (-N') := mul_nonneg hCN (Real.rpow_nonneg (by linarith) _)
  -- the pair matrices
  have hT1 : ‖T' - 1‖ ≤ 1 / 8 := (norm_pairT_conj_sub_one_le 𝒢 hs1 hz hm0 g₁ (by linarith) h6).trans (by
    rw [div_le_iff₀ hm0]; linarith)
  have hT2 : ‖T₂ x - 1‖ ≤ 1 / 8 := (norm_pairT_conj_sub_one_le (𝒢s x.1) hs1 hz hm0 (g' x) (by linarith)
    (hrms x)).trans (by rw [div_le_iff₀ hm0]; linarith)
  have hTn : ‖T'‖ ≤ 2 := (norm_le_of_sub_one (hT1.trans (by norm_num))).trans (by norm_num)
  have hT₂n : ‖T₂ x‖ ≤ 2 := (norm_le_of_sub_one (hT2.trans (by norm_num))).trans (by norm_num)
  have hP : pairErr (timeOf J) z₀ (conj z₀) (scStieltjes z₀) (conj (scStieltjes z₀)) (CN * (n : ℝ) ^ (-N')) ≤
      CN * (n : ℝ) ^ (-N') / v₀ :=
    (pairErr_le hs1 hz hm0 hη).trans (div_le_div_of_nonneg_left hη hv₀ hm₀)
  -- the geometry near `x`
  have hd₁ : (M3.gridDiameter 𝒢 : ℝ) ≤ ((3 * ellOf J : ℕ) : ℝ) := by exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢
  have hd₂ : (M3.gridDiameter (𝒢s x.1) : ℝ) ≤ ((3 * ellOf J : ℕ) : ℝ) := by
    exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le (h𝒢s x.1 x.2)
  have hin : ∀ w ∈ cube a₀ n, (supDist w x.1 : ℝ) ≤ Rb → w ∈ inwardSubcube a₀ n x.1 m := fun w hw hwR =>
    mem_inwardSubcube_of_near hw (by
      have : (supDist w x.1 : ℝ) + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ 6 * ellOf J := by positivity
        linarith
      exact_mod_cast this)
  have hpt : ∀ y : cube a₀ n, (supDist y.1 x.1 : ℝ) ≤ Rb → (𝒢s x.1).part y.1 = 𝒢.part y.1 := fun y hy =>
    hpart x.1 x.2 y.1 y.2 (by linarith)
  have hgs : ∀ y : cube a₀ n, ∀ hy : y.1 ∈ inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ Rb →
      ‖g₁ y - g' x ⟨y.1, hy⟩‖ ≤ CN * (n : ℝ) ^ (-N') := fun y hy hyR => by
    rw [norm_sub_rev]
    exact first_of_sum (norm_nonneg _) (norm_nonneg _) (hagr x ⟨y.1, hy⟩ (hyR.trans hRbL))
  have hrow : ∀ w : cube a₀ n, (supDist w.1 x.1 : ℝ) ≤ Rb →
      ‖siteProj M w * (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) z₀ g₁ -
        extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) z₀ (g' x)))‖ ≤
      CN * (n : ℝ) ^ (-N') := fun w hwR =>
    (parts_of_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (hagr x ⟨w.1, hin w.1 w.2 hwR⟩ (hwR.trans hRbL))).1
  have hS2 : ∀ Λ' : Finset (Fin 3 → ℤ), ‖1 - cplx (walkMatrix c Λ')‖ ≤ 2 := one_sub_walk_le hc hdeg
  have hSn : ∀ Λ' : Finset (Fin 3 → ℤ), ‖cplx (walkMatrix c Λ')‖ ≤ 1 := fun Λ' =>
    QD.Lib.Moment.norm_cplx_walkMatrix_le hc hdeg
  refine ⟨?_, ?_⟩
  · have h := agrC_site hM (inwardSubcube_subset x.1 hk) c (tauOf J) hτ0 hτ1 (β₁ : ℂ) mdeg
      (Real.rpow_nonneg hJ0.le _) hCb.le hc₁.le (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hJ0.le _) hη hη ht1
      hS2 hB₁ (hB₂ x) x.1 hRb1 hin hrow 𝒢 (𝒢s x.1) hd₁ hd₂ (timeOf J) z₀ (conj z₀) (scStieltjes z₀)
      (conj (scStieltjes z₀)) g₁ (g' x) hpt hgs hTn hT₂n hP
    unfold Agr at h ⊢
    exact h.trans hηC
  · have hres := fun Λ' : Finset (Fin 3 → ℤ) => (QD.Lib.M9FullCore.resK_facts (hSn Λ') hτ0 Lu).2.2
    have h := hAgU (inwardSubcube_subset x.1 hk) x.1 c (tauOf J) mdeg Lu (2 * J ^ (1.05 : ℝ)) ((3 * ellOf J : ℕ) : ℝ)
      (CN * (n : ℝ) ^ (-N')) _ Rb _ 𝒢 (𝒢s x.1) (timeOf J) z₀ (conj z₀) (scStieltjes z₀) (conj (scStieltjes z₀)) g₁ (g' x)
      (hSn _) (hSn _) hτ0 hm1 (Nat.cast_nonneg _) hη (hres _) (hres _) hδ1 hδ2 hd₁ hd₂ hT1 hT2 hRb2 hin hpt hgs hP
    unfold Agr at h ⊢
    exact h.trans hηU

end QD.M9Full
