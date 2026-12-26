module

public import QD.Lib.M9FullCore.AgrPair
public import QD.Lib.M9FullCore.RefBand
public import QD.Lib.M9FullCore.Old
public import QD.Proofs.M9Full.Ord

/-!
# Lemma 14.20: the band data and the agreement of the forms at the common parameter about one site

proof of Lemma 14.20 (the restrictions of `𝒞`, `𝒰` at `z₀` to a ball about a site agree on the cube and on the
subcube of that site). `band_consts`: the band data `CubeBand` from a conjugate error `≤ 1/12` (`RefBand.exists_cubeBand`
with `a = 2`, `b = 6`); `pairErr_le`: the error of the transforms of a conjugate pair is at most `η_g / Im m`;
`agrC_site`, `agrU_consts`: `AgrPair.agr_comparisonC_pair` and `AgrPair.agr_formU_pair` with every radius condition read off
one radius `R_b`, and their errors bounded by expressions monotone in the small quantities.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The band data from a conjugate error `≤ 1/12`.** -/
theorem band_consts (hP : QD.PolyinverseClaim.Stmt) : ∃ β₀ c' C ε₀ : ℝ, 0 < β₀ ∧ 0 < c' ∧ 0 < C ∧ 0 < ε₀ ∧
    ∀ {M : ℕ}, 1 ≤ M → ∀ (c : Cond), (∀ x j, 0 ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (s τ E : ℝ), 0 ≤ s → s < 1 → 1 - s = τ → E ^ 2 ≤ 4 →
    ∀ (m : ℕ) (r tl Gb : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 1 ≤ m → 0 ≤ tl → ‖G‖ ≤ Gb →
      BlockTailsAtMost r tl G →
      τ * ‖twoRes G Gᴴ - walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 / 12 →
      2 * (τ * (Gb * tl)) ≤ ε₀ → CubeBand c Λ τ (β₀ : ℂ) m r 2 6 C c' tl Gb G := by
  obtain ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, h⟩ := exists_cubeBand hP (C₁ := 11) (by norm_num)
  refine ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, ?_⟩
  intro M hM c hc hdeg Λ s τ E hs0 hs1 hτ hE m r tl Gb G hm htl hG ht hX hε'
  have hτ0 : 0 < τ := by rw [← hτ]; linarith
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg
  have hK : ‖((τ : ℝ) : ℂ) • walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    have h := QD.Lib.RealFactors.norm_kernel_opp (Λ := Λ) hc hdeg hE hs0 hs1
    rw [hτ] at h
    calc τ * _ ≤ τ * τ⁻¹ := mul_le_mul_of_nonneg_left h hτ0.le
      _ = 1 := mul_inv_cancel₀ hτ0.ne'
  have hX' : ‖((τ : ℝ) : ℂ) • (twoRes G Gᴴ - walkKernel (walkMatrix c Λ) s (mscBoundary E)
      (conj (mscBoundary E)))‖ ≤ 1 / 12 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]; exact hX
  obtain ⟨b1, b2, b3⟩ := band_facts hS hs0 hs1 hτ hE hK hX' le_rfl
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  exact h hM c Λ τ m r 2 6 tl Gb G hm htl hG ht b1 b2 b3 (one_sub_walk_le hc hdeg Λ) (by norm_num)
    (by rw [hτn]; exact hε')

/-- **The error of the transforms of a conjugate pair.** -/
lemma pairErr_le {s : ℝ} (hs : s < 1) {z m : ℂ} (hz : 0 ≤ z.im) (hm : 0 < m.im) {ηg : ℝ} (hη : 0 ≤ ηg) :
    pairErr s z (conj z) m (conj m) ηg ≤ ηg / m.im := by
  have hτ : 0 < 1 - s := by linarith
  have hgap : specGap z (conj z) = ((z.im : ℝ) : ℂ) := by
    rw [specGap, Complex.sub_conj]; push_cast; field_simp
  have hv : vStarPair m (conj m) = ((m.im : ℝ) : ℂ) := by
    rw [vStarPair, Complex.sub_conj]; push_cast; field_simp
  have hD : 0 < z.im + (1 - s) * m.im := by positivity
  have e : ((1 - s : ℝ) : ℂ) / (specGap z (conj z) + ((1 - s : ℝ) : ℂ) * vStarPair m (conj m)) =
      (((1 - s) / (z.im + (1 - s) * m.im) : ℝ) : ℂ) := by
    rw [hgap, hv]; push_cast; ring
  unfold pairErr
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hD hm]
  have : (1 - s) * m.im ≤ z.im + (1 - s) * m.im := by linarith
  nlinarith

/-- The band error with `a = 2`, `b = 6`. -/
lemma bandErr_le {C c' t : ℝ} (m : ℕ) (hC : 0 ≤ C) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bandErr C c' t 2 6 m ≤ C * (2 * t + Real.exp (-(c' * m))) * 3 + 6 * t := by
  unfold bandErr; gcongr; linarith

/-- The agreement error of the banded transfers with `a = 2`, `b = 6`. -/
lemma agrErr_le (β : ℂ) (m : ℕ) {C c' t τ X : ℝ} (hC : 0 ≤ C) (hc' : 0 ≤ c') (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hX : 0 ≤ X) :
    agrErr β m C c' t 2 6 τ X ≤ ‖β‖ * (m * ((1 + ‖β‖ * 7 ^ 2) ^ m * (2 * m * ‖β‖ * 7 ^ 2 + 1) * (1 * (X * 2)))) * 3 +
      (6 + C * (2 * 1 + 1)) * (1 * X) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hex : Real.exp (-(c' * m)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  unfold agrErr; gcongr <;> linarith

/-- **Agreement of the comparison matrices at a site**, every radius condition read off `R_b`. -/
theorem agrC_site (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ) (c : Cond) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (β : ℂ) (m : ℕ)
    {r C c' tl Gb η ρ d ηg Rb P : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hc' : 0 ≤ c') (htl : 0 ≤ tl) (hGb : 0 ≤ Gb)
    (hη : 0 ≤ η) (hηg : 0 ≤ ηg) (ht1 : τ * (Gb * tl) ≤ 1)
    (hS : ∀ Λ' : Finset (Fin 3 → ℤ), ‖1 - cplx (walkMatrix c Λ')‖ ≤ 2)
    {G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    (hB₁ : CubeBand c Λ τ β m r 2 6 C c' tl Gb G₁) (hB₂ : CubeBand c Λ₂ τ β m r 2 6 C c' tl Gb G₂) (x : Fin 3 → ℤ)
    (hRb : ρ + d + ((2 * m + 1) * (r + 1) + r) + 1 ≤ Rb)
    (hin : ∀ w ∈ Λ, (supDist w x : ℝ) ≤ Rb → w ∈ Λ₂)
    (hrow : ∀ w : Λ, (supDist w.1 x : ℝ) ≤ Rb → ‖siteProj M w * (G₁ - extendByZero G₂)‖ ≤ η)
    (𝒢 : Finpartition Λ) (𝒢₂ : Finpartition Λ₂) (h𝒢 : (M3.gridDiameter 𝒢 : ℝ) ≤ d)
    (h𝒢₂ : (M3.gridDiameter 𝒢₂ : ℝ) ≤ d) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g : Λ → ℂ) (g₂ : Λ₂ → ℂ)
    (hpart : ∀ y : Λ, (supDist y.1 x : ℝ) ≤ Rb → 𝒢₂.part y.1 = 𝒢.part y.1)
    (hg : ∀ y : Λ, ∀ hy : y.1 ∈ Λ₂, (supDist y.1 x : ℝ) ≤ Rb → ‖g y - g₂ ⟨y.1, hy⟩‖ ≤ ηg)
    (hTn : ‖pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w))‖ ≤ 2)
    (hT₂n : ‖pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w))‖ ≤ 2)
    (hP : pairErr s z₁ z₂ m₁ m₂ ηg ≤ P) :
    Agr h x ρ ((P * (1 + (6 + C * 3) * 3) +
        2 * (‖β‖ * (m * ((1 + ‖β‖ * 7 ^ 2) ^ m * (2 * m * ‖β‖ * 7 ^ 2 + 1) *
          (1 * ((Λ.card * (η * (2 * Gb + η))) * 2)))) * 3 +
          (6 + C * (2 * 1 + 1)) * (1 * (Λ.card * (η * (2 * Gb + η)))))) * 2 +
        2 * (1 + (6 + C * 3) * 3) * P +
        8 * (C * (2 * (τ * (Gb * tl)) + Real.exp (-(c' * m))) * 3 + 6 * (τ * (Gb * tl))))
      (comparisonC (pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w)))
        (transfer (walkMatrix c Λ) τ (twoRes G₁ G₁ᴴ)))
      (comparisonC (pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)))
        (transfer (walkMatrix c Λ₂) τ (twoRes G₂ G₂ᴴ))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hball : ∀ y : Λ, y.1 ∈ ball x (ρ + (d + ((2 * m + 1) * (r + 1) + r))) → (supDist y.1 x : ℝ) ≤ Rb :=
    fun y hy => by rw [mem_ball] at hy; linarith
  have hR : ∀ y : Λ, y.1 ∈ ball x (ρ + (d + ((2 * m + 1) * (r + 1) + r))) → y.1 ∈ Λ₂ :=
    fun y hy => hin y.1 y.2 (hball y hy)
  have hA := agr_comparisonC_pair hM h c τ β m hr (by norm_num : (0 : ℝ) ≤ 2) hC htl hη hηg (by positivity) hS hB₁
    hB₂ x (fun w hw hwx => hin w hw (by linarith)) (fun w hw => hrow w (by rw [mem_ball] at hw; linarith))
    𝒢 𝒢₂ h𝒢 h𝒢₂ s z₁ z₂ m₁ m₂ g g₂ (av := ∑ y : Λ₂, ‖traceGap g₂ (fun w => (starRingEnd ℂ) (g₂ w)) y -
      vStarPair m₁ m₂‖) (fun y => Finset.single_le_sum (f := fun y : Λ₂ =>
        ‖traceGap g₂ (fun w => (starRingEnd ℂ) (g₂ w)) y - vStarPair m₁ m₂‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ y)) hR (fun y hy => hpart y (hball y hy)) (fun y hy => hg y (hR y hy) (hball y hy)) hTn hT₂n
  refine hA.mono ?_
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  rw [hτn]
  set t := τ * (Gb * tl) with ht
  have ht0 : 0 ≤ t := by positivity
  have hex : Real.exp (-(c' * m)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hex0 : 0 ≤ Real.exp (-(c' * m)) := (Real.exp_pos _).le
  have hP0 : 0 ≤ pairErr s z₁ z₂ m₁ m₂ ηg := pairErr_nonneg _ _ _ _ _ hηg
  have hX0 : 0 ≤ (Λ.card : ℝ) * (η * (2 * Gb + η)) := by positivity
  have hfL : fLBound C c' t 2 6 m ≤ 1 + (6 + C * 3) * 3 := by
    unfold fLBound; gcongr <;> linarith
  have hfL0 : 0 ≤ fLBound C c' t 2 6 m := by unfold fLBound; positivity
  have hag := agrErr_le β m hC hc' ht0 ht1 hτ0.le hτ1 hX0
  have hbe := bandErr_le (c' := c') m hC ht0 ht1
  have hP' : pairErr s z₁ z₂ m₁ m₂ ηg * fLBound C c' t 2 6 m ≤ P * (1 + (6 + C * 3) * 3) :=
    mul_le_mul hP hfL hfL0 (hP0.trans hP)
  have hP'' : fLBound C c' t 2 6 m * pairErr s z₁ z₂ m₁ m₂ ηg ≤ (1 + (6 + C * 3) * 3) * P :=
    mul_le_mul hfL hP hP0 (by positivity)
  nlinarith

/-- **Agreement of the reference forms at a site**, every radius condition read off `R_b`. -/
theorem agrU_consts (hPoly : QD.PolyinverseClaim.Stmt) :
    ∃ β₀ c' C ε₀ : ℝ, 0 < β₀ ∧ 0 < c' ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {Λ Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) (x : Fin 3 → ℤ) (c : Cond) (τ : ℝ) (m L : ℕ) (ρ d ηg δ Rb P : ℝ)
        (𝒢 : Finpartition Λ) (𝒢₂ : Finpartition Λ₂) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g : Λ → ℂ) (g₂ : Λ₂ → ℂ),
        ‖cplx (walkMatrix c Λ)‖ ≤ 1 → ‖cplx (walkMatrix c Λ₂)‖ ≤ 1 → 0 < τ → 1 ≤ m → 0 ≤ d → 0 ≤ ηg →
        ‖resK (cplx (walkMatrix c Λ)) τ - resL (cplx (walkMatrix c Λ)) τ L‖ ≤ δ →
        ‖resK (cplx (walkMatrix c Λ₂)) τ - resL (cplx (walkMatrix c Λ₂)) τ L‖ ≤ δ → δ ≤ ε₀ → δ ≤ 1 →
        (M3.gridDiameter 𝒢 : ℝ) ≤ d → (M3.gridDiameter 𝒢₂ : ℝ) ≤ d →
        ‖pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w)) - 1‖ ≤ 1 / 8 →
        ‖pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)) - 1‖ ≤ 1 / 8 →
        ρ + (2 * d + ((2 * m + 1) * (L + 2 * d) + L)) + L + d + 1 ≤ Rb →
        (∀ w ∈ Λ, (supDist w x : ℝ) ≤ Rb → w ∈ Λ₂) →
        (∀ y : Λ, (supDist y.1 x : ℝ) ≤ Rb → 𝒢₂.part y.1 = 𝒢.part y.1) →
        (∀ y : Λ, ∀ hy : y.1 ∈ Λ₂, (supDist y.1 x : ℝ) ≤ Rb → ‖g y - g₂ ⟨y.1, hy⟩‖ ≤ ηg) →
        pairErr s z₁ z₂ m₁ m₂ ηg ≤ P →
        Agr h x ρ (P * 4 + ((P * 4 * ((2 + C * 2) * 2) + 4 * (β₀ * (m * ((1 + β₀ * 3 ^ 2) ^ m *
            (2 * m * β₀ * 3 ^ 2 + 1) * (2 * (P * 4)))) * 2)) * 4 + 4 * (2 + C * 2) * 2 * (P * 4)) +
            2 * (4 * (C * (δ + Real.exp (-(c' * m))) + (2 + C * 2) * δ) * 4))
          (formU (walkMatrix c Λ) τ (pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w))))
          (formU (walkMatrix c Λ₂) τ
            (pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)))) := by
  obtain ⟨β₀, c', C, ε₀, hβ₀, hc', hC, hε₀, hU⟩ := agr_formU_pair hPoly
  refine ⟨β₀, c', C, ε₀, hβ₀, hc', hC, hε₀, ?_⟩
  intro Λ Λ₂ h x c τ m L ρ d ηg δ Rb P 𝒢 𝒢₂ s z₁ z₂ m₁ m₂ g g₂ hS₁ hS₂ hτ hm hd hηg hδ₁ hδ₂ hδ hδ1 h𝒢 h𝒢₂ hT₁ hT₂
    hRb hin hpart hg hP
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) hδ₁
  have hball : ∀ y : Λ, y.1 ∈ ball x (uRad ρ d m L) → (supDist y.1 x : ℝ) ≤ Rb :=
    fun y hy => by rw [mem_ball] at hy; unfold uRad at hy; linarith
  have hR : ∀ y : Λ, y.1 ∈ ball x (uRad ρ d m L) → y.1 ∈ Λ₂ := fun y hy => hin y.1 y.2 (hball y hy)
  have hA := hU h x c τ m L ρ d ηg (∑ y : Λ₂, ‖traceGap g₂ (fun w => (starRingEnd ℂ) (g₂ w)) y - vStarPair m₁ m₂‖)
    δ 𝒢 𝒢₂ s z₁ z₂ m₁ m₂ g g₂ hS₁ hS₂ hτ hm hd hηg (by positivity) hδ₁ hδ₂ hδ h𝒢 h𝒢₂ hT₁ hT₂
    (fun w hw hwx => hin w hw (by linarith)) (fun y => Finset.single_le_sum (f := fun y : Λ₂ =>
        ‖traceGap g₂ (fun w => (starRingEnd ℂ) (g₂ w)) y - vStarPair m₁ m₂‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ y)) hR (fun y hy => hpart y (hball y hy)) (fun y hy => hg y (hR y hy) (hball y hy))
  refine hA.mono ?_
  have hP0 : 0 ≤ pairErr s z₁ z₂ m₁ m₂ ηg := pairErr_nonneg _ _ _ _ _ hηg
  have hex : Real.exp (-(c' * m)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hex0 : 0 ≤ Real.exp (-(c' * m)) := (Real.exp_pos _).le
  have hβn : ‖(β₀ : ℂ)‖ = β₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hβ₀.le]
  have hsum : pairErr s z₁ z₂ m₁ m₂ ηg * 2 + 2 * pairErr s z₁ z₂ m₁ m₂ ηg ≤ P * 4 := by linarith
  have hsum0 : 0 ≤ pairErr s z₁ z₂ m₁ m₂ ηg * 2 + 2 * pairErr s z₁ z₂ m₁ m₂ ηg := by positivity
  have hu : uErr (β₀ : ℂ) m (pairErr s z₁ z₂ m₁ m₂ ηg * 2 + 2 * pairErr s z₁ z₂ m₁ m₂ ηg) (1 + δ) (2 + δ)
      (2 + C * (δ + Real.exp (-(c' * m)))) 4 ≤ P * 4 + ((P * 4 * ((2 + C * 2) * 2) + 4 * (β₀ * (m * ((1 + β₀ * 3 ^ 2) ^ m *
            (2 * m * β₀ * 3 ^ 2 + 1) * (2 * (P * 4)))) * 2)) * 4 + 4 * (2 + C * 2) * 2 * (P * 4)) := by
    have hPP : 0 ≤ 2 * (P * 4) := by linarith
    unfold uErr
    rw [hβn]
    gcongr <;> linarith
  have hub : uBandErr C c' δ m ≤ 4 * (C * (δ + Real.exp (-(c' * m))) + (2 + C * 2) * δ) * 4 := by
    unfold uBandErr; gcongr; linarith
  linarith

end QD.M9Full
