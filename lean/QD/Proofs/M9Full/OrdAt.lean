module

public import QD.Proofs.M9Full.AgrSite
public import QD.Proofs.M9Full.Glue
public import QD.Lib.M9FullCore.Shift
public import QD.Lib.M9FullCore.FullEv
public import QD.Lib.BlockTails

/-!
# Lemma 14.20: (14.38) on the full cube

`ord_at` with the band data of `band_consts` (`PolyinverseClaim`) on the full cube and on every inward subcube at
`z₀ = E + iJ^{-10}`, the transfer asymmetries of the subcubes at `E` (Lemma 14.16 and the shift of Lemma 14.19), and the
returns to `E` (`J^{-5}`); then the numerics `‖𝒞⁰ - (𝒞⁰)ᵗ‖ ≤ C_full J^{-4γ₃}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- A scalar multiple by a nonnegative real. -/
lemma norm_real_smul_le {n : Type*} [Fintype n] [DecidableEq n] {τ e : ℝ} (hτ : 0 ≤ τ) {X : Matrix n n ℂ}
    (h : τ * ‖X‖ ≤ e) : ‖((τ : ℝ) : ℂ) • X‖ ≤ e := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]; exact h

/-- A conjugate error against the shifted kernel. -/
lemma chain2 {n : Type*} [Fintype n] [DecidableEq n] {τ b d : ℝ} (hτ : 0 ≤ τ) {X K₁ K : Matrix n n ℂ}
    (h2 : τ * ‖X - K₁‖ ≤ b) (h3 : ‖K₁ - K‖ ≤ d) : τ * ‖X - K‖ ≤ b + τ * d := by
  have : ‖X - K‖ ≤ ‖X - K₁‖ + ‖K₁ - K‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  nlinarith

/-- The asymmetry from a nearby matrix. -/
lemma asym_le {n : Type*} [Fintype n] [DecidableEq n] {F F' : Matrix n n ℂ} {a b : ℝ} (h1 : ‖F - F'‖ ≤ a)
    (h2 : ‖F' - F'ᵀ‖ ≤ b) : ‖F - Fᵀ‖ ≤ 2 * a + b := by
  have := norm_asym_le_of_near F F'; linarith

/-- The ordinary bound from its pieces. -/
lemma ord_num {s27 bd J1 c1 c2 Ctl Ccor x1 x2 x3 x4 y Cf : ℝ} (h27 : s27 ≤ 6)
    (hbd : bd ≤ J1) (hJ1 : J1 ≤ y) (h1 : x1 ≤ y) (h2 : x2 ≤ y) (h3 : x3 ≤ y) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hx3 : 0 ≤ x3) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc1' : c1 ≤ |Ctl|) (hc2' : c2 ≤ |Ccor|)
    (hCf : 48 * (|Ccor| + |Ctl|) + 30 ≤ Cf) (hy : 0 ≤ y) (hx4 : x4 = x2 + x3) :
    bd + 4 * s27 * (2 * (c1 * x1) + c2 * x4) ≤ Cf * y := by
  subst hx4
  have e1 : 4 * s27 * (2 * (c1 * x1) + c2 * (x2 + x3)) ≤ 24 * (2 * (c1 * x1) + c2 * (x2 + x3)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e2 : c1 * x1 ≤ |Ctl| * y := mul_le_mul hc1' h1 hx1 ((abs_nonneg _))
  have e3 : c2 * (x2 + x3) ≤ |Ccor| * (2 * y) := mul_le_mul hc2' (by linarith) (by positivity) (abs_nonneg _)
  have e4 : (48 * (|Ccor| + |Ctl|) + 30) * y ≤ Cf * y := mul_le_mul_of_nonneg_right hCf hy
  nlinarith

/-- **(14.38) on the full cube.** -/
theorem ord_full {M : ℕ} (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m L Lo mdeg : ℕ} [Nonempty (cube a₀ n)] (hk : m ≤ n) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J Jm A E γ₂ γ₃ γ₄ N₀ Nb CN N' εa εc Ccor Ctl Cfull β₀ c₁ Cb εb : ℝ} (hJ2 : 2 ≤ J) (hEA : |E| ≤ A) (hA : A < 2)
    (hE : E ^ 2 ≤ 4) (hκ : J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) (hLo : 0 < Lo)
    (hRL : (2 * mdeg + 1) * (J ^ (1 + γ₄ / 5) + 1) + J ^ (1 + γ₄ / 5) ≤ (Lo : ℝ)) (h3L : 3 * Lo ≤ L)
    (hρ : 2 * J ^ (52 : ℝ) + L + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ)) (hn1 : 1 ≤ (n : ℝ)) (hNb : N₀ ≤ Nb)
    (hεa : εa ≤ 1 / 96) (hεc : εc ≤ εa / 40) (hm1 : 1 ≤ mdeg) (hCb : 0 < Cb)
    (hBand : ∀ {M : ℕ}, 1 ≤ M → ∀ (c : Cond), (∀ x j, 0 ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (Λ : Finset (Fin 3 → ℤ)) (s τ E : ℝ), 0 ≤ s → s < 1 → 1 - s = τ → E ^ 2 ≤ 4 →
      ∀ (m : ℕ) (r tl Gb : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 1 ≤ m → 0 ≤ tl → ‖G‖ ≤ Gb →
        BlockTailsAtMost r tl G →
        τ * ‖twoRes G Gᴴ - walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 / 12 →
        2 * (τ * (Gb * tl)) ≤ εb → CubeBand c Λ τ (β₀ : ℂ) m r 2 6 Cb c₁ tl Gb G)
    (hεb : 2 * (tauOf J * (J ^ (10 : ℝ) * (n : ℝ) ^ (-N₀))) ≤ εb)
    (𝒢 : Finpartition (cube a₀ n)) (H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (g g₁ : cube a₀ n → ℂ)
    (Hs V : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (gE g' gt : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hG₁ : matOpNorm (shiftedResolvent H (walkMatrix c (cube a₀ n)) (1 - J ^ (-2 : ℝ))
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁) ≤ J ^ (10 : ℝ))
    (hagr : ∀ x : cube a₀ n, matOpNorm (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m))
        (1 - J ^ (-2 : ℝ)) ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)) ≤ J ^ (10 : ℝ) ∧
      ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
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
    (h8 : BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-N₀))
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁))
    (htl : ∀ x : cube a₀ n, BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-Nb))
      (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x)))
    (h4 : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) ≤ εa)
    (hX₃ : matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ -
      twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ) ≤ J ^ (-5 : ℝ))
    (hconj : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ 5 * εa / 4)
    (hXs : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))ᴴ -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I))
        (conj (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I)))) ≤ 3 * εc)
    (hXsE : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))ᴴ -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤
        2 * εc)
    (hds : ∀ x : cube a₀ n, matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))ᴴ -
      twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))ᴴ) ≤
      J ^ (-5 : ℝ))
    (hsh : ∀ x : cube a₀ n, matOpNorm
      (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
        (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
          (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))ᴴ) -
      transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
        (twoRes (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))
          (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))ᴴ)) ≤
      Ctl * J ^ (-0.35 : ℝ))
    (hasym : ∀ x : cube a₀ n, matOpNorm
      (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
        (twoRes (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))
          (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))ᴴ) -
      (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
        (twoRes (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))
          (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))ᴴ))ᵀ) ≤
      Ccor * (J ^ (-γ₂) + Jm ^ (-0.1 : ℝ)))
    (hT : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ 1 / 2)
    (ha5 : tauOf J * (J ^ (-5 : ℝ) + 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ εa / 4)
    (htiny : 4 * (2 * ((6 + 2 * 6 ^ 3) * (tauOf J * J ^ (-5 : ℝ))) +
        (2 * (0 + bandErr Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) * (n : ℝ) ^ (-N₀))) 2 6 mdeg) +
          √27 * ((2 * bandErr Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) * (n : ℝ) ^ (-N₀))) 2 6 mdeg +
            (2 * ((6 + 2 * 6 ^ 3) * (tauOf J * J ^ (-5 : ℝ))) + 0)) +
            (cube a₀ n).card * (2 * agrErr (β₀ : ℂ) mdeg Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) *
              (n : ℝ) ^ (-N₀))) 2 6 ‖((tauOf J : ℝ) : ℂ)‖
              ((cube a₀ n).card * (CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')))))))) ≤
      J ^ (-1 : ℝ))
    (hCN : 0 ≤ CN) (hr1 : J ^ (-1 : ℝ) ≤ J ^ (-(4 * γ₃))) (hr2 : J ^ (-0.35 : ℝ) ≤ J ^ (-(4 * γ₃)))
    (hr3 : J ^ (-γ₂) ≤ J ^ (-(4 * γ₃))) (hr4 : Jm ^ (-0.1 : ℝ) ≤ J ^ (-(4 * γ₃))) (hJm : 0 ≤ Jm)
    (hCf : 48 * (|Ccor| + |Ctl|) + 30 ≤ Cfull) :
    matOpNorm (realC (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g) -
      (realC (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g))ᵀ) ≤ Cfull * J ^ (-(4 * γ₃)) := by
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
  simp only [upper_eq, ht] at hG₁ hagr htl hXs hds
  simp only [QD.Lib.Moment.matOpNorm_eq_norm] at hG₁ hagr h4 hX₃ hconj hXs hXsE hds hsh hasym ⊢
  have hks := fun Λ' : Finset (Fin 3 → ℤ) => kernel_shift_le (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ') hc hdeg)
    hs0 hs1 hEA hA hη0 hη1 hκ
  rw [hτs] at hks
  have hsm : εa + tauOf J * (32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ 1 / 12 := by
    have : 0 ≤ tauOf J * J ^ (-5 : ℝ) := by positivity
    rw [mul_add] at ha5; linarith
  have hεc0 : 0 ≤ εc := by
    have := (mul_nonneg hτ0.le (norm_nonneg _)).trans (hXsE (Classical.arbitrary _)); linarith
  -- the band data
  have hN : (n : ℝ) ^ (-Nb) ≤ (n : ℝ) ^ (-N₀) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hn0 : 0 ≤ (n : ℝ) ^ (-N₀) := Real.rpow_nonneg (by linarith) _
  have hX₁ : tauOf J * ‖twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 / 12 :=
    (chain2 hτ0.le h4 (hks _).1).trans (by linarith)
  have hX₂ : ∀ x : cube a₀ n, tauOf J * ‖twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m))
      (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (g' x)) (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m))
      (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (g' x))ᴴ -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))‖ ≤
      1 / 12 := fun x =>
    (chain2 hτ0.le (hXs x) (hks _).1).trans (by linarith)
  have hB₁ := hBand hM c hc hdeg (cube a₀ n) (timeOf J) (tauOf J) E hs0 hs1 hτs hE mdeg (J ^ (1 + γ₄ / 5))
    ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ)) _ hm1 hn0 hG₁ h8 hX₁ hεb
  have hB₂ := fun x : cube a₀ n => hBand hM c hc hdeg (inwardSubcube a₀ n x.1 m) (timeOf J) (tauOf J) E hs0 hs1 hτs
    hE mdeg (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-N₀)) (J ^ (10 : ℝ)) _ hm1 hn0 (hagr x).1
    (QD.Lib.BlockTails.blockTails_mono (htl x) le_rfl hN) (hX₂ x) hεb
  -- the asymmetries of the subcubes at `E`
  have hasE : ∀ x : cube a₀ n, ‖transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))ᴴ) -
      (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))ᴴ))ᵀ‖ ≤
      2 * (|Ctl| * J ^ (-0.35 : ℝ)) + |Ccor| * (J ^ (-γ₂) + Jm ^ (-0.1 : ℝ)) := fun x => by
    exact asym_le ((hsh x).trans (mul_le_mul_of_nonneg_right (le_abs_self Ctl) (Real.rpow_nonneg hJ0.le _)))
      ((hasym x).trans (mul_le_mul_of_nonneg_right (le_abs_self Ccor)
        (add_nonneg (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJm _))))
  -- the rows within `3L`
  have hrow : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ 3 * Lo →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n) *
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ -
          extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
            ⟨E, J ^ (-10 : ℝ)⟩ (g' x)))‖ ≤ CN * (n : ℝ) ^ (-N') := fun x y hy =>
    (parts_of_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ((hagr x).2 y (hy.trans (by
      exact_mod_cast h3L)))).1
  have hin : 3 * (Lo : ℝ) + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
    have h3 : (3 * Lo : ℝ) ≤ L := by exact_mod_cast h3L
    have : (0 : ℝ) ≤ J ^ (52 : ℝ) := by positivity
    linarith
  have hr0 : 0 ≤ J ^ (1 + γ₄ / 5) := by positivity
  have hd5 := hX₃
  rw [norm_sub_rev] at hd5
  have hord := ord_at hM hk hc hdeg hs0 hs1 hτs hE (β := (β₀ : ℂ)) (mdeg := mdeg) hLo hr0 zero_le_two hCb.le hn0
    (mul_nonneg hCN (Real.rpow_nonneg (by linarith) _))
    (show 0 ≤ 2 * (|Ctl| * J ^ (-0.35 : ℝ)) + |Ccor| * (J ^ (-γ₂) + Jm ^ (-0.1 : ℝ)) by positivity)
    (Real.rpow_nonneg hJ0.le _) le_rfl le_rfl (by exact_mod_cast hRL) hin (cellAverage 𝒢) g _ _
    (by linarith) (norm_real_smul_le hτ0.le (hconj.trans (by linarith))) (norm_real_smul_le hτ0.le hX₁) hd5 hB₁
    _ _ hB₂ (fun x => norm_real_smul_le hτ0.le (hX₂ x))
    (fun x => norm_real_smul_le hτ0.le ((hXsE x).trans (by linarith))) hds hasE hrow
  refine hord.trans ?_
  have e : ∀ (u b w t a : ℝ), 4 * (2 * u + (2 * (0 + b) + w * ((2 * b + (2 * u + t)) + a))) =
      4 * (2 * u + (2 * (0 + b) + w * ((2 * b + (2 * u + 0)) + a))) + 4 * w * t := fun _ _ _ _ _ => by ring
  rw [e]
  have hy : 0 ≤ J ^ (-(4 * γ₃)) := Real.rpow_nonneg hJ0.le _
  exact ord_num sqrt27_le htiny hr1 hr2 hr3 hr4 (Real.rpow_nonneg hJ0.le _)
    (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJm _) (abs_nonneg _) (abs_nonneg _) le_rfl le_rfl hCf hy rfl

end QD.M9Full
