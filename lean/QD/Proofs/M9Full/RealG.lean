module

public import QD.Proofs.M9Full.G1
public import QD.Proofs.M9Full.G2
public import QD.Lib.M9FullCore.Old
public import QD.Lib.ProfileBounds
public import QD.Lib.RegularG2Mono

/-!
# Lemma 14.20: (G1), (G2) and the invertibility on the full cube

`g1_at` and `g2_at` with the imaginary parts of the trace fields from the block bounds of the branches (`im_bounds_of_block`),
for the positive branch `g` at `E` of the full cube (bounds of Lemma 14.19) and the positive branches of the subcubes (bounds
of Lemma 14.17).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- The imaginary parts of a trace field from the block bounds of its branch. -/
lemma im_lower {σ : Finset (Fin 3 → ℤ)} {M : ℕ} (hM : 1 ≤ M) {H : Matrix (σ × Fin M) (σ × Fin M) ℂ}
    {S : Matrix σ σ ℝ} {s E Cpr q J R c₀ : ℝ} {g : σ → ℂ} (hCpr : 1 ≤ Cpr) (hq : 1 ≤ q) (hJ : 0 < J)
    (hR : 0 < R) (hc₀ : c₀ ≤ R⁻¹) (hg : SolvesShifted H S s (E : ℂ) g)
    (hblk : ∀ x y : σ, matOpNorm (block (shiftedResolvent H S s (E : ℂ) g) x y) ≤ R * profile Cpr q J x.1 y.1)
    (him : ∀ x : σ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H S s (E : ℂ) g) x x) - ((R⁻¹ : ℝ) : ℂ) • 1))
    (y : σ) : c₀ ≤ (g y).im := by
  have hb : ‖block (shiftedResolvent H S s (E : ℂ) g) y y‖ ≤ R :=
    (hblk y y).trans (mul_le_of_le_one_right hR.le
      (QD.Lib.ProfileBounds.profile_le_one (Cpr := Cpr) (by linarith) (by linarith) hJ.le y.1 y.1))
  have h := (im_bounds_of_block hM _ y hR hb (him y)).1
  rw [← hg.2 y] at h
  exact hc₀.trans h

/-- **(G1), (G2) and the invertibility of `1 + τX⁺(1 - S)` on the full cube.** -/
theorem real_g {M : ℕ} (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m : ℕ} (hk : m ≤ n) {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {Cpr ν₀ q₀ qMid γ₁ J E C₂ Cemp L η aJ a' ep ε : ℝ} (hCpr : 1 ≤ Cpr)
    (hqM : 1 ≤ qMid) (hq₀ : 0 < q₀) (hq : q₀ ≤ qMid) (hJ : 2 ≤ J) (hγ : 0 ≤ γ₁) (hC₂ : 0 < C₂) (hE : E ^ 2 ≤ 4)
    {H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ} (hH : matOpNorm H ≤ J ^ (ν₀ / 2))
    (hCR : C₂ * J ^ γ₁ ≤ J ^ (ν₀ / 2)) (hℓ : 0 < ellOf J) (hm : 2 * ellOf J + 1 ≤ (m + 1) / 2)
    (hL : (2 * ellOf J : ℝ) ≤ L) (hη : 0 ≤ η) (haJ : 0 ≤ aJ)
    (ha' : aJ + (2 * J ^ (-7 : ℝ) + η) / ((max C₂ 1 * J ^ γ₁)⁻¹) ^ 2 ≤ a') (g g₁ : cube a₀ n → ℂ)
    (Hs : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (gE g' : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hg : IsPositiveBranch H (walkMatrix c (cube a₀ n)) (timeOf J) E g)
    (hgb : ∀ x y : cube a₀ n, matOpNorm (block (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g) x y) ≤
      C₂ * J ^ γ₁ * profile Cpr qMid J x.1 y.1)
    (hgi : ∀ x : cube a₀ n, Matrix.PosSemidef
      (matImPart (block (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g) x x) -
        (((C₂⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1))
    (hep : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ -
        walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ep)
    (hep12 : ep ≤ 1 / 12)
    (hepp : J ^ (-2 : ℝ) * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
      (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g) -
        walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤
          (M : ℝ) ^ (-Numbers.sameSignExp))
    (hdisp : ∀ i, displacementError (tauOf J) 0 i
      (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ)
      (walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ε)
    (hε : ε ≤ Numbers.displacementBound)
    (hreg : ∀ x : cube a₀ n, RegularG2 (walkMatrix c (inwardSubcube a₀ n x.1 m)) Cemp J E aJ (Hs x) (gE x))
    (hgE : ∀ x : cube a₀ n, SolvesShifted (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
    (hgEb : ∀ x : cube a₀ n, ∀ y w : inwardSubcube a₀ n x.1 m, matOpNorm (block (shiftedResolvent (Hs x)
      (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x)) y w) ≤
        J ^ γ₁ * profile Cpr qMid J y.1 w.1)
    (hgEi : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, Matrix.PosSemidef (matImPart (block (shiftedResolvent (Hs x)
      (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x)) y y) - ((J ^ (-γ₁) : ℝ) : ℂ) • 1))
    (h1 : ∀ y : cube a₀ n, ‖g y - g₁ y‖ +
      matOpNorm (block (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g -
        shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) y y) ≤ J ^ (-7 : ℝ))
    (h2 : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖g' x y - g₁ ⟨y.1, inwardSubcube_subset x.1 hk y.2⟩‖ +
        matOpNorm ((shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ -
          extendByZero (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
            ⟨E, J ^ (-10 : ℝ)⟩ (g' x))) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n)) ≤ η)
    (h3 : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, ‖g' x y - gE x y‖ +
      matOpNorm (block (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ⟨E, J ^ (-10 : ℝ)⟩ (g' x) - shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
          (E : ℂ) (gE x)) y y) ≤ J ^ (-7 : ℝ)) :
    RegularG1 (walkMatrix c (cube a₀ n)) Cpr ν₀ q₀ J E H g ∧
      RegularG2 (walkMatrix c (cube a₀ n)) Cemp J E a' H g ∧
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c (cube a₀ n))))) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hJγ : 0 < J ^ γ₁ := Real.rpow_pos_of_pos hJ0 _
  have hC₂1 : 1 ≤ max C₂ 1 := le_max_right _ _
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (max C₂ 1 * J ^ γ₁)⁻¹ := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  have hc₀1 : c₀ ≤ 1 := by
    rw [hc₀]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hC₂1 (Real.one_le_rpow hJ1 hγ))
  obtain ⟨hG1, hunit⟩ := g1_at hc hdeg (by linarith) (by linarith) hq₀ hq hC₂ hE hH hCR hgb hgi hep hep12 hepp hdisp hε
  refine ⟨hG1, ?_, hunit⟩
  have hi1 : ∀ y : cube a₀ n, c₀ ≤ (g y).im := by
    refine im_lower hM hCpr hqM hJ0 (R := C₂ * J ^ γ₁) (by positivity) ?_ hg.2.1 hgb ?_
    · rw [hc₀]; exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hJγ.le)
    · intro x
      rw [mul_inv, ← Real.rpow_neg hJ0.le]
      exact hgi x
  have hi2 : ∀ x : cube a₀ n, ∀ y, c₀ ≤ (gE x y).im := fun x => by
    refine im_lower hM hCpr hqM hJ0 (R := J ^ γ₁) hJγ ?_ (hgE x) (hgEb x) ?_
    · rw [hc₀]; exact inv_anti₀ hJγ (le_mul_of_one_le_left hJγ.le hC₂1)
    · intro y
      rw [← Real.rpow_neg hJ0.le]
      exact hgEi x y
  have h := g2_at hk hJ0 hℓ hm hL hη hc₀0 hc₀1 haJ g g₁ Hs gE g' hreg h1 h2 h3 hi1 hi2
  exact QD.Lib.RegularG2Mono.regularG2_mono h (hc₀ ▸ ha')

end QD.M9Full
