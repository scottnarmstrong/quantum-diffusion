module

public import QD.Proofs.Inputchange.Ward
public import QD.Statements.M1.M1Sums
public import QD.Lib.CubeBox

/-!
# Proposition 12.3: the two uses of Lemma 5.8 (proof of Proposition 12.3)

"Both sums of `C°_τ` vanish" (Lemma 5.8, at every intermediate Hamiltonian of the telescoping) and "`‖[C_τ - C°_τ]‖_τ ≤
C‖𝒬[v]‖_∞`". The data `(traceGap g₁ (conj g₂), 𝒳(G₁, G₂*))` of two solutions at one Hamiltonian satisfy (5.19)
(`ward_pair_adj`), so the lemma applies (`sums_facts`), for an upper pair (`η > 0`) and for the real pair (`η = 0`).
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma conj_mk (E η : ℝ) : conj (⟨E, η⟩ : ℂ) = ⟨E, -η⟩ := Complex.ext (by simp) (by simp)

/-- **The two uses of Lemma 5.8.** -/
theorem sums_facts (hSums : QD.M1Sums.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ {M : ℕ} {s E₁ E₂ η : ℝ}, 0 ≤ s → s < 1 → E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
      ∀ {m₁ m₂ : ℂ}, m₁ = (if 0 < η then scStieltjes ⟨E₁, η⟩ else mscBoundary E₁) →
        m₂ = (if 0 < η then scStieltjes ⟨E₂, -η⟩ else conj (mscBoundary E₂)) →
      (∀ {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : Λ → ℂ}, H.IsHermitian →
        SolvesShifted H (walkMatrix c Λ) s ⟨E₁, η⟩ g₁ → SolvesShifted H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂ →
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂)
          (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂) * cplx (walkMatrix c Λ))) →
        HasZeroSums (centredCirc (walkMatrix c Λ) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E₁, η⟩ g₁) (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂)ᴴ)
          (transformT (cellAverage 𝒢) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
            (traceGap g₁ fun y => conj (g₂ y))))) ∧
      (∀ {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ g₁' g₂' : Λ → ℂ}, H.IsHermitian → H'.IsHermitian →
        SolvesShifted H (walkMatrix c Λ) s ⟨E₁, η⟩ g₁ → SolvesShifted H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂ →
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂)
          (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂) * cplx (walkMatrix c Λ))) →
        SolvesShifted H' (walkMatrix c Λ) s ⟨E₁, η⟩ g₁' → SolvesShifted H' (walkMatrix c Λ) s ⟨E₂, η⟩ g₂' →
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E₂, η⟩ g₂')
          (shiftedResolvent H' (walkMatrix c Λ) s ⟨E₂, η⟩ g₂') * cplx (walkMatrix c Λ))) →
        relNorm (energyForm (walkMatrix c Λ) (1 - s) ‖specGap ⟨E₁, η⟩ ⟨E₂, -η⟩‖)
            ((centredC (walkMatrix c Λ) (1 - s)
                (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E₁, η⟩ g₁')
                  (shiftedResolvent H' (walkMatrix c Λ) s ⟨E₂, η⟩ g₂')ᴴ)
                (transformT (cellAverage 𝒢) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
                  (traceGap g₁' fun y => conj (g₂' y))) -
              centredCirc (walkMatrix c Λ) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
                (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E₁, η⟩ g₁')
                  (shiftedResolvent H' (walkMatrix c Λ) s ⟨E₂, η⟩ g₂')ᴴ)
                (transformT (cellAverage 𝒢) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
                  (traceGap g₁' fun y => conj (g₂' y)))) -
              (centredC (walkMatrix c Λ) (1 - s)
                (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E₁, η⟩ g₁)
                  (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂)ᴴ)
                (transformT (cellAverage 𝒢) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
                  (traceGap g₁ fun y => conj (g₂ y))) -
              centredCirc (walkMatrix c Λ) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
                (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E₁, η⟩ g₁)
                  (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂)ᴴ)
                (transformT (cellAverage 𝒢) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (vStarPair m₁ m₂)
                  (traceGap g₁ fun y => conj (g₂ y))))) ≤
          ENNReal.ofReal (C₁ * ‖cellAverage 𝒢 *ᵥ
            ((traceGap g₁' fun y => conj (g₂' y)) - traceGap g₁ fun y => conj (g₂ y))‖)) := by
  obtain ⟨C₁, hC₁, h⟩ := hSums cstar hc0 hc a b ha hab hb
  refine ⟨C₁, hC₁, fun n Λ hΛ hn c hcs hdeg 𝒢 M s E₁ E₂ η hs0 hs1 hE₁ hE₂ hη0 hη1 m₁ m₂ hm₁ hm₂ => ?_⟩
  have hbox := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  have h1 := h Λ hbox c hcs hdeg 𝒢 E₁ E₂ η hE₁ hE₂ hη0 hη1 s hs0 hs1.le
  subst hm₁ hm₂
  have hpos : 0 < ‖specGap (⟨E₁, η⟩ : ℂ) ⟨E₂, -η⟩‖ + (1 - s) := by
    have := norm_nonneg (specGap (⟨E₁, η⟩ : ℂ) ⟨E₂, -η⟩)
    linarith
  have h2 := h1 hpos
  have hw : ∀ {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : Λ → ℂ}, H.IsHermitian →
      SolvesShifted H (walkMatrix c Λ) s ⟨E₁, η⟩ g₁ → SolvesShifted H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂ →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂)
        (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂) * cplx (walkMatrix c Λ))) →
      WardPair (walkMatrix c Λ) (1 - s) (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩) (traceGap g₁ fun y => conj (g₂ y))
        (twoRes (shiftedResolvent H (walkMatrix c Λ) s ⟨E₁, η⟩ g₁)
          (shiftedResolvent H (walkMatrix c Λ) s ⟨E₂, η⟩ g₂)ᴴ) := fun hH s₁ s₂ hu => by
    have w := ward_pair_adj hH s₁ s₂ hu
    rwa [conj_mk] at w
  refine ⟨fun hH s₁ s₂ hu => (h2 _ _ (hw hH s₁ s₂ hu)).1, fun hH hH' s₁ s₂ hu s₁' s₂' hu' => ?_⟩
  exact ((h2 _ _ (hw hH' s₁' s₂' hu')).2 _ _ (hw hH s₁ s₂ hu)).2.2

end QD.Inputchange
