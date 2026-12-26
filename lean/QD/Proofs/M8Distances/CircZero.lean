module

public import QD.Proofs.M8Distances.CircDeriv
public import QD.Statements.M1.M1Sums
public import QD.Statements.M1.WardPairClaim
public import QD.Lib.SolvesConj
public import QD.Lib.OrbSiteFacts

/-!
# Lemma 13.8: zero sums of `C°` for the conjugate pair

"By Lemma 5.8 the centered matrix `C°_τ` of (5.26) for the conjugate pair has zero sums."

Lemma 5.8 asks for the Ward pair (5.19) of the data. For the conjugate pair `(G, G^*)` of an upper solution `g` at
`z`, the lower solution at `z̄` is `ḡ` with resolvent `G^*` (`shiftedArg_conjTranspose`), so the data clause of
`WardPairClaim`
(`QD.WardPairClaim.Stmt`, §5.4) at `(z, g)`, `(z̄, ḡ)` gives `WardPair S τ Δ v 𝒳(G, G^*)` with
`v = (⟨G⟩ - ⟨G^*⟩)/2i` (`wardPair_conj`). Then Lemma 5.8 at `E₁ = E₂ = Re z`, `η = Im z > 0`, where `Δ = η` and
`|Δ| + τ > 0`, gives the zero sums (`hasZeroSums_circOf`). This is the hypothesis `hZ` of `hasMDeriv_segment_circ`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The Ward pair of the conjugate pair** (the data clause of `WardPairClaim` at `(z, g)` and `(z̄, ḡ)`).
-/
theorem wardPair_conj (hW : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} {g : Λ → ℂ}
    (hg : SolvesShifted H (walkMatrix c Λ) s z g) :
    WardPair (walkMatrix c Λ) (1 - s) (specGap z (conj z)) (pairGap (shiftedResolvent H (walkMatrix c Λ) s z g))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) s z g) (shiftedResolvent H (walkMatrix c Λ) s z g)ᴴ) := by
  set S := walkMatrix c Λ
  have e : shiftedResolvent H S s (conj z) (fun x => conj (g x)) = (shiftedResolvent H S s z g)ᴴ := by
    rw [shiftedResolvent, shiftedResolvent, ← QD.Lib.SolvesConj.shiftedArg_conjTranspose S s H hH,
      Matrix.conjTranspose_nonsing_inv]
  set G := shiftedResolvent H S s z g
  have hfix : g = siteTraces G := funext hg.2
  have hstar : (fun x => conj (g x)) = siteTraces Gᴴ := by
    rw [QD.Lib.siteTraces_conjTranspose, ← hfix]
    rfl
  have hg' : SolvesShifted H S s (conj z) (fun x => conj (g x)) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [← QD.Lib.SolvesConj.shiftedArg_conjTranspose S s H hH]
      exact hg.1.star
    · rw [e]
      exact congrFun hstar x
  obtain ⟨h, -⟩ := (hW cstar hc0 hc1 Λ hΛ c hc hdeg s hs0 hs1).1 M hM H hH z (conj z) g _ hg hg'
  rw [e] at h
  have hv : traceGap g (fun x => conj (g x)) = pairGap G := by
    rw [pairGap, ← hfix, ← hstar]
  rw [hv] at h
  exact h

/-- **Zero sums of `C°_τ` for the conjugate pair** (Lemma 5.8 at the Ward pair of `wardPair_conj`), at every upper solution
of a Hermitian input, `Re z ∈ [a, b]`, `Im z ≤ 1`. -/
theorem hasZeroSums_circOf (hSums : QD.M1Sums.Stmt) (hW : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hΛ : IsBox Λ) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {z : ℂ} (hre : z.re ∈ Set.Icc a b) (him : z.im ≤ 1) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {g : Λ → ℂ}
    (hg : IsUpperSolution H (walkMatrix c Λ) s z g) :
    HasZeroSums (circOf (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z (conj z))
      (vStarPair (scStieltjes z) (scStieltjes (conj z))) (shiftedResolvent H (walkMatrix c Λ) s z g)) := by
  obtain ⟨C, -, h⟩ := hSums cstar hc0 hc1 a b ha hab hb
  have h2 := h Λ hΛ c hc hdeg 𝒢 z.re z.re z.im hre hre hg.1.le him s hs0 hs1
  have hz1 : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
  have hz2 : (⟨z.re, -z.im⟩ : ℂ) = conj z := Complex.ext (by simp) (by simp)
  dsimp only at h2
  simp only [hg.1, ↓reduceIte] at h2
  rw [hz1, hz2] at h2
  have hpos : 0 < ‖specGap z (conj z)‖ + (1 - s) := by
    rw [QD.Lib.OrbSiteFacts.specGap_conj_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.1]
    linarith [hg.1]
  exact (h2 hpos _ _ (wardPair_conj hW hc0 hc1 hΛ hc hdeg hs0 hs1 hM hH hg.2.1)).1

end QD.M8Distances
