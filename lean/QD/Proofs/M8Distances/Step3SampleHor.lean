module

public import QD.Proofs.M8Distances.Step3Sample
public import QD.Lib.DistChain

/-!
# Lemma 13.8, Step 3, Step 3 (deterministic part): the failure of the `distOpp` bound at a horizon

`distOpp_cases`: at a horizon `s₁` (both continuation factors units, upper solutions at `c₀` and `t`), if `distOpp` exceeds
`T ≥ (1 + C)δ + β_Y + β_C` (`C` of `distOpp_horizon_le`), then a diagonal block change exceeds `δ`, or the rescaled increment
`‖h₀⁻²(𝒴_t - 𝒴_{c₀})‖` of the conjugate continued pair (the event of `cont_tail` with `l = true`) exceeds `β_Y`, or the relative
norm of the `C°` increment (`circ_tail`, `circLoc_tail`) exceeds `β_C`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Distances

/-- **The failure of the `distOpp` bound at a horizon**. See the module docstring. -/
theorem distOpp_cases (hSums : QD.M1Sums.Stmt) (hW : QD.WardPairClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ M : ℕ, 0 < M →
    ∀ (H' H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H'.IsHermitian → H.IsHermitian →
    ∀ (c₀ t s₁ : ℝ), 0 ≤ c₀ → c₀ ≤ s₁ → 0 ≤ t → t ≤ s₁ → s₁ ≤ 1 →
    ∀ g' g : Λ → ℂ, IsUpperSolution H' (walkMatrix c Λ) c₀ ⟨E, η⟩ g' → IsUpperSolution H (walkMatrix c Λ) t ⟨E, η⟩ g →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G' := shiftedResolvent H' S c₀ z g'
    let G := shiftedResolvent H S t z g
    IsUnit (1 - ((s₁ - c₀ : ℝ) : ℂ) • (twoRes G' G'ᴴ * cplx S)) →
    IsUnit (1 - ((s₁ - t : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) →
    ∀ δ βY βC T h₀ : ℝ, 0 ≤ δ → 0 ≤ βY → 0 ≤ βC → (1 + C) * δ + βY + βC ≤ T → 0 < h₀ →
      h₀ ≤ heightLength (1 - s₁) η →
    ENNReal.ofReal T < distOpp S 𝒬 (1 - s₁) Δ vs (traceGap g' (fun x => conj (g' x)))
        (continuation S (s₁ - c₀) (twoRes G' G'ᴴ)) (traceGap g (fun x => conj (g x)))
        (continuation S (s₁ - t) (twoRes G Gᴴ)) →
    (∃ x : Λ, δ < matOpNorm (block (G - G') x x)) ∨
      βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t) (twoRes G Gᴴ) -
        continuation S (s₁ - c₀) (twoRes G' G'ᴴ))) ∨
      ENNReal.ofReal βC < relNorm (energyForm S (1 - s₁) η)
        (Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S t s₁ G Gᴴ)) -
          Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S c₀ s₁ G' G'ᴴ))) := by
  obtain ⟨C, hC, hD⟩ := distOpp_horizon_le hSums hW hc0 hc1 ha hab hb
  refine ⟨C, hC, fun Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM H' H hH' hH c₀ t s₁ hc₀ hc₀s ht hts hs₁ g' g hg' hg => ?_⟩
  intro S 𝒬 z Δ vs G' G hu' hu δ βY βC T h₀ hδ hβY hβC hT hh₀ hh hlt
  by_cases hdiag : ∃ x : Λ, δ < matOpNorm (block (G - G') x x)
  · exact Or.inl hdiag
  refine Or.inr ?_
  have hdiag' : ∀ x : Λ, matOpNorm (block (G - G') x x) ≤ δ := fun x => not_lt.1 fun h => hdiag ⟨x, h⟩
  have hd := hD Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM H' H hH' hH c₀ t s₁ hc₀ hc₀s ht hts hs₁ g' g hg' hg hu' hu δ hδ
    hdiag'
  have hpos : 0 < 1 - s₁ + η := by linarith
  rcases lt_of_three_le (by positivity) hβY hβC hT hd hlt with h | h | h
  · exact absurd h (lt_irrefl _)
  · exact Or.inl (h.trans_le (tau_mul_le_smul hpos hh₀ hh _ _))
  · exact Or.inr (by rwa [QD.Lib.relNorm_sub_comm] at h)

end QD.M8Distances
