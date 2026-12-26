module

public import QD.Proofs.M8Distances.Step3Stop

/-!
# Lemma 13.8, Step 3, Step 3: the start of the stop at a sample of the event

`QD.Lib.M8Stretch.exists_stretchStop` builds the stopped process only once the start state at `s_a` lies in the closed set `F`
at one regular sample `ω_p`. On the event of `CIntervalBound` with `t > c'`, the left side of `t` is reached, so the right side
of `s_a = c'` is unstopped and the start state lies in `F` (`start_mem_of_reachedLeft`, from the same `hF` as
`le_stop_of_reachedLeft`). If the event has no regular sample, it is null (`measure_le_of_sample`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace QD.M8Distances

open QD.Lib.M8Stretch

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}
variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}

/-- **The start state lies in `F`** at a sample whose left side of some `t > s_a` is reached. -/
lemma start_mem_of_reachedLeft {Ω : Type} {What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ} (hL : 1 ≤ ℓin)
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) {sa sb : ℝ≥0}
    (hs0 : M8.startTime ℓin ≤ sa) {F : Set (StateSpace Λ M)}
    (hF : ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g0 : ℕ → Λ → ℂ), sa ≤ u → (u : ℝ) < sb →
      A.IsHermitian → A₀.IsHermitian → M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀ →
      (∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ S (M8.startTime ℓin) (M8.param E ℓ j) (g0 j)) →
      M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar A₀ g0 u A (M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa)) →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F)
    {ω : Ω} {t : ℝ} (hsat : (sa : ℝ) < t) (hsb : (sa : ℝ) < sb)
    (hR : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (hatPath S What ω) (Ytilde ω) (g₀ ω) t) :
    ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) sa : Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath S What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F := by
  have hH : ∀ u, (hatPath S What ω u).IsHermitian := fun u => isHermitian_hermitianBM S What _ ω
  exact hF sa _ _ (g₀ ω) le_rfl hsb (isHermitian_comparisonPath hL hH (hYH ω) sa) (hH _) hR.1 hR.2.1
    (hR.2.2 sa hs0 hsat).2

/-- **An event without regular samples is null**: to bound `P(A)` it suffices to bound it given a sample of `A` off
the null set `N`. -/
lemma measure_le_of_sample {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A N : Set Ω} (hN : P N = 0)
    {x : ENNReal} (h : ∀ ωp ∈ A, ωp ∉ N → P A ≤ x) : P A ≤ x := by
  by_cases hA : ∃ ωp ∈ A, ωp ∉ N
  · obtain ⟨ωp, h1, h2⟩ := hA
    exact h ωp h1 h2
  · have hsub : A ⊆ N := fun ω hω => by
      by_contra h'
      exact hA ⟨ω, hω, h'⟩
    rw [measure_mono_null hsub hN]
    exact bot_le

end QD.M8Distances
