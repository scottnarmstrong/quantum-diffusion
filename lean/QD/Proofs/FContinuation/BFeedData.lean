module

public import QD.Proofs.FContinuation.BErrUnionWard
public import QD.Proofs.FContinuation.BStep1Inc

/-!
# Proposition 11.5, part (b): the state of Steps 1–2 is the data of the statement

§11.2 (the state `(v, 𝒴)` of a pair) and the proof of Proposition 11.5. Steps 1–2 read the state
`p_t = contPoint S t s' G₁ G₂` on the selected resolvents `G₁ = G(ζ₁)`, `G₂ = G(ζ₂)^*` (or `G(ζ₂)` for equal signs). Where the
selected trace fields are the trace fields `g` of the statement and solve (5.1), the state is
`(v, 𝒴(s' - t)X)` with `v = (g₁ - conj g₂)/(2i)` and `X = 𝒳(G(z₁), G(z₂)^*)` (`contPoint_sel_eq`), the data of `bErr`. The
increments of Step 1 for `K = Unit` give the change of `Φ(p)` between two times outside the event of the one group
(`prob_unit`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.FContinuation

open QD.Lib.FContState

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- On the branch of Proposition 5.1 the trace field solves (5.1). -/
lemma solves_of_stabBranch {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hb : M4.IsStabilityBranch H S t z g) : SolvesShifted H S t z g := by
  rcases hb with h | h
  · exact h.2.1
  · exact solves_of_branch (Or.inr h) h.1

/-- The site traces of the resolvent of a solution are its trace field. -/
lemma siteTraces_of_solves {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : SolvesShifted H S t z g) : siteTraces (shiftedResolvent H S t z g) = g :=
  funext fun x => (h.2 x).symm

/-- **The state of the opposite-sign pair is the data of the statement.** -/
lemma contPoint_sel_eq {c : Cond} {t s' : ℝ} {z₁ z₂ : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : Λ → ℂ}
    (e₁ : selF c t z₁ H = g₁) (e₂ : selF c t z₂ H = g₂) (h₁ : SolvesShifted H (walkMatrix c Λ) t z₁ g₁)
    (h₂ : SolvesShifted H (walkMatrix c Λ) t z₂ g₂) :
    M7.contPoint (walkMatrix c Λ) t s' (selR c t z₁ H) (selR c t z₂ H)ᴴ =
      (traceGap g₁ (fun x => conj (g₂ x)), Matrix.of.symm (continuation (walkMatrix c Λ) (s' - t)
        (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ g₁) (shiftedResolvent H (walkMatrix c Λ) t z₂ g₂)ᴴ))) := by
  unfold selR
  rw [e₁, e₂, M7.contPoint, QD.Lib.siteTraces_conjTranspose, siteTraces_of_solves h₁, siteTraces_of_solves h₂]
  rfl

/-- The continued data of the equal-sign pair is that of the statement. -/
lemma contPoint_sel_snd {c : Cond} {t s' : ℝ} {z₁ z₂ : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : Λ → ℂ}
    (e₁ : selF c t z₁ H = g₁) (e₂ : selF c t z₂ H = g₂) :
    (M7.contPoint (walkMatrix c Λ) t s' (selR c t z₁ H) (selR c t z₂ H)).2 =
      Matrix.of.symm (continuation (walkMatrix c Λ) (s' - t)
        (twoRes (shiftedResolvent H (walkMatrix c Λ) t z₁ g₁) (shiftedResolvent H (walkMatrix c Λ) t z₂ g₂))) := by
  unfold selR
  rw [e₁, e₂]
  rfl

/-- `linMap` at two states: `r` times the change of the continued data. -/
lemma linMap_sub (r : ℝ) (p₂ p₁ : (Λ → ℂ) × (Λ → Λ → ℂ)) :
    Matrix.of (linMap Λ r p₂) - Matrix.of (linMap Λ r p₁) = ((r : ℝ) : ℂ) • (Matrix.of p₂.2 - Matrix.of p₁.2) := by
  rw [linMap_apply, linMap_apply, smul_sub]

/-- **One group of Step 1** (`K = Unit`): outside the event of the group and a null set, the change of `F` between two times of
`[s_a, σ']` is at most `b`. -/
lemma prob_unit {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {I : Unit → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    {F : ℝ≥0 → Ω → Matrix Λ Λ ℂ} {sa : ℝ≥0} {σ' : Ω → ℝ≥0} {b pr : ℝ} {A : Set Ω}
    (hbig : P (A ∩ incBig b sa σ' (I ())) ≤ ENNReal.ofReal pr * P A)
    (hsum : ∀ᵐ ω ∂P, ∀ t, sa ≤ t → t ≤ σ' ω → ∑ k, I k t ω = F t ω - F sa ω) :
    P (A ∩ {ω | ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ σ' ω ∧ b < matOpNorm (F s₂ ω - F s₁ ω)}) ≤
      ENNReal.ofReal pr * P A := by
  have hnull : P {ω | ¬ ∀ t, sa ≤ t → t ≤ σ' ω → ∑ k, I k t ω = F t ω - F sa ω} = 0 := ae_iff.1 hsum
  refine le_trans (measure_mono (t := A ∩ incBig b sa σ' (I ()) ∪
    {ω | ¬ ∀ t, sa ≤ t → t ≤ σ' ω → ∑ k, I k t ω = F t ω - F sa ω}) ?_) ?_
  · rintro ω ⟨hωA, s₁, s₂, h1, h2, h3, h4⟩
    by_cases hω : ∀ t, sa ≤ t → t ≤ σ' ω → ∑ k, I k t ω = F t ω - F sa ω
    · refine Or.inl ⟨hωA, s₁, s₂, h1, h2, h3, ?_⟩
      have e₁ := hω s₁ h1 (h2.trans h3)
      have e₂ := hω s₂ (h1.trans h2) h3
      rw [Fintype.sum_unique] at e₁ e₂
      have e : I () s₂ ω - I () s₁ ω = F s₂ ω - F s₁ ω := by
        rw [e₁, e₂]
        abel
      rwa [e]
    · exact Or.inr hω
  · refine (measure_union_le _ _).trans ?_
    rw [hnull, add_zero]
    exact hbig

end QD.FContinuation
