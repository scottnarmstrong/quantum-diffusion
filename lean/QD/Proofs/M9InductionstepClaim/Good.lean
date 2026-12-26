module

public import QD.Defs.M9.Event
public import QD.Proofs.M9InductionstepClaim.Numeric

/-!
# Claim `M9InductionstepClaim`: `Good` on the event

proof of Theorem 3.3: on the event of Section 14.15, (G1)–(G2) are clauses of the event (with
(14.33) inside `𝖺_j`), (G3) is Lemma 14.21 at level zero and (14.40) at positive levels, (G4) is
Lemma 14.22 and (G5)–(G6) are Lemma 14.23. The failure set of `Good` lies in the failure set of the event union the
event without the conclusions of Lemma 14.22.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace QD.M9InductionstepClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- (G2) is monotone in the bound. -/
lemma regularG2_mono {S : Matrix Λ Λ ℝ} {Cemp J E a a' : ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : RegularG2 S Cemp J E a H' g) (ha : a ≤ a') : RegularG2 S Cemp J E a' H' g := fun Q hQ hb =>
  let ⟨h1, h2, h3⟩ := h Q hQ hb
  ⟨h1.trans ha, h2.trans ha, h3.trans ha⟩

/-- `Good` from the event clauses, given (G3), (G4) and (G5)–(G6) for every branch satisfying them. -/
lemma good_of_event [Nonempty Λ] {S : Matrix Λ Λ ℝ} {p : M9.Params} {Cpr Cemp CG J a e a' e' C ε N : ℝ} {n j : ℕ}
    {E : ℝ} {𝒢 : Finpartition Λ} {Z : List ℂ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hev : M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N H') (ha : a ≤ a')
    (hrest : ∀ g : Λ → ℂ, H'.IsHermitian → IsRangeOne H' → IsPositiveBranch H' S (timeOf J) E g →
      (if j = 0 then M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N H' g
        else M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N H' g) →
      ∀ gZ : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H' S (timeOf J) z (gZ z)) →
        M9ExtraClauses S p Cpr J n E 𝒢 Z C ε N H' g gZ →
        relNorm (realU S (cellAverage 𝒢) (timeOf J) E g)
            (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g) -
              realU S (cellAverage 𝒢) (timeOf J) E g) ≤ ENNReal.ofReal e' ∧
        relNorm (realU S (cellAverage 𝒢) (timeOf J) E g)
            (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g) -
              (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g))ᵀ) ≤
          ENNReal.ofReal (CG * J ^ (-(3 * p.γ₃))) ∧
        GoodClauses S Cpr p.ν₀ Cemp p.q₀ CG J E 𝒢 Z H' g gZ) :
    Good S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG J E 𝒢 Z a' e' H' := by
  obtain ⟨hH, hR, g, hg, hcl, gZ, hgZ, hex⟩ := hev
  have hreal : M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H' g := by
    split_ifs at hcl
    · exact hcl.1
    · exact hcl.1
  obtain ⟨h3, h4, hgood⟩ := hrest g hH hR hg hcl gZ hgZ hex
  obtain ⟨g1, g2, hunit, -⟩ := hreal
  exact ⟨hH, hR, g, hg, ⟨g1, regularG2_mono g2 ha, hunit, h3, h4⟩, gZ, hgZ, hgood⟩

/-- (G3) at level `j`: Lemma 14.21 (through the event) at level zero, (14.40) at positive levels. -/
lemma g3_le {r : ℝ≥0∞} {B Ce Crr γ₃ : ℝ} (hB : 1 ≤ B) (hγ : 0 ≤ γ₃) (hBγ : B * γ₃ ≤ 0.1) (hγ2 : γ₃ ≤ 0.2)
    (hCe : 3 * max Crr 0 ≤ Ce) (j : ℕ) (h0 : j = 0 → r ≤ ENNReal.ofReal (2 * (M : ℝ) ^ (-Numbers.initialErrorExp)))
    (h1 : 1 ≤ j → r ≤ ENNReal.ofReal (errorBoundE M B Ce γ₃ (j - 1) +
      Crr * (lengthJ M B (j - 1) ^ (-0.1 : ℝ) + lengthJ M B j ^ (-0.2 : ℝ) +
        Real.log (lengthJ M B j) ^ (-Numbers.gluingIncrementExp) + lengthJ M B j ^ (-(3 * γ₃))))) :
    r ≤ ENNReal.ofReal (errorBoundE M B Ce γ₃ j) := by
  rcases j with _ | k
  · refine (h0 rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    simp [errorBoundE]
  · have h := h1 (Nat.succ_pos k)
    rw [Nat.add_sub_cancel] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (ej_le hB hγ hBγ hγ2 hCe k))

/-- The failure set of `good` is covered by the failure set of the event and the event without the conclusions. -/
lemma measure_bad_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (good ev concl : Ω → Prop) (x y : ℝ)
    (hev : P {ω | ¬ ev ω} ≤ ENNReal.ofReal x) (hc : P {ω | ev ω ∧ ¬ concl ω} ≤ ENNReal.ofReal y)
    (h : ∀ ω, ev ω → concl ω → good ω) : P {ω | ¬ good ω} ≤ ENNReal.ofReal x + ENNReal.ofReal y := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hev hc))
  by_cases he : ev ω
  · exact Or.inr ⟨he, fun hc' => hω (h ω he hc')⟩
  · exact Or.inl he

end QD.M9InductionstepClaim
