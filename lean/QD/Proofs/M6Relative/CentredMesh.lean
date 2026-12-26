module

public import QD.Statements.M2.M2Mesh
public import QD.Lib.RelNorm
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Lemma 10.7, Step 5: from the next mesh horizon down to the time reached (proof of Lemma 10.7)

"For a time reached in the interval use the next mesh point as horizon … In both expressions being compared, vary only the horizon
down to that time, keeping their respective data fixed. The derivatives in the horizon … are bounded by a fixed power of `n+M` …
Lemma 6.15 with `a = η` therefore allows an error at most `M^{-2}`." For two matrix functions `F₁, F₂` of the horizon with
derivatives bounded by `K` on `[s, s']` (`s'` the next mesh point) and a difference with zero sums, Lemma 6.15 turns a bound `β` on
the relative norm of the difference at `s'` into `(1 + Cn²δ)β + 2(1 + Cn²)Kδ` at `s`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M6Relative

/-- **Step 5**: Lemma 6.15 for the difference of two functions of the horizon with bounded derivatives. -/
theorem relNorm_sub_le_of_mesh (hMesh : QD.M2Mesh.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ (a δ sIn sFin : ℝ), 0 ≤ a → 0 < δ → 0 ≤ sIn → sIn < sFin → sFin ≤ 1 → 0 < a + 1 - sFin →
    ∀ 𝒩 : Finset ℝ, IsHorizonMesh δ sIn sFin 𝒩 →
    ∀ s : ℝ, sIn ≤ s → s ≤ sFin →
    ∀ (F₁ F₂ : ℝ → Matrix Λ Λ ℂ) (β K : ℝ), 0 ≤ β → 0 ≤ K →
      (∀ F ∈ [F₁, F₂], ∀ σ ∈ Set.Icc s (nextHorizon 𝒩 s), ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun t => (F t : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) (Set.Icc s (nextHorizon 𝒩 s)) σ ∧
          matOpNorm D ≤ K) →
      (∀ σ ∈ Set.Icc s (nextHorizon 𝒩 s), HasZeroSums (F₁ σ - F₂ σ)) →
      relNorm (energyForm (walkMatrix cd Λ) (1 - nextHorizon 𝒩 s) a)
          (F₁ (nextHorizon 𝒩 s) - F₂ (nextHorizon 𝒩 s)) ≤ ENNReal.ofReal β →
      nextHorizon 𝒩 s ≤ s + δ ∧
      relNorm (energyForm (walkMatrix cd Λ) (1 - s) a) (F₁ s - F₂ s) ≤
        ENNReal.ofReal ((1 + C * n ^ 2 * δ) * β + (1 + C * n ^ 2) * (2 * K) * δ) := by
  obtain ⟨C, hC, hM⟩ := hMesh cstar hc0 hc1
  refine ⟨C, hC, fun n Λ hΛ cd hcd hdeg a δ sIn sFin ha hδ hsIn hsF hsF1 haF 𝒩 h𝒩 s hs1 hs2 F₁ F₂ β K hβ hK hder hzero
    hnext => ?_⟩
  set I := Set.Icc s (nextHorizon 𝒩 s) with hI
  have h₁ := hder F₁ (by simp)
  have h₂ := hder F₂ (by simp)
  classical
  let D' : ℝ → Matrix Λ Λ ℂ := fun σ =>
    if hσ : σ ∈ I then (h₁ σ hσ).choose - (h₂ σ hσ).choose else 0
  have hD : ∀ σ ∈ I, HasDerivWithinAt (fun t => ((F₁ t - F₂ t : Matrix Λ Λ ℂ) : Λ → Λ → ℂ)) (D' σ : Λ → Λ → ℂ) I σ := by
    intro σ hσ
    have e : D' σ = (h₁ σ hσ).choose - (h₂ σ hσ).choose := by simp only [D', hσ, dite_true]
    rw [e]
    have key : ∀ (f g : ℝ → Λ → Λ → ℂ) (f' g' : Λ → Λ → ℂ), HasDerivWithinAt f f' I σ → HasDerivWithinAt g g' I σ →
        HasDerivWithinAt (fun t => f t - g t) (f' - g') I σ := fun f g f' g' hf hg => hf.sub hg
    exact key _ _ _ _ (h₁ σ hσ).choose_spec.1 (h₂ σ hσ).choose_spec.1
  have hK2 : ∀ σ ∈ I, matOpNorm (D' σ) ≤ 2 * K := by
    intro σ hσ
    have e : D' σ = (h₁ σ hσ).choose - (h₂ σ hσ).choose := by simp only [D', hσ, dite_true]
    rw [e]
    refine (QD.Lib.RelNorm.matOpNorm_sub_le _ _).trans ?_
    linarith [(h₁ σ hσ).choose_spec.2, (h₂ σ hσ).choose_spec.2]
  obtain ⟨hn, hrel, -⟩ := hM n Λ hΛ cd hcd hdeg a δ sIn sFin ha hδ hsIn hsF hsF1 haF 𝒩 h𝒩 s hs1 hs2
    (fun t => F₁ t - F₂ t) D' β (2 * K) hβ (by linarith) hD hK2
  exact ⟨hn, hrel hzero hnext⟩

end QD.M6Relative
