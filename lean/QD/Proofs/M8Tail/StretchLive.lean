module

public import QD.Proofs.M8Tail.Stretch
public import QD.Proofs.M8Tail.LiveSet

/-!
# A reached stretch stays in the live set up to its end (§13.2, plan (c3))

On a stretch `[a, b]` without corrections in `(a, b)`, the comparison path is `H^{(a)}_r = H'_a + Ĥ_r - Ĥ_a`
(`comparisonPath_stretch`). If every right value on `[a, b)` gives a state in a closed set `F` (before a reached time every
clause holds strictly, `mem_liveSet_of_stop`) and `Ĥ` is continuous, then the whole stretch `[a, b]`, its end (the left value at
`b`) included, stays in `F`: the end is a limit of states in `F`. So the exit time of `stretch_ito` is the end of the stretch.
-/

@[expose] public section

open Topology

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The closure step: a continuous path in a closed set on `[a, b)` is in it at `b`. -/
lemma mem_of_Ico {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F) {φ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hφ : ContinuousWithinAt φ (Set.Ico a b) b) (h : ∀ r ∈ Set.Ico a b, φ r ∈ F) : φ b ∈ F := by
  have hb : b ∈ closure (Set.Ico a b) := by
    rw [closure_Ico hab.ne]
    exact ⟨hab.le, le_rfl⟩
  exact closure_minimal (Set.image_subset_iff.2 h) hF (hφ.mem_closure_image hb)

/-- **The stretch from `a` stays in `F` on `[a, b]`.** -/
theorem stretch_mem_live {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hcont : Continuous Hhat) {F : Set (ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ)}
    (hF : IsClosed F) (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a b : ℝ} (hab : a < b)
    (hno : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → a < s' → b ≤ s')
    (hgood : ∀ r ∈ Set.Ico a b, (r, M8.comparisonPath ℓ ℓin Hhat Ytilde r, H₀) ∈ F) :
    ∀ r ∈ Set.Icc a b, (r, M8.comparisonPath ℓ ℓin Hhat Ytilde a + (Hhat r - Hhat a), H₀) ∈ F := by
  have hIco : ∀ r ∈ Set.Ico a b, (r, M8.comparisonPath ℓ ℓin Hhat Ytilde a + (Hhat r - Hhat a), H₀) ∈ F := by
    intro r hr
    rw [← comparisonPath_stretch hL hr.1 fun s' hs' has' => lt_of_lt_of_le hr.2 (hno s' hs' has')]
    exact hgood r hr
  intro r hr
  rcases hr.2.lt_or_eq with h | rfl
  · exact hIco r ⟨hr.1, h⟩
  · refine mem_of_Ico hF hab ?_ hIco
    exact (continuous_id.prodMk ((continuous_const.add (hcont.sub continuous_const)).prodMk
      continuous_const)).continuousWithinAt

end QD.M8Tail
