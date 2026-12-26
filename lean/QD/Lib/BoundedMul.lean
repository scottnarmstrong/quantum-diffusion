module

public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Library: a product of bounded functions is bounded

For functions into a seminormed ring (e.g. the bounded Borel functions `ℝ → ℂ` fed to a functional calculus).
-/

@[expose] public section

namespace QD.Lib.BoundedMul

/-- A product of bounded functions into a seminormed ring is bounded. -/
lemma exists_bound_mul {α R : Type*} [SeminormedRing R] {f g : α → R} (hf : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (hg : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : ∃ C : ℝ, ∀ s, ‖(f * g) s‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨C₁ * C₂, fun s => (norm_mul_le _ _).trans
    (mul_le_mul (h₁ s) (h₂ s) (norm_nonneg _) ((norm_nonneg _).trans (h₁ s)))⟩

end QD.Lib.BoundedMul
