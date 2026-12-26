module

public import QD.Defs.M10.Coupling

/-!
# Library: a cube of a given side centred near a given site
-/

@[expose] public section

namespace QD.Lib.CubeCentred

lemma exists_centred (x₀ : Site) (n : ℕ) : ∃ Λ : Finset Site, IsCubeCenteredNear x₀ n Λ := by
  refine ⟨cube (fun i => x₀ i - (((n + 1) / 2 : ℕ) : ℤ)) n, _, rfl, fun i => ?_⟩
  have h1 : 2 * ((n + 1) / 2) ≤ n + 1 ∧ n + 1 ≤ 2 * ((n + 1) / 2) + 1 := by omega
  have h2 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast h1.1
  have h3 : (n : ℝ) + 1 ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1.2
  rw [abs_le]
  push_cast only [Int.cast_sub, Int.cast_natCast]
  constructor <;> linarith

end QD.Lib.CubeCentred
