module

public import QD.Defs.M1.Lattice

/-!
# Library: the sup distance in a cube of side `n` is at most `n`
-/

public section

namespace QD.Lib.CubeDist

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The `ℓ^∞` diameter of a cube of side `n` is at most `n`. -/
lemma supDist_le_of_cube {n : ℕ} (hΛ : IsCubeOfSide Λ n) (x y : Λ) : (supDist x.1 y.1 : ℝ) ≤ n := by
  obtain ⟨a, ha⟩ := hΛ
  have hx : x.1 ∈ cube a n := ha ▸ x.2
  have hy : y.1 ∈ cube a n := ha ▸ y.2
  rw [cube, box, Finset.mem_Icc] at hx hy
  have h : supDist x.1 y.1 ≤ n := Finset.sup_le fun i _ => by
    have h1 := hx.1 i
    have h2 := hx.2 i
    have h3 := hy.1 i
    have h4 := hy.2 i
    simp only at h1 h2 h3 h4
    omega
  exact_mod_cast h

end QD.Lib.CubeDist
