module

public import QD.Proofs.M9Transport.NestedCubes

/-!
# Lemma 14.8: the inward cube `Q`

"Let `Q = Λ_obs` be an inward cube of side `n_obs` with corner `x₀`." The oriented box `orientedBox x₀ σ 0 n_obs`
(`σᵢ = ±1`) is the cube `∏ [uᵢ, uᵢ + n_obs)` with `uᵢ = x₀ᵢ` or `x₀ᵢ - n_obs + 1` (`orientedBox_eq_cube`); its sites are at
`ℓ^∞` distance less than `n_obs`; a cube inside `cube a n` has its corners inside.
-/

@[expose] public section

namespace QD.M9Transport

/-- The corner of the cube `orientedBox x₀ σ 0 nobs`. -/
def obsCorner (x₀ σ : Fin 3 → ℤ) (nobs : ℕ) : Fin 3 → ℤ := fun i =>
  (if σ i = 1 then x₀ i else x₀ i - nobs + 1) - 1

lemma orientedBox_eq_cube {x₀ σ : Fin 3 → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (nobs : ℕ) :
    M8.orientedBox x₀ σ 0 nobs = cube (obsCorner x₀ σ nobs) nobs := by
  ext y
  rw [mem_cube_iff]
  constructor
  · intro hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    intro i
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i)
    unfold obsCorner
    rcases hσ i with h | h <;> simp only [h, ite_true, ite_false, show (-1 : ℤ) ≠ 1 by norm_num, Pi.zero_apply,
      zero_add] <;> omega
  · intro hy
    refine Finset.mem_image.2 ⟨fun i => if σ i = 1 then (y i - x₀ i).toNat else (x₀ i - y i).toNat,
      Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
    · have := hy i
      unfold obsCorner at this
      rw [Finset.mem_range]
      rcases hσ i with h | h <;> simp only [h, ite_true, ite_false, show (-1 : ℤ) ≠ 1 by norm_num] at this ⊢ <;> omega
    · funext i
      have := hy i
      unfold obsCorner at this
      rcases hσ i with h | h <;> simp only [h, ite_true, ite_false, show (-1 : ℤ) ≠ 1 by norm_num, Pi.zero_apply,
        zero_add] at this ⊢ <;> omega

lemma supDist_le_of_mem_cube {b : Fin 3 → ℤ} {w : ℕ} {x y : Fin 3 → ℤ} (hx : x ∈ cube b w) (hy : y ∈ cube b w) :
    supDist x y ≤ w := by
  rw [mem_cube_iff] at hx hy
  unfold supDist
  refine Finset.sup_le fun i _ => ?_
  have := hx i
  have := hy i
  omega

end QD.M9Transport
