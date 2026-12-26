module

public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import QD.Defs.M1.Matrices
public import QD.Proofs.M5Directions.Eig

/-!
# The setting of Proposition 9.2

The standard deviations `√v` of the block law, the count (9.28) on a triple of sites, and the elementary passage from an
ordered eigenvalue to a count.
-/

@[expose] public section

open scoped Matrix

namespace QD.M5Directions

/-- The count of (9.28) on a set `𝒜` of sites: `λ_{⌈2.25M⌉}((Im 𝒴)_{𝒜𝒜}) ≥ e^{-100b}`, as a count. -/
def TripleCount {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} (z : ℂ) (b : ℝ)
    (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (A : Finset σ) : Prop :=
  ⌈(9 / 4 : ℝ) * M⌉₊ ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) (orbitalsOf M A)) (Real.exp (-(100 * b)))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An ordered eigenvalue `≥ t` gives a count `≥` its index. -/
lemma le_count_of_le_eigDesc {A : Matrix n n ℂ} (hA : A.IsHermitian) {t : ℝ} {j : ℕ} (hj : j ≤ Fintype.card n)
    (h : t ≤ eigDesc A j) : j ≤ eigCountAtLeast A t := by
  classical
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · omega
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  unfold eigCountAtLeast
  have hsub : Finset.range (k + 1) ⊆ (Finset.range (Fintype.card n)).filter fun i => t ≤ eigDesc A (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, h.trans ?_⟩
    rw [eigDesc_succ_eq hA i (by omega), eigDesc_succ_eq hA k (by omega)]
    exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))
  simpa using Finset.card_le_card hsub

end QD.M5Directions
