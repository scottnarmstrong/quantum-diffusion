module

public import QD.Lib.RangeOne
public import QD.Lib.InputchangeShared
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Proposition 11.5: the input keeps range one along the continuation

§11 (a Hermitian input supported on the sites and nearest-neighbour bonds) and the proof of Proposition 11.5 (Step 1 needs
Proposition 8.8, whose input has range one). The input moves along real combinations of the directions, each of range one
(`QD.Lib.RangeOne`), so range one persists along the path (`isRangeOne_of_formula`); range one is a closed condition
(`isClosed_rangeSet`), so it can be added to the condition of a stop.
-/

@[expose] public section

open Set
open scoped Matrix

namespace QD.FContinuation

open QD.Lib.InputchangeShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A start of range one moved along real combinations of the directions keeps range one. -/
lemma isRangeOne_of_formula {S : Matrix Λ Λ ℝ} {Z Z₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {v : CubeDirection Λ M → ℝ}
    (h₀ : IsRangeOne Z₀) (h : Z = Z₀ + ∑ ι : CubeDirection Λ M, (v ι : ℂ) • direction S ι) : IsRangeOne Z := by
  rw [h]
  exact isRangeOne_add h₀ (QD.Lib.RangeOne.isRangeOne_sum_direction S v)

/-- The inputs of range one, in the space of (time, input, start input). -/
def rangeSet (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) :
    Set (ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ)) :=
  {p | IsRangeOne (Matrix.of p.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)}

lemma isClosed_rangeSet : IsClosed (rangeSet Λ M) := by
  have e : rangeSet Λ M = ⋂ x : Λ, ⋂ y : Λ, ⋂ a : Fin M, ⋂ b : Fin M,
      {p | x ≠ y → ¬ IsNNBond x.1 y.1 → p.2.1 (x, a) (y, b) = 0} := by
    ext p
    simp only [rangeSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h x y a b hxy hnn
      exact congrFun (congrFun (h x y hxy hnn) a) b
    · intro h x y hxy hnn
      ext a b
      exact h x y a b hxy hnn
  rw [e]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun a => isClosed_iInter fun b => ?_
  by_cases hc : x ≠ y ∧ ¬ IsNNBond x.1 y.1
  · have e2 : {p : ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) |
        x ≠ y → ¬ IsNNBond x.1 y.1 → p.2.1 (x, a) (y, b) = 0} = {p | p.2.1 (x, a) (y, b) = 0} := by
      ext p
      simp only [mem_ofPred_eq]
      exact ⟨fun h => h hc.1 hc.2, fun h _ _ => h⟩
    rw [e2]
    exact isClosed_eq ((continuous_apply (y, b)).comp ((continuous_apply (x, a)).comp
      (continuous_fst.comp continuous_snd))) continuous_const
  · have e2 : {p : ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) |
        x ≠ y → ¬ IsNNBond x.1 y.1 → p.2.1 (x, a) (y, b) = 0} = univ := by
      ext p
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hc
    rw [e2]
    exact isClosed_univ

end QD.FContinuation
