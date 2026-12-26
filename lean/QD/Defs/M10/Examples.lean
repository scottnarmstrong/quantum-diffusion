module

public import QD.Defs.M10.Coupling
public import QD.Defs.M10.Strip

/-!
# Examples for the definitions of §15 (`QD/Defs/M10`)

Each definition is exhibited on a small object. The lattice matrix with zero paths is zero; the cube of side one centred at the
origin is `cube (-1) 1 = {0}`. The strip bounds are exhibited with no orbitals (`M = 0`,
where all blocks are empty) and the zero calculus (weak: the bounds are not tested on nonzero blocks); the base bounds on
the empty energy interval (vacuous).
-/

@[expose] public section

open scoped NNReal ComplexOrder

namespace QD

example (c : Cond) (s : ℝ≥0) : latticeBM (M := 2) (Ω := Unit) c (fun _ _ _ => 0) s () = 0 := by
  funext a b
  simp [latticeBM]

example (CD : ℝ) (M : ℕ) : cutBound CD 1 M = CD := by simp [cutBound]

example (Λ : Finset Site) : extendCubeVec (M := 1) (Λ := Λ) 0 = 0 := by simp [extendCubeVec]

example (Λ : Finset Site) : restrictToCube (M := 1) Λ 0 = 0 := by
  funext p
  simp [restrictToCube]

example : cubeCenteredAt 0 1 = cube (-1) 1 := by
  simp [cubeCenteredAt]
  rfl

example : IsCubeCenteredNear 0 1 (cube (-1) 1) := ⟨-1, rfl, fun i => by norm_num⟩

example : etaOf 1 = 1 := by simp [etaOf]

example : (0 : Site) ∈ boxAround 0 0 := by simp [boxAround, supDist]

example : StripBounds (M := 0) (fun _ => 0) Set.univ 1 1 0 1 0 := by
  intro E _ η _ _ x' _ y
  have h0 : ∀ A : Matrix (Fin 0) (Fin 0) ℂ, matOpNorm A = 0 := fun A => by
    rw [Subsingleton.elim A 0, matOpNorm, map_zero, norm_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> (try simp only [h0]) <;> try norm_num [Real.one_rpow]
  rw [Subsingleton.elim (matImPart _ - _) 0]
  exact Matrix.PosSemidef.zero

example (Φ : (ℝ → ℂ) → Hil 1 →L[ℂ] Hil 1) : StripBoundsBase Φ ∅ 1 1 1 1 1 0 := by
  intro E hE
  exact absurd hE (Set.notMem_empty E)

end QD
