module

public import QD.Lib.M9FullCore.TailsT
public import QD.Lib.CrudeMono
public import QD.Lib.PosSemidefShift
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools
public import QD.Lib.M9TransportShared

/-!
# Lemma 14.20: the block bounds of the cube from those of subcubes (Step 1)

proof of Lemma 14.20: "Lemma 6.17 … transfers the diagonal, block and profile bounds … to the whole
cube". If the block row at each site `y` of the cube agrees up to `η` with that of a subcube containing `y`, every block of the
cube is at most the subcubes' bound plus `η`, and the lower bound `Im G_{yy} ⪰ c` of the subcubes becomes `c - η`
(`blocks_of_sub`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Block bounds of the cube from subcubes.** -/
theorem blocks_of_sub {B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ} (hB : ∀ y w, 0 ≤ B y w) {η c : ℝ} (hη : 0 < η)
    (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hloc : ∀ y : Λ, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (_ : Λ₂ ⊆ Λ) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ),
      (∀ y' w' : Λ₂, matOpNorm (block G₂ y' w') ≤ B y'.1 w'.1) ∧
      (∀ y' : Λ₂, Matrix.PosSemidef (matImPart (block G₂ y' y') - (c : ℂ) • 1)) ∧ y.1 ∈ Λ₂ ∧
      ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η) :
    (∀ y w : Λ, matOpNorm (block G₁ y w) ≤ B y.1 w.1 + η) ∧
      ∀ y : Λ, Matrix.PosSemidef (matImPart (block G₁ y y) - ((c - η : ℝ) : ℂ) • 1) := by
  have hsplit : ∀ (Λ₂ : Finset (Fin 3 → ℤ)) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (y w : Λ),
      block G₁ y w = block (extendByZero (Λ₁ := Λ) G₂) y w + block (G₁ - extendByZero G₂) y w := fun _ _ _ _ => by
    funext a b
    simp [block]
  constructor
  · intro y w
    obtain ⟨Λ₂, -, G₂, hb, -, hy, hrow⟩ := hloc y
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, hsplit Λ₂ G₂ y w]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_block_le_siteProj_mul _ y w).trans hrow))
    rw [block_extendByZero]
    by_cases hw : w.1 ∈ Λ₂
    · rw [dite_eq_left (show y.1 ∈ Λ₂ ∧ w.1 ∈ Λ₂ from ⟨hy, hw⟩)]
      have := hb ⟨y.1, hy⟩ ⟨w.1, hw⟩
      rwa [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at this
    · rw [dite_eq_right (fun hh => hw hh.2), norm_zero]
      exact hB _ _
  · intro y
    obtain ⟨Λ₂, -, G₂, -, him, hy, hrow⟩ := hloc y
    have hD : ‖block (G₁ - extendByZero G₂) y y‖ ≤ η := (norm_block_le_siteProj_mul _ y y).trans hrow
    have hE : block (extendByZero (Λ₁ := Λ) G₂) y y = block G₂ ⟨y.1, hy⟩ ⟨y.1, hy⟩ := by
      rw [block_extendByZero, dite_eq_left (show y.1 ∈ Λ₂ ∧ y.1 ∈ Λ₂ from ⟨hy, hy⟩)]
    have hP := (QD.Lib.CrudeMono.posSemidef_of_norm_le (QD.Lib.ImaginaryTools.isHermitian_matImPart (block (G₁ - extendByZero G₂) y y))
      hη ((QD.Lib.MatImPart.norm_matImPart_le _).trans hD)).2
    have e : matImPart (block G₁ y y) - ((c - η : ℝ) : ℂ) • 1 =
        (matImPart (block G₂ ⟨y.1, hy⟩ ⟨y.1, hy⟩) - (c : ℂ) • 1) +
          ((η : ℂ) • 1 + matImPart (block (G₁ - extendByZero G₂) y y)) := by
      have h1 := (QD.Lib.M9TransportShared.matImPart_sub_eq (block G₁ y y) (block (extendByZero (Λ₁ := Λ) G₂) y y)).symm
      have h2 : block G₁ y y - block (extendByZero (Λ₁ := Λ) G₂) y y = block (G₁ - extendByZero G₂) y y := by
        funext a b
        simp [block]
      rw [h2, hE] at h1
      rw [← h1]
      push_cast
      rw [sub_smul]
      abel
    rw [e]
    exact (him ⟨y.1, hy⟩).add hP

end QD.Lib.M9FullCore
