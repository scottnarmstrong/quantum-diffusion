module

public import QD.Proofs.M6Relative.GenericCuts
public import QD.Proofs.M6Relative.GenericGeom

/-!
# Lemma 10.7, Step 3 (generic): the cut coefficients of a box from the localization of every root (proof of Lemma 10.7)

"The coefficients from a single group are supported, up to an error `W^{-N_0}`, within distance `Cr(1 + log W)^C` of its chosen
site in both indices."

`cuts_of_near`: if every noise coefficient and root drift of a root is `LocNear D₁ ε₁` (the localization at `W = M`) and
`LocNear D₂ ε₂` (at `W = n + M`) of its site, and the `D_j`-ball of the site of every root of the box `b` lies in `U_j b`, then
the middle cut has variance `≤ #(directions) (2ε₁)²` and drift `≤ #(roots) 2ε₁`, the outer cut the same with `ε₂`: the cut
part of the `hco` of `horizon_run`. `cell_cuts`: the same for the cells of side `ℓ` (`GenericGeom.lean`), `U_j = cellBox ℓ D_j`,
with the counts `≤ 5M²·4ℓ³` directions and `≤ 4ℓ³` roots.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Every direction lies in the direction set of its root. -/
lemma mem_directionSet_root (ι : CubeDirection Λ M) : ι ∈ M7.directionSet ι.root := by
  simp [M7.directionSet]

/-- **The cut coefficients of a box** from the localization of the coefficients of every root at two scales. -/
theorem cuts_of_near {β : Type*} [DecidableEq β] (box : Root Λ → β) (U₁ U₂ : β → Finset (Fin 3 → ℤ))
    (hU : ∀ b, U₁ b ⊆ U₂ b) (N : CubeDirection Λ M → Matrix Λ Λ ℂ) (R : Root Λ → Matrix Λ Λ ℂ) {D₁ D₂ ε₁ ε₂ : ℝ}
    (hg₁ : ∀ r b, box r = b → ∀ x : Fin 3 → ℤ, (supDist x r.site.1 : ℝ) ≤ D₁ → x ∈ U₁ b)
    (hg₂ : ∀ r b, box r = b → ∀ x : Fin 3 → ℤ, (supDist x r.site.1 : ℝ) ≤ D₂ → x ∈ U₂ b)
    (h₁ : ∀ r, (∀ ι ∈ M7.directionSet r, LocNear D₁ ε₁ r.site.1 (N ι)) ∧ LocNear D₁ ε₁ r.site.1 (R r))
    (h₂ : ∀ r, (∀ ι ∈ M7.directionSet r, LocNear D₂ ε₂ r.site.1 (N ι)) ∧ LocNear D₂ ε₂ r.site.1 (R r)) (b : β) :
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (midCut (U₁ b) (U₂ b)
        (if box ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      (Finset.univ.filter fun ι : CubeDirection Λ M => box ι.root = b).card * (2 * ε₁) ^ 2 ∧
    ‖(Matrix.of (midCut (U₁ b) (U₂ b) (∑ r ∈ Finset.univ.filter (fun r => box r = b), Matrix.of.symm (R r))) :
        Matrix Λ Λ ℂ)‖ ≤ (Finset.univ.filter fun r : Root Λ => box r = b).card * (2 * ε₁) ∧
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (outCut (U₂ b)
        (if box ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      (Finset.univ.filter fun ι : CubeDirection Λ M => box ι.root = b).card * (2 * ε₂) ^ 2 ∧
    ‖(Matrix.of (outCut (U₂ b) (∑ r ∈ Finset.univ.filter (fun r => box r = b), Matrix.of.symm (R r))) :
        Matrix Λ Λ ℂ)‖ ≤ (Finset.univ.filter fun r : Root Λ => box r = b).card * (2 * ε₂) := by
  have m := cut_coeff_le box (midCut (U₁ b) (U₂ b)) b (fun ι => Matrix.of.symm (N ι)) (fun r => Matrix.of.symm (R r))
    (fun ι hι => midCut_le_of_near (hU b) (hg₁ _ b hι) ((h₁ ι.root).1 ι (mem_directionSet_root ι)))
    (fun r hr => midCut_le_of_near (hU b) (hg₁ r b hr) (h₁ r).2)
  have o := cut_coeff_le box (outCut (U₂ b)) b (fun ι => Matrix.of.symm (N ι)) (fun r => Matrix.of.symm (R r))
    (fun ι hι => outCut_le_of_near (hg₂ _ b hι) ((h₂ ι.root).1 ι (mem_directionSet_root ι)))
    (fun r hr => outCut_le_of_near (hg₂ r b hr) (h₂ r).2)
  exact ⟨m.1, m.2, o.1, o.2⟩

/-- **The cut coefficients of a cell** of side `ℓ`, `U_j = cellBox ℓ D_j`, with the counts of directions and roots. -/
theorem cell_cuts {ℓ : ℕ} (hℓ : 0 < ℓ) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (N : CubeDirection Λ M → Matrix Λ Λ ℂ)
    (R : Root Λ → Matrix Λ Λ ℂ) {L₁ L₂ ε₁ ε₂ : ℝ} (hL₁ : L₁ ≤ D₁) (hL₂ : L₂ ≤ D₂) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h₁ : ∀ r, (∀ ι ∈ M7.directionSet r, LocNear L₁ ε₁ r.site.1 (N ι)) ∧ LocNear L₁ ε₁ r.site.1 (R r))
    (h₂ : ∀ r, (∀ ι ∈ M7.directionSet r, LocNear L₂ ε₂ r.site.1 (N ι)) ∧ LocNear L₂ ε₂ r.site.1 (R r))
    (b : Cell Λ ℓ) :
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
        (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * ε₁) ^ 2 ∧
    ‖(Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * ε₁) ∧
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (outCut (cellBox ℓ D₂ b.1)
        (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * ε₂) ^ 2 ∧
    ‖(Matrix.of (outCut (cellBox ℓ D₂ b.1)
        (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
      4 * ℓ ^ 3 * (2 * ε₂) := by
  have h := cuts_of_near (rootCell ℓ) (fun b : Cell Λ ℓ => cellBox ℓ D₁ b.1) (fun b => cellBox ℓ D₂ b.1)
    (fun b => cellBox_mono ℓ hD _) N R
    (fun r b hr x hx => near_rootCell hℓ D₁ hr x (hx.trans hL₁))
    (fun r b hr x hx => near_rootCell hℓ D₂ hr x (hx.trans hL₂)) h₁ h₂ b
  have cd : ((Finset.univ.filter fun ι : CubeDirection Λ M => rootCell ℓ ι.root = b).card : ℝ) ≤
      5 * M ^ 2 * (4 * ℓ ^ 3) := by exact_mod_cast card_dirCell_le hℓ b
  have cr : ((Finset.univ.filter fun r : Root Λ => rootCell ℓ r = b).card : ℝ) ≤ 4 * ℓ ^ 3 := by
    exact_mod_cast card_rootCell_le hℓ b
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right cd (by positivity)),
    h.2.1.trans (mul_le_mul_of_nonneg_right cr (by positivity)),
    h.2.2.1.trans (mul_le_mul_of_nonneg_right cd (by positivity)),
    h.2.2.2.trans (mul_le_mul_of_nonneg_right cr (by positivity))⟩

end QD.M6Relative
