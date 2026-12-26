module

public import QD.Statements.M10.CsImGClaim
public import QD.Statements.M10.M10Density
public import QD.Statements.M10.BoundaryAsClaim
public import QD.Lib.SchattenNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Claim `CsImGClaim` (§15.3): Cauchy–Schwarz for the boundary form

The boundary form `[Im G](E+i0)` on the two sites `x, y` is positive semidefinite (Lemma 15.6), hence a Gram matrix
`C^* C`; its blocks are products of the columns of `C` over the two sites, and `‖F^* G‖² ≤ ‖F^* F‖ ‖G^* G‖`. The existence of
the boundary blocks is also a clause of Lemma 15.6, so `BoundaryAsClaim` is not used.
-/

public section

open MeasureTheory Matrix UnboundedSpectral
open scoped NNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.CsImGClaim

/-- **Cauchy–Schwarz for the blocks of a positive semidefinite matrix**: the squared operator norm of the block `(f, g)` is at
most the product of the operator norms of the blocks `(f, f)` and `(g, g)`. -/
lemma sq_norm_submatrix_le {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (f : α → ι) (g : β → ι) :
    ‖A.submatrix f g‖ ^ 2 ≤ ‖A.submatrix f f‖ * ‖A.submatrix g g‖ := by
  obtain ⟨C, rfl⟩ := QD.Lib.SchattenNorm.exists_eq_conjTranspose_mul_self hA
  simp only [submatrix_mul _ _ _ id _ Function.bijective_id, ← conjTranspose_submatrix,
    l2_opNorm_conjTranspose_mul_self]
  have h : ‖(C.submatrix id f)ᴴ * C.submatrix id g‖ ≤ ‖C.submatrix id f‖ * ‖C.submatrix id g‖ :=
    (l2_opNorm_mul _ _).trans_eq (by rw [l2_opNorm_conjTranspose])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

/-- **Claim `CsImGClaim`**, §15.3. -/
theorem proof : QD.M10Density.Stmt → QD.BoundaryAsClaim.Stmt → QD.CsImGClaim.Stmt := by
  intro hdens _ cstar h0 h1 a a' b' b ha haa hab hbb hb
  obtain ⟨M₀, H⟩ := hdens cstar h0 h1 a a' b' b ha haa hab hbb hb
  refine ⟨M₀, fun M hM cf hcf hdeg Ω mΩ P ℱ W hW => ?_⟩
  filter_upwards [H M hM cf hcf hdeg Ω mΩ P ℱ W hW] with ω hω
  intro Φ hΦ x y E hE
  obtain ⟨-, hex, -, hpos⟩ := hω Φ hΦ
  refine ⟨hex x y E hE, fun Bxy Byx Bxx Byy hxy hyx hxx hyy => ?_⟩
  let S : Finset Site := {x, y}
  have hx : x ∈ S := Finset.mem_insert_self _ _
  have hy : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  choose B hB using fun s t : S => hex s.1 t.1 E hE
  have hA : (imBoundaryMatrix B).PosSemidef := hpos E hE S _ ⟨B, hB, rfl⟩
  have block : ∀ (s t : S) (Bst Bts : Matrix (Fin M) (Fin M) ℂ), IsBoundaryBlock Φ E s.1 t.1 Bst →
      IsBoundaryBlock Φ E t.1 s.1 Bts →
      (imBoundaryMatrix B).submatrix (Prod.mk s) (Prod.mk t) = (2 * Complex.I)⁻¹ • (Bst - Bts.conjTranspose) := by
    intro s t Bst Bts hst hts
    rw [← tendsto_nhds_unique (hB s t) hst, ← tendsto_nhds_unique (hB t s) hts]
    rfl
  have h := sq_norm_submatrix_le hA (Prod.mk (⟨x, hx⟩ : S) : Fin M → S × Fin M) (Prod.mk (⟨y, hy⟩ : S))
  rw [block ⟨x, hx⟩ ⟨y, hy⟩ Bxy Byx hxy hyx, block ⟨x, hx⟩ ⟨x, hx⟩ Bxx Bxx hxx hxx,
    block ⟨y, hy⟩ ⟨y, hy⟩ Byy Byy hyy hyy] at h
  exact h

end QD.CsImGClaim
