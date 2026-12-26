module

public import QD.Defs.M1.Matrices
public import QD.Defs.Model.Semicircle

/-!
# Parseval in a column of blocks

For a bounded operator `T` on `ℓ²(ℤ³ × Fin M)`, the squared Hilbert-Schmidt norms of the blocks `T_{xy}` of a column `y` sum to
the squared norms of the images `T e_{y,o}` of the orbitals at `y`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace QD.Lib.ColumnParseval

variable {M : ℕ}

/-- The coordinates of a vector are its inner products with the basis vectors. -/
lemma inner_basisVec_left (v : Hil M) (x : Site) (o : Fin M) :
    ⟪basisVec x o, v⟫_ℂ = (v : Site × Fin M → ℂ) (x, o) := by
  rw [basisVec, lp.inner_single_left]
  simp

/-- The squared Hilbert-Schmidt norm of a block in terms of the matrix entries. -/
lemma hsNorm_siteBlock_sq (T : Hil M →L[ℂ] Hil M) (x y : Site) :
    hsNorm (siteBlock M T x y) ^ 2 =
      ∑ o : Fin M, ∑ o' : Fin M, ‖⟪basisVec x o, T (basisVec y o')⟫_ℂ‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

/-- Parseval in a column of blocks: `∑_x ‖T_{xy}‖²_HS = ∑_o ‖T e_{y,o}‖²`. -/
lemma hasSum_column (T : Hil M →L[ℂ] Hil M) (y : Site) :
    HasSum (fun x : Site => hsNorm (siteBlock M T x y) ^ 2) (∑ o' : Fin M, ‖T (basisVec y o')‖ ^ 2) := by
  have h1 : ∀ o' : Fin M, HasSum (fun x : Site => ∑ o : Fin M, ‖⟪basisVec x o, T (basisVec y o')⟫_ℂ‖ ^ 2)
      (‖T (basisVec y o')‖ ^ 2) := by
    intro o'
    have h := lp.hasSum_norm (p := 2) (by norm_num) (T (basisVec y o'))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    have h2 := h.prod_fiberwise (fun x : Site => hasSum_fintype fun o : Fin M =>
      ‖(T (basisVec y o') : Site × Fin M → ℂ) (x, o)‖ ^ 2)
    simp only [inner_basisVec_left]
    exact h2
  have h3 := hasSum_sum (s := Finset.univ) fun o' (_ : o' ∈ Finset.univ) => h1 o'
  refine h3.congr_fun fun x => ?_
  rw [hsNorm_siteBlock_sq, Finset.sum_comm]

end QD.Lib.ColumnParseval
