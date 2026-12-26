module

public import QD.Defs.Model.Semicircle

/-!
# Claim `M8MaxminorClaim` (rows of an isometry through a maximal minor): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M8MaxminorClaim

/-- **Claim `M8MaxminorClaim`**, proof of Lemma 13.11 (in Lemma 13.11) and the proof of Lemma 13.14 (in Lemma 13.14).

" To select rows, choose a minor of largest modulus of the isometry of the first `m_rows` left singular vectors. Cramer's rule
writes every row of the isometry in terms of the selected rows with coefficients of modulus at most one. Since the full matrix is
isometric, the inverse of the selected square part has norm at most `√(Mk³m_rows)`, the bound on the Hilbert–Schmidt norm of the
coefficient matrix." " as in Lemma 13.11, each row of the isometry is a linear combination of the selected rows with
coefficients bounded by one in modulus."

Clause map (paper clause; Lean form; difference and reason):

* An isometry `V : ℂ^r → ℂ^N` (`VᴴV = 1`, rows indexed by `Fin N`), `r ≤ N` implicit; a choice `s` of `r` distinct rows maximizing
  `|det V_s|` over all choices (`V_s = V.submatrix s id`).
* The selected square part is invertible (the maximum is positive since `V` has rank `r`).
* "Cramer's rule writes every row ... with coefficients of modulus at most one": `V = (V V_s⁻¹) V_s` with every entry of
  `V V_s⁻¹` of modulus at most one.
* "the inverse of the selected square part has norm at most `√(N r)`": `‖V_s⁻¹‖ ≤ √(N r)` (`N = Mk³` there).
* Existence of a maximizing choice is included (finitely many choices).

Uses: Lemma 13.11 (step 2), Lemma 13.14 (step 1, (13.38)).

Not vacuous: `V` the first `r` coordinate vectors.

Words of the proof: Cramer's rule; `‖V_s⁻¹‖ = ‖V V_s⁻¹‖ ≤ ‖V V_s⁻¹‖_HS ≤ √(N r)` since `V` is isometric. -/
def Stmt : Prop :=
  ∀ (N r : ℕ) (V : Matrix (Fin N) (Fin r) ℂ), Vᴴ * V = 1 →
    (∃ s : Fin r → Fin N, Function.Injective s ∧
      ∀ t : Fin r → Fin N, Function.Injective t → ‖(V.submatrix t id).det‖ ≤ ‖(V.submatrix s id).det‖) ∧
    ∀ s : Fin r → Fin N, Function.Injective s →
      (∀ t : Fin r → Fin N, Function.Injective t → ‖(V.submatrix t id).det‖ ≤ ‖(V.submatrix s id).det‖) →
      IsUnit (V.submatrix s id) ∧
      (∀ i j, ‖(V * (V.submatrix s id)⁻¹) i j‖ ≤ 1) ∧
      matOpNorm (V.submatrix s id)⁻¹ ≤ Real.sqrt ((N : ℝ) * r)

end QD.M8MaxminorClaim
