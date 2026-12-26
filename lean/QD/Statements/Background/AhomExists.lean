module

public import QD.Defs.Model.Homogenized
public import QD.Defs.Observables.Laws
import QD.Defs.Model.Examples

/-!
# Existence and uniqueness of the homogenized matrix `ā`, and `c_* Id ⪯ ā ⪯ ½ Id`
-/

@[expose] public section

open MeasureTheory Matrix

namespace QD.AhomExists

/-- **The homogenized matrix exists, is unique, and lies between `c_* Id_3` and `½ Id_3`.**

Source: (1.3), §1.2: "The homogenized matrix `ā` of the walk is given, for
`ξ ∈ ℝ³`, by `ξᵗ ā ξ = inf_u 𝔼[∑_j c_{0,e_j}(ξ_j + u_j)²]`"; the paper takes for granted that the right side is a quadratic
form in `ξ` (the standard variational formula, Biskup's survey (3.9), cited ). The bounds:
§4.1: "By (1.3) and (C3), `c_* Id_3 ⪯ ā ⪯ ½ Id_3`."

Clause map (paper clause; Lean form; difference and reason):
* "Assume (C1)–(C3)" (the setting of Theorem 2 ): `∀ μc cstar R, IsAdmissibleLaw μc cstar R → …`. (C3) makes the
  infimum in `ahomQuad` a true infimum (energies `≥ 0`); (C1) gives `𝔼[u] = 0` on the closure of the stationary gradients,
  which the lower bound needs.
* "`ā` exists" (implicit in "is given by"): `∃ A, IsHomogenizedMatrix μc A` (symmetric, `ξᵗ A ξ = ahomQuad μc ξ` for all `ξ`).
* "`ā` is the matrix" (uniqueness, implicit in "the"): `∀ A A', IsHomogenizedMatrix μc A → IsHomogenizedMatrix μc A' →
  A = A'` (a symmetric matrix is determined by its quadratic form).
* "`c_* Id_3 ⪯ ā ⪯ ½ Id_3`" (§4.1): `∀ A, IsHomogenizedMatrix μc A → IsLoewnerBetween cstar (1 / 2) A`. Not part of
  the existence claim proper; included because the deduction uses it with no statement of its own (it bounds `D_M` from
  below and makes `ρ_M ≥ ½` usable ), and its proof is three lines on top of existence.

Uses: the conjunct `∃ A, IsHomogenizedMatrix μc A` and the bound `∀ A, IsHomogenizedMatrix μc A → ‖D E - √(4-E²) A‖ ≤ …`
of the main statements `QD.RandomLocal.Stmt` , which this statement
makes non-vacuous; §4 (`ā = κ Id_3` for constant conductances, `AhomConstantClaim`, already proved as
`QD.ModelExamples.const_isHomogenizedMatrix`); every use of `ā` in §§16–17 (§17).

The
energy `u ↦ 𝔼[∑_j c_{0,e_j}(ξ_j + u_j)²]` is a continuous coercive quadratic functional on `K` (`c_* ≤ c ≤ ½` a.s. by (C3));
its minimizer `u_ξ` is the orthogonal projection of `-ξ` onto `K` in the weighted inner product `𝔼[∑ c_{0,e_j} v_j w_j]`,
linear in `ξ`; hence `ahomQuad μc ξ = 𝔼[∑ c_{0,e_j}(ξ_j + u_{ξ,j})²]` is a quadratic form, and `A_{jk}` is read off by
polarization. Uniqueness by polarization of symmetric forms. Bounds: `u = 0 ∈ K` gives `≤ ½|ξ|²` (`c_{0,e_j} ≤ degree ≤ ½`);
`𝔼[u_j] = 0` on `K` (stationarity, (C1), and continuity of the mean on `L²`) and Jensen give `≥ c_*|ξ|²`. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A) ∧
    (∀ A A' : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A → IsHomogenizedMatrix μc A' → A = A') ∧
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A → IsLoewnerBetween cstar (1 / 2) A

/-- The hypotheses are satisfiable and the conclusion is consistent: constant conductances `κ ∈ (0, 1/12]` form an admissible
law with `c_* = κ`, `ā = κ Id_3` is a homogenized matrix for it, and `κ Id_3` lies between `κ Id_3` and `½ Id_3`. -/
example {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 12) :
    IsAdmissibleLaw (Measure.dirac (constCond κ)) κ 1 ∧
      IsHomogenizedMatrix (Measure.dirac (constCond κ)) (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      IsLoewnerBetween κ (1 / 2) (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  refine ⟨ModelExamples.const_isAdmissibleLaw h0 h1, ModelExamples.const_isHomogenizedMatrix κ, fun ξ => ?_⟩
  have hξ : 0 ≤ dotProduct ξ ξ := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  constructor
  · exact le_rfl
  · nlinarith

end QD.AhomExists
