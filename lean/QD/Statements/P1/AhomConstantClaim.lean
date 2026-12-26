module

public import QD.Defs.Model.Hamiltonian
public import QD.Defs.Model.Homogenized

/-!
# Text claim `AhomConstantClaim` (Theorem 1 is the constant case of Theorem 2): the exact statement

Source: §4.
-/

@[expose] public section

open MeasureTheory

namespace QD.AhomConstantClaim

/-- **Text claim `AhomConstantClaim`**, §4: "Theorem 1 is the case `c_{xy} = κ` of
Theorem 2, combined with a symmetry argument. Indeed, constant conductances `κ ≤ 1/12` satisfy (C1)–(C3) with `c_* = κ`,
the law (H) is then (1.1), and (1.3) gives `ā = κ Id_3`, because a stationary gradient field has mean zero."

Clause map (paper clause; Lean form; difference and reason):
* "constant conductances `κ ≤ 1/12`" (with `κ > 0`, Theorem 1's range ): `0 < κ ≤ 1/12`; the law of `c` is the point
  mass `δ_{constCond κ}` (`QD.constCond`).
* "satisfy (C1)–(C3) with `c_* = κ`": `IsAdmissibleLaw (dirac (constCond κ)) κ R` for every integer `R ≥ 1` (any range of
  dependence works for a constant field; the paper does not fix `R_dep` here).
* "the law (H) is then (1.1)": for every `M` and every probability space, `IsWegnerHamiltonian κ M P H` implies, with the
  constant random field `cf = fun _ => constCond κ`, `P.map cf = dirac (constCond κ)` and `IsConditionalHamiltonian M P cf H`
  (the direction the deduction uses: a Wegner matrix is a matrix of Theorem 2 with constant conductances); and conversely.
* "(1.3) gives `ā = κ Id_3`": `IsHomogenizedMatrix (dirac (constCond κ)) (κ • 1)` (with uniqueness of `ā`,
  `QD.AhomExists.Stmt`, every homogenized matrix of this law is `κ Id_3`).

Uses: Theorem 1 (§4). The first and last clauses are proved in `QD.ModelExamples`
(`const_isAdmissibleLaw`, `const_isHomogenizedMatrix`).

Not vacuous: `κ = 1/12`, `R = 1`, the canonical space `(Mat M, hamLaw M (constCond κ), id)`. -/
def Stmt : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 12 →
    (∀ R : ℕ, 1 ≤ R → IsAdmissibleLaw (Measure.dirac (constCond κ)) κ R) ∧
    (∀ M : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → Mat M),
      (IsWegnerHamiltonian κ M P H ↔
        P.map (fun _ : Ω => constCond κ) = Measure.dirac (constCond κ) ∧
          IsConditionalHamiltonian M P (fun _ : Ω => constCond κ) H)) ∧
    IsHomogenizedMatrix (Measure.dirac (constCond κ)) (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ))

end QD.AhomConstantClaim
