module

public import UnboundedSpectral.Defs.Operator

/-!
# The closure of a densely defined symmetric operator
-/

@[expose] public section

namespace UnboundedSpectral.SymmetricClosure

/-- **The closure of a symmetric operator** (Reed–Simon I, Theorem VIII.1 and Section VIII.2): a densely defined symmetric
operator `A` is closable, its closure `Ā` is symmetric with `Ā* = A*`; `A` is essentially self-adjoint iff `Ā = A*`; and then
`Ā` is its unique self-adjoint extension.

Clause map (textbook clause; Lean form; difference and reason):
* "`A` densely defined, symmetric": `Dense (A.domain : Set E)`, `A.IsFormalAdjoint A`.
* "`A` is closable" (Theorem VIII.1(b), since `A ⊆ A*` and `A*` is closed): `A.IsClosable`. Then Mathlib's literal
  `A.closure` is the operator whose graph is the closure of the graph.
* "`Ā` is symmetric": `A.closure.IsFormalAdjoint A.closure`.
* "`Ā* = A*`" (Theorem VIII.1(c)): `A.closure.adjoint = A.adjoint`.
* "`A` is essentially self-adjoint iff `Ā = A*`": `IsEssentiallySelfAdjoint A ↔ A.adjoint = A.closure`.
* "an essentially self-adjoint operator has exactly one self-adjoint extension, its closure": `∀ T, IsSelfAdjoint T → A ≤ T
  → IsEssentiallySelfAdjoint A → T = A.closure` (`≤` is extension of partial maps).

Uses: §1, Theorem 1 ("`H` also denotes its closure", "its closure, still denoted by `H`"); proof of Proposition 15.1
("the closure is self-adjoint. We denote it by `H`"); Definition 19.1 (hypothesis "a self-adjoint operator on `𝓗`,
essentially self-adjoint on the finitely supported vectors": the last clause identifies that operator with
`(hamOp H).closure`); the proof of `EssSelfAdjointCriterion`. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E),
    Dense (A.domain : Set E) → A.IsFormalAdjoint A →
      A.IsClosable ∧ A.closure.IsFormalAdjoint A.closure ∧ A.closure.adjoint = A.adjoint ∧
      (IsEssentiallySelfAdjoint A ↔ A.adjoint = A.closure) ∧
      ∀ T : E →ₗ.[ℂ] E, IsSelfAdjoint T → A ≤ T → IsEssentiallySelfAdjoint A → T = A.closure

end UnboundedSpectral.SymmetricClosure
