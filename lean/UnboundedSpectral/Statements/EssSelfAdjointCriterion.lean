module

public import UnboundedSpectral.Defs.Operator

/-!
# The basic criterion for essential self-adjointness (Reed–Simon, corollary to Theorem VIII.3)
-/

@[expose] public section

namespace UnboundedSpectral.EssSelfAdjointCriterion

/-- **Criterion for essential self-adjointness** (Reed–Simon I, Section VIII.2, corollary to Theorem VIII.3): for a
densely defined symmetric operator `A`, the following are equivalent: (a) `A` is essentially self-adjoint; (b)
`Ran(A ± i)` are dense; (c) `ker(A* ∓ i) = {0}`.

Clause map (textbook clause; Lean form; difference and reason):
* "`A` symmetric": `Dense (A.domain : Set E)` and `A.IsFormalAdjoint A` (Mathlib: `⟪A x, y⟫ = ⟪x, A y⟫` on `dom A`). Reed–Simon
  define symmetric as densely defined with `A ⊆ A*`, which is this.
* "(a) ⟺ (b)": `IsEssentiallySelfAdjoint A ↔ Dense (range (A + i)) ∧ Dense (range (A - i))`, with `A ± i` written
  `fun x : A.domain => A x ± Complex.I • x`.
* "(a) ⟺ (c)": `IsEssentiallySelfAdjoint A ↔ (∀ u ∈ dom A†, A† u = i u → u = 0) ∧ (∀ u ∈ dom A†, A† u = -i u → u = 0)`,
  `A†` = Mathlib's `LinearPMap.adjoint`. The two deficiency spaces `ker(A† ∓ i)` vanish.
* The textbook's (b) and (c) are each for both signs; both signs are kept. Only "⇐" is used; the equivalences are stated
  because they are true and cost little more.

Uses: proof of Proposition 15.1 (Step 2 of Proposition 15.1: "both deficiency spaces vanish. Let `u₀` satisfy `H* u₀ = ±i u₀`
for the operator
on finitely supported vectors … `u₀ = 0`. By the deficiency criterion [ReedSimon1980, corollary to Theorem VIII.3], the
closure is self-adjoint"): the form (c) with `A = hamOp H`. It yields Proposition 15.1, hence
Proposition 3.4(i), proof of Theorem 1, and the clause `IsEssentiallySelfAdjoint
(hamOp (H w))` of the main statements. That `hamOp
H` is densely defined and symmetric (Hermitian `H` with square-summable columns) is
a QD model fact, not part of this statement. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E),
    Dense (A.domain : Set E) → A.IsFormalAdjoint A →
      (IsEssentiallySelfAdjoint A ↔
        Dense (Set.range fun x : A.domain => A x + Complex.I • (x : E)) ∧
          Dense (Set.range fun x : A.domain => A x - Complex.I • (x : E))) ∧
      (IsEssentiallySelfAdjoint A ↔
        (∀ u : A.adjoint.domain, A.adjoint u = Complex.I • (u : E) → (u : E) = 0) ∧
          ∀ u : A.adjoint.domain, A.adjoint u = -(Complex.I • (u : E)) → (u : E) = 0)

end UnboundedSpectral.EssSelfAdjointCriterion
