module

public import UnboundedSpectral.Statements.SymmetricClosure

/-!
# Proof of the closure of a densely defined symmetric operator

`A ≤ A.adjoint` and `A.adjoint` is closed, so `A` is closable. The adjoint of a graph depends only on its closure, so `Ā* = A.adjoint`; hence
`Ā ≤ A.adjoint = Ā*`, which is the symmetry of `Ā`. A self-adjoint extension `T` of `A` is closed, so `Ā ≤ T = T.adjoint ≤ Ā*`.
-/

public section

namespace UnboundedSpectral.SymmetricClosure

/-- The adjoint of a subspace of `E × E` is not changed by taking its closure. -/
private theorem adjoint_topologicalClosure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : Submodule ℂ (E × E)) : g.topologicalClosure.adjoint = g.adjoint := by
  ext x
  simp only [Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    exact h a b (g.le_topologicalClosure hab)
  · intro h a b hab
    have hclosed : IsClosed {p : E × E | inner ℂ p.2 x.1 - inner ℂ p.1 x.2 = (0 : ℂ)} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsub : (g : Set (E × E)) ⊆ {p : E × E | inner ℂ p.2 x.1 - inner ℂ p.1 x.2 = (0 : ℂ)} :=
      fun p hp => h p.1 p.2 hp
    exact closure_minimal hsub hclosed (show (a, b) ∈ closure (g : Set (E × E)) from hab)

/-- The closure of a densely defined symmetric operator is closable, symmetric, has the same adjoint, and is the only
self-adjoint extension of an essentially self-adjoint operator. -/
theorem proof : UnboundedSpectral.SymmetricClosure.Stmt := by
  intro E _ _ _ A hA hsym
  have hle : A ≤ A.adjoint := hsym.le_adjoint hA
  have hclosed : A.adjoint.IsClosed := LinearPMap.adjoint_isClosed hA
  have hcl : A.IsClosable := LinearPMap.isClosable_iff_exists_closed_extension.2 ⟨A.adjoint, hclosed, hle⟩
  have hgraph : A.closure.graph = A.graph.topologicalClosure := hcl.graph_closure_eq_closure_graph.symm
  have hdense : Dense (A.closure.domain : Set E) := hA.mono A.le_closure.1
  have hadj : A.closure.adjoint = A.adjoint := by
    apply LinearPMap.eq_of_eq_graph
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdense, LinearPMap.adjoint_graph_eq_graph_adjoint hA, hgraph,
      adjoint_topologicalClosure]
  have hle' : A.closure ≤ A.closure.adjoint := by
    rw [hadj]
    refine LinearPMap.le_of_le_graph ?_
    rw [hgraph]
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle) hclosed
  have hesa : IsEssentiallySelfAdjoint A ↔ A.adjoint = A.closure := by
    unfold IsEssentiallySelfAdjoint
    rw [LinearPMap.isSelfAdjoint_def, hadj]
  refine ⟨hcl, ?_, hadj, hesa, ?_⟩
  · intro x y
    have h := LinearPMap.adjoint_isFormalAdjoint hdense ⟨(x : E), hle'.1 x.2⟩ y
    rwa [← hle'.2 (x := x) (y := ⟨(x : E), hle'.1 x.2⟩) rfl] at h
  · intro T hT hAT hess
    have hTd : Dense (T.domain : Set E) := hT.dense_domain
    have h1 : A.closure ≤ T := by
      refine LinearPMap.le_of_le_graph ?_
      rw [hgraph]
      exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hAT) hT.isClosed
    have hTT : T.adjoint = T := LinearPMap.isSelfAdjoint_def.1 hT
    have hfa : A.closure.IsFormalAdjoint T.adjoint := by
      intro x y
      have h := (LinearPMap.adjoint_isFormalAdjoint hTd).symm ⟨(x : E), h1.1 x.2⟩ y
      rwa [← h1.2 (x := x) (y := ⟨(x : E), h1.1 x.2⟩) rfl] at h
    have h2 : T.adjoint ≤ A.closure.adjoint := hfa.le_adjoint hdense
    rw [hTT, hadj, hesa.1 hess] at h2
    exact le_antisymm h2 h1

end UnboundedSpectral.SymmetricClosure
