module

public import UnboundedSpectral.Statements.EssSelfAdjointCriterion
public import UnboundedSpectral.Statements.SymmetricClosure
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Proof of the criterion for essential self-adjointness

A vector orthogonal to `Ran(A + c)` is an eigenvector of `A†` at `-c̄`, and conversely, so `Ran(A ± i)` is dense iff
`ker(A† ∓ i) = 0`. If `A` is essentially self-adjoint, `A† = Ā` is symmetric and has no non-real eigenvalue. Conversely, on the
graph of the closed symmetric `Ā`, `‖(x, Āx)‖ ≤ ‖Āx + i x‖`, so the range of `Ā + i` is closed; it contains the dense
`Ran(A + i)`, hence is everything. For `y ∈ dom A†`, solve `Āx + i x = A†y + i y`; then `y - x ∈ ker(A† + i) = 0`, so
`A† ≤ Ā`, and `Ā ≤ Ā† = A†` gives `A† = Ā`.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.EssSelfAdjointCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}

/-- `Ran(A + c)` is dense iff `A†` has no eigenvector at `d = -c̄`. -/
private lemma dense_range_add_iff (hA : Dense (A.domain : Set E)) {c d : ℂ} (hcd : conj d = -c) :
    Dense (Set.range fun x : A.domain => A x + c • (x : E)) ↔
      ∀ u : A.adjoint.domain, A.adjoint u = d • (u : E) → (u : E) = 0 := by
  set L : A.domain →ₗ[ℂ] E := A.toFun + c • A.domain.subtype with hL
  have hrange : (Set.range fun x : A.domain => A x + c • (x : E)) = (LinearMap.range L : Set E) := by
    rw [LinearMap.coe_range]
    rfl
  rw [hrange, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  constructor
  · intro h u hu
    refine h _ ((Submodule.mem_orthogonal' _ _).2 fun w hw => ?_)
    obtain ⟨x, rfl⟩ := hw
    have hadj : ⟪A.adjoint u, (x : E)⟫_ℂ = ⟪(u : E), A x⟫_ℂ := LinearPMap.adjoint_isFormalAdjoint hA u x
    change ⟪(u : E), A x + c • (x : E)⟫_ℂ = 0
    rw [inner_add_right, inner_smul_right, ← hadj, hu, inner_smul_left, hcd]
    ring
  · intro h v hv
    have hw : ∀ x : A.domain, ⟪d • v, (x : E)⟫_ℂ = ⟪v, A x⟫_ℂ := by
      intro x
      have h0 : ⟪v, L x⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self L x) hv
      change ⟪v, A x + c • (x : E)⟫_ℂ = 0 at h0
      rw [inner_add_right, inner_smul_right, add_eq_zero_iff_eq_neg] at h0
      rw [inner_smul_left, hcd, h0]
      ring
    have hmem : v ∈ A.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists v ⟨_, hw⟩
    exact h ⟨v, hmem⟩ (LinearPMap.adjoint_apply_eq hA ⟨v, hmem⟩ hw)

omit [CompleteSpace E] in
/-- A symmetric operator has no eigenvector at a non-real `d`. -/
private lemma eq_zero_of_apply_eq_smul {T : E →ₗ.[ℂ] E} (hT : T.IsFormalAdjoint T) {d : ℂ} (hd : conj d ≠ d)
    (u : T.domain) (hu : T u = d • (u : E)) : (u : E) = 0 := by
  have h := hT u u
  rw [hu, inner_smul_left, inner_smul_right, ← sub_eq_zero, ← sub_mul] at h
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hd))

omit [CompleteSpace E] in
/-- For a symmetric `T`, `‖T x + i x‖² = ‖T x‖² + ‖x‖²`. -/
private lemma norm_add_I_smul_sq {T : E →ₗ.[ℂ] E} (hT : T.IsFormalAdjoint T) (x : T.domain) :
    ‖T x + Complex.I • (x : E)‖ ^ 2 = ‖T x‖ ^ 2 + ‖(x : E)‖ ^ 2 := by
  have him : (⟪T x, (x : E)⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm]
    exact (hT x x).symm
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  simp [him]

/-- The range of `Ā + i` on the graph of a closable symmetric `A` with dense `Ran(A + i)` is everything. -/
private lemma exists_graph_closure (hcl : A.IsClosable) (hsym : A.closure.IsFormalAdjoint A.closure)
    (hD : Dense (Set.range fun x : A.domain => A x + Complex.I • (x : E))) (y : E) :
    ∃ p ∈ A.closure.graph, p.2 + Complex.I • p.1 = y := by
  set G := A.closure.graph with hG
  have hGc : IsClosed (G : Set (E × E)) := hcl.closure_isClosed
  have : CompleteSpace G := hGc.completeSpace_coe
  set f : G →L[ℂ] E :=
    (ContinuousLinearMap.snd ℂ E E + Complex.I • ContinuousLinearMap.fst ℂ E E).comp G.subtypeL with hf
  have hfp : ∀ p : G, f p = (p : E × E).2 + Complex.I • (p : E × E).1 := fun p => rfl
  have hbound : ∀ p : G, ‖p‖ ≤ (1 : NNReal) * ‖f p‖ := by
    intro p
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp p.2
    have hsq := norm_add_I_smul_sq hsym x
    rw [NNReal.coe_one, one_mul, hfp, show ‖p‖ = max ‖(p : E × E).1‖ ‖(p : E × E).2‖ from rfl, ← h1, ← h2]
    refine max_le ?_ ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hsq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hsq]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hclosed : IsClosed (Set.range f) :=
    (f.antilipschitz_of_bound hbound).isClosed_range f.uniformContinuous
  have hsub : (Set.range fun x : A.domain => A x + Complex.I • (x : E)) ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨((x : E), A x), LinearPMap.le_graph_of_le A.le_closure (A.mem_graph x)⟩, rfl⟩
  have huniv : Set.range f = Set.univ := by
    rw [← hclosed.closure_eq]
    exact (hD.mono hsub).closure_eq
  obtain ⟨p, hp⟩ := huniv.symm ▸ Set.mem_univ y
  exact ⟨p, p.2, hp⟩

/-- If `Ran(A + i)` is dense and `ker(A† + i) = 0`, then `A` is essentially self-adjoint. -/
private lemma isEssentiallySelfAdjoint_of (hcl : A.IsClosable) (hsym : A.closure.IsFormalAdjoint A.closure)
    (hadj : A.closure.adjoint = A.adjoint) (hesa : IsEssentiallySelfAdjoint A ↔ A.adjoint = A.closure)
    (hdcl : Dense (A.closure.domain : Set E))
    (hD : Dense (Set.range fun x : A.domain => A x + Complex.I • (x : E)))
    (hQ : ∀ u : A.adjoint.domain, A.adjoint u = -(Complex.I • (u : E)) → (u : E) = 0) :
    IsEssentiallySelfAdjoint A := by
  have hle : A.closure ≤ A.adjoint := hadj ▸ hsym.le_adjoint hdcl
  have hge : A.adjoint ≤ A.closure := by
    refine LinearPMap.le_of_le_graph fun q hq => ?_
    obtain ⟨p, hp, hpq⟩ := exists_graph_closure hcl hsym hD (q.2 + Complex.I • q.1)
    obtain ⟨u, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp (sub_mem hq (LinearPMap.le_graph_of_le hle hp))
    have hz : (q - p).2 + Complex.I • (q - p).1 = 0 := by
      have h : (q - p).2 + Complex.I • (q - p).1 = (q.2 + Complex.I • q.1) - (p.2 + Complex.I • p.1) := by
        simp only [Prod.snd_sub, Prod.fst_sub, smul_sub]
        abel
      rw [h, hpq, sub_self]
    have hu : A.adjoint u = -(Complex.I • (u : E)) := by
      rw [h1, h2]
      exact eq_neg_of_add_eq_zero_left hz
    have h0 : (u : E) = 0 := hQ u hu
    have hqp : q - p = 0 := by
      refine Prod.ext ?_ ?_
      · rw [← h1, h0]
        rfl
      · rw [← h2, hu, h0, smul_zero, neg_zero]
        rfl
    rwa [sub_eq_zero.1 hqp]
  exact hesa.2 (le_antisymm hge hle)

/-- **Criterion for essential self-adjointness.** -/
theorem proof : UnboundedSpectral.SymmetricClosure.Stmt → UnboundedSpectral.EssSelfAdjointCriterion.Stmt := by
  intro hSC E _ _ _ A hA hsym
  obtain ⟨hcl, hsymcl, hadj, hesa, -⟩ := hSC E A hA hsym
  have hdcl : Dense (A.closure.domain : Set E) := hA.mono A.le_closure.1
  have hP := dense_range_add_iff hA (c := Complex.I) (d := Complex.I) (by simp)
  have hQ : Dense (Set.range fun x : A.domain => A x - Complex.I • (x : E)) ↔
      ∀ u : A.adjoint.domain, A.adjoint u = -(Complex.I • (u : E)) → (u : E) = 0 := by
    have h := dense_range_add_iff hA (c := -Complex.I) (d := -Complex.I) (by simp)
    simp only [neg_smul, ← sub_eq_add_neg] at h
    exact h
  have hfwd : IsEssentiallySelfAdjoint A →
      (∀ u : A.adjoint.domain, A.adjoint u = Complex.I • (u : E) → (u : E) = 0) ∧
        ∀ u : A.adjoint.domain, A.adjoint u = -(Complex.I • (u : E)) → (u : E) = 0 := by
    intro h
    have hs : A.adjoint.IsFormalAdjoint A.adjoint := by
      rw [hesa.1 h]
      exact hsymcl
    refine ⟨fun u hu => eq_zero_of_apply_eq_smul hs (by norm_num [Complex.ext_iff]) u hu, fun u hu => ?_⟩
    exact eq_zero_of_apply_eq_smul hs (d := -Complex.I) (by norm_num [Complex.ext_iff]) u (by rw [hu, neg_smul])
  have hbwd := isEssentiallySelfAdjoint_of hcl hsymcl hadj hesa hdcl
  refine ⟨⟨fun h => ?_, fun h => hbwd h.1 (hQ.1 h.2)⟩, hfwd, fun h => hbwd (hP.2 h.1) h.2⟩
  obtain ⟨h1, h2⟩ := hfwd h
  exact ⟨hP.2 h1, hQ.2 h2⟩

end UnboundedSpectral.EssSelfAdjointCriterion
