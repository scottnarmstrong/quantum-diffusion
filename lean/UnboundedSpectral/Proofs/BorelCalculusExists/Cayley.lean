module

public import UnboundedSpectral.Defs.Operator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# The Cayley transform of a self-adjoint operator

For a self-adjoint `A` and `c = ± i`, `‖A x + c x‖² = ‖A x‖² + ‖x‖²` on `dom A`, so `A + c` is injective with closed range
(the graph is closed), and a vector orthogonal to the range is an eigenvector of `A† = A` at `-c̄ = c`, hence zero. So
`A ± i` are bijections of `dom A` onto `E`, and `U = (A - i)(A + i)⁻¹` is a linear isometry of `E` onto itself: a unitary.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.BorelCalculusExists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}

/-- A self-adjoint operator is symmetric. -/
lemma inner_apply_eq_inner_apply (hA : IsSelfAdjoint A) (x y : A.domain) :
    ⟪A x, (y : E)⟫_ℂ = ⟪(x : E), A y⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have hA' : LinearPMap.adjoint A = A := hA
  rw [hA'] at h
  exact h x y

/-- `⟪A x, x⟫` is real. -/
lemma im_inner_apply_self (hA : IsSelfAdjoint A) (x : A.domain) : (⟪A x, (x : E)⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm]
  exact (inner_apply_eq_inner_apply hA x x).symm

/-- `‖A x + c x‖² = ‖A x‖² + ‖x‖²` for `c = ± i` (any `c` with `re c = 0` and `‖c‖ = 1`). -/
lemma norm_apply_add_sq (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) (x : A.domain) :
    ‖A x + c • (x : E)‖ ^ 2 = ‖A x‖ ^ 2 + ‖(x : E)‖ ^ 2 := by
  rw [@norm_add_sq ℂ, norm_smul, hc1, one_mul, inner_smul_right]
  have h0 : RCLike.re (c * ⟪A x, (x : E)⟫_ℂ) = 0 := by
    change (c * ⟪A x, (x : E)⟫_ℂ).re = 0
    rw [Complex.mul_re, hc, im_inner_apply_self hA x]
    ring
  rw [h0]
  ring

lemma norm_le_norm_apply_add (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) (x : A.domain) :
    ‖(x : E)‖ ≤ ‖A x + c • (x : E)‖ := by
  have h := norm_apply_add_sq hA hc hc1 x
  have : ‖(x : E)‖ ^ 2 ≤ ‖A x + c • (x : E)‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖A x‖]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp this

lemma norm_apply_le_norm_apply_add (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1)
    (x : A.domain) : ‖A x‖ ≤ ‖A x + c • (x : E)‖ := by
  have h := norm_apply_add_sq hA hc hc1 x
  have : ‖A x‖ ^ 2 ≤ ‖A x + c • (x : E)‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖(x : E)‖]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp this

/-- The map `(x, A x) ↦ A x + c x` on the graph of `A`. -/
noncomputable def graphMap (A : E →ₗ.[ℂ] E) (c : ℂ) : A.graph →L[ℂ] E :=
  (ContinuousLinearMap.snd ℂ E E + c • ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL

omit [CompleteSpace E] in
lemma graphMap_apply (c : ℂ) (g : A.graph) : graphMap A c g = (g : E × E).2 + c • (g : E × E).1 := rfl

/-- The range of `A + c` is closed. -/
lemma isClosed_range_graphMap (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) :
    IsClosed (Set.range (graphMap A c)) := by
  have : CompleteSpace A.graph := hA.isClosed.completeSpace_coe
  refine AntilipschitzWith.isClosed_range (K := 1) ?_ (graphMap A c).uniformContinuous
  refine (graphMap A c).antilipschitz_of_bound (K := 1) fun g => ?_
  obtain ⟨⟨p, q⟩, hg⟩ := g
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff A).mp hg
  simp only at hy1 hy2
  subst hy1 hy2
  rw [NNReal.coe_one, one_mul, graphMap_apply]
  change ‖((y : E), A y)‖ ≤ ‖A y + c • (y : E)‖
  rw [Prod.norm_def]
  exact max_le (norm_le_norm_apply_add hA hc hc1 y) (norm_apply_le_norm_apply_add hA hc hc1 y)

/-- The range of `A + c` is dense: a vector orthogonal to it is an eigenvector of `A` at `c`, hence zero. -/
lemma eq_zero_of_inner_apply_add (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) (y : E)
    (hy : ∀ x : A.domain, ⟪A x + c • (x : E), y⟫_ℂ = 0) : y = 0 := by
  have hconj : conj c = -c := by
    apply Complex.ext <;> simp [hc]
  have hw : ∀ x : A.domain, ⟪c • y, (x : E)⟫_ℂ = ⟪y, A x⟫_ℂ := by
    intro x
    have h2 : ⟪y, A x⟫_ℂ + c * ⟪y, (x : E)⟫_ℂ = 0 := by
      rw [← inner_smul_right, ← inner_add_right, ← inner_conj_symm, hy x, map_zero]
    rw [inner_smul_left, hconj]
    linear_combination -h2
  have hdom : y ∈ (LinearPMap.adjoint A).domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨c • y, hw⟩
  have happ : (LinearPMap.adjoint A) ⟨y, hdom⟩ = c • y := LinearPMap.adjoint_apply_eq hA.dense_domain ⟨y, hdom⟩ hw
  have hA' : LinearPMap.adjoint A = A := hA
  have key : ∃ h : y ∈ A.domain, A ⟨y, h⟩ = c • y := by
    clear hw
    revert hdom
    rw [hA']
    exact fun h e => ⟨h, e⟩
  obtain ⟨hyd, hyA⟩ := key
  have h0 := hy ⟨y, hyd⟩
  simp only [hyA] at h0
  rw [← two_smul ℂ, smul_smul, inner_smul_left] at h0
  have h2c : conj (2 * c) ≠ 0 := by
    rw [map_ne_zero]
    refine mul_ne_zero two_ne_zero ?_
    rintro rfl
    simp at hc1
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2c)

/-- The linear map `x ↦ A x + c x` on `dom A`. -/
noncomputable def shift (A : E →ₗ.[ℂ] E) (c : ℂ) : A.domain →ₗ[ℂ] E :=
  A.toFun + c • A.domain.subtype

omit [CompleteSpace E] in
lemma shift_apply (c : ℂ) (x : A.domain) : shift A c x = A x + c • (x : E) := rfl

lemma shift_injective (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) :
    Function.Injective (shift A c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := norm_le_norm_apply_add hA hc hc1 x
  rw [← shift_apply, hx, norm_zero] at h
  exact Subtype.ext (norm_le_zero_iff.mp h)

lemma shift_surjective (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) :
    Function.Surjective (shift A c) := by
  intro v
  let K := LinearMap.range (graphMap A c : A.graph →ₗ[ℂ] E)
  have hK : K.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    apply eq_zero_of_inner_apply_add hA hc hc1 y
    intro x
    exact (Submodule.mem_orthogonal K y).mp hy _ ⟨⟨((x : E), A x), by simp⟩, rfl⟩
  have hrange : Set.range (graphMap A c) = Set.univ := by
    rw [← (isClosed_range_graphMap hA hc hc1).closure_eq]
    have h1 : (K.topologicalClosure : Set E) = closure (Set.range (graphMap A c)) := by
      rw [Submodule.topologicalClosure_coe]
      rfl
    rw [← h1, hK, Submodule.top_coe]
  obtain ⟨⟨⟨p, q⟩, hg⟩, hv⟩ := (Set.eq_univ_iff_forall.mp hrange) v
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff A).mp hg
  simp only at hy1 hy2
  subst hy1 hy2
  exact ⟨y, hv⟩

/-- `A + c` as a linear equivalence of `dom A` onto `E`. -/
noncomputable def shiftEquiv (hA : IsSelfAdjoint A) {c : ℂ} (hc : c.re = 0) (hc1 : ‖c‖ = 1) :
    A.domain ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (shift A c) ⟨shift_injective hA hc hc1, shift_surjective hA hc hc1⟩

lemma neg_I_re : (-Complex.I).re = 0 := by simp

lemma norm_neg_I : ‖-Complex.I‖ = 1 := by simp

/-- The Cayley transform `(A - i)(A + i)⁻¹` as a linear isometry equivalence. -/
noncomputable def cayleyEquiv (hA : IsSelfAdjoint A) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := (shiftEquiv hA Complex.I_re Complex.norm_I).symm.trans (shiftEquiv hA neg_I_re norm_neg_I)
  norm_map' v := by
    obtain ⟨x, rfl⟩ := shift_surjective hA Complex.I_re Complex.norm_I v
    have h1 : (shiftEquiv hA Complex.I_re Complex.norm_I).symm (shift A Complex.I x) = x :=
      (shiftEquiv hA Complex.I_re Complex.norm_I).symm_apply_apply x
    change ‖shiftEquiv hA neg_I_re norm_neg_I ((shiftEquiv hA Complex.I_re Complex.norm_I).symm
      (shift A Complex.I x))‖ = _
    rw [h1]
    change ‖shift A (-Complex.I) x‖ = ‖shift A Complex.I x‖
    have e1 := norm_apply_add_sq hA neg_I_re norm_neg_I x
    have e2 := norm_apply_add_sq hA Complex.I_re Complex.norm_I x
    rw [← shift_apply] at e1 e2
    rw [← e2] at e1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e1

/-- The Cayley transform `U = (A - i)(A + i)⁻¹` of a self-adjoint operator. -/
noncomputable def cayley (hA : IsSelfAdjoint A) : E →L[ℂ] E :=
  ((Unitary.linearIsometryEquiv.symm (cayleyEquiv hA) : unitary (E →L[ℂ] E)) : E →L[ℂ] E)

lemma cayley_mem_unitary (hA : IsSelfAdjoint A) : cayley hA ∈ unitary (E →L[ℂ] E) :=
  (Unitary.linearIsometryEquiv.symm (cayleyEquiv hA)).property

/-- `U (A x + i x) = A x - i x` on `dom A`. -/
lemma cayley_apply (hA : IsSelfAdjoint A) (x : A.domain) :
    cayley hA (A x + Complex.I • (x : E)) = A x - Complex.I • (x : E) := by
  have h1 : (shiftEquiv hA Complex.I_re Complex.norm_I).symm (shift A Complex.I x) = x :=
    (shiftEquiv hA Complex.I_re Complex.norm_I).symm_apply_apply x
  change shiftEquiv hA neg_I_re norm_neg_I ((shiftEquiv hA Complex.I_re Complex.norm_I).symm
      (shift A Complex.I x)) = _
  rw [h1]
  change A x + (-Complex.I) • (x : E) = _
  rw [neg_smul, ← sub_eq_add_neg]

end UnboundedSpectral.BorelCalculusExists
