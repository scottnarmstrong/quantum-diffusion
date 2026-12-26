module

public import UnboundedSpectral.Statements.SelfAdjointResolvent

/-!
# Proof of the resolvent theorem for self-adjoint operators

For a symmetric `A` and `x` in its domain, `‖(A - z) x‖² = ‖(A - Re z) x‖² + (Im z)² ‖x‖²`. For non-real `z` this gives
injectivity of `A - z` and the bound `|Im z|⁻¹` of its inverse. If `A` is self-adjoint, its graph is closed, so the range of
`A - z` is closed; a vector orthogonal to the range is an eigenvector of `A† = A` at `z̄`, hence zero. The adjoint, resolvent
and Ward identities are algebra on the domain.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.SelfAdjointResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : E →ₗ.[ℂ] E}

/-- `⟪A x, x⟫` is real for a symmetric `A`. -/
private lemma im_inner_apply_self (hs : A.IsFormalAdjoint A) (x : A.domain) : (⟪A x, (x : E)⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm]
  exact (hs x x).symm

/-- The lower bound `|Im z| ‖x‖ ≤ ‖(A - z) x‖` for a symmetric `A`. -/
private lemma abs_im_mul_norm_le (hs : A.IsFormalAdjoint A) (z : ℂ) (x : A.domain) :
    |z.im| * ‖(x : E)‖ ≤ ‖A x - z • (x : E)‖ := by
  set u : E := A x - (z.re : ℂ) • (x : E) with hu
  have hsplit : A x - z • (x : E) = u - ((z.im : ℂ) * Complex.I) • (x : E) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [hu, add_smul, sub_add_eq_sub_sub]
  have hux : (⟪u, (x : E)⟫_ℂ).im = 0 := by
    rw [hu, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_im, Complex.im_ofReal_mul,
      im_inner_apply_self hs, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hcross : RCLike.re ⟪u, ((z.im : ℂ) * Complex.I) • (x : E)⟫_ℂ = 0 := by
    simp [inner_smul_right, hux]
  have hsq : ‖A x - z • (x : E)‖ ^ 2 = ‖u‖ ^ 2 + (|z.im| * ‖(x : E)‖) ^ 2 := by
    rw [hsplit, @norm_sub_sq ℂ, hcross, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    ring
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [hsq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The norm bound for the solution of `(A - z) x = y`. -/
private lemma norm_le_of_apply_sub_eq (hs : A.IsFormalAdjoint A) {z : ℂ} (hz : z.im ≠ 0) {x : A.domain} {y : E}
    (h : A x - z • (x : E) = y) : ‖(x : E)‖ ≤ |z.im|⁻¹ * ‖y‖ := by
  rw [le_inv_mul_iff₀ (abs_pos.mpr hz), ← h]
  exact abs_im_mul_norm_le hs z x

variable [CompleteSpace E]

private lemma isFormalAdjoint_self (hA : IsSelfAdjoint A) : A.IsFormalAdjoint A := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h

/-- The range of `A - z` is closed, for a closed symmetric `A` and non-real `z`. -/
private lemma isClosed_range_sub (hs : A.IsFormalAdjoint A) (hc : A.IsClosed) {z : ℂ} (hz : z.im ≠ 0) :
    IsClosed (Set.range (A.toFun - z • A.domain.subtype)) := by
  have : CompleteSpace A.graph := IsClosed.completeSpace_coe (hs := hc)
  set f : A.graph →L[ℂ] E :=
    (ContinuousLinearMap.snd ℂ E E - z • ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL with hf
  have hfx : ∀ (p : A.graph) (x : A.domain), (x : E) = p.1.1 → A x = p.1.2 → f p = A x - z • (x : E) := by
    intro p x h1 h2
    simp [hf, h1, h2]
  have hrange : Set.range (A.toFun - z • A.domain.subtype) = Set.range f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨((x : E), A x), A.mem_graph x⟩, hfx _ x rfl rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff A).mp p.2
      exact ⟨x, (hfx p x h1 h2).symm⟩
  have hbound : ∀ p : A.graph, ‖p‖ ≤ (|z.im|⁻¹ + 1 + ‖z‖ * |z.im|⁻¹ : ℝ).toNNReal * ‖f p‖ := by
    intro p
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff A).mp p.2
    have hx : ‖(x : E)‖ ≤ |z.im|⁻¹ * ‖f p‖ := norm_le_of_apply_sub_eq hs hz (hfx p x h1 h2).symm
    have hAx : ‖A x‖ ≤ ‖f p‖ + ‖z‖ * (|z.im|⁻¹ * ‖f p‖) := by
      calc ‖A x‖ = ‖f p + z • (x : E)‖ := by rw [hfx p x h1 h2, sub_add_cancel]
        _ ≤ ‖f p‖ + ‖z‖ * ‖(x : E)‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
        _ ≤ _ := by gcongr
    have h0 : 0 ≤ |z.im|⁻¹ * ‖f p‖ := by positivity
    have h0' : 0 ≤ ‖z‖ * (|z.im|⁻¹ * ‖f p‖) := by positivity
    rw [Real.coe_toNNReal _ (by positivity)]
    change max ‖p.1.1‖ ‖p.1.2‖ ≤ _
    rw [← h1, ← h2]
    refine max_le ?_ ?_ <;> linarith [norm_nonneg (f p)]
  rw [hrange]
  exact (f.antilipschitz_of_bound hbound).isClosed_range f.uniformContinuous

/-- `A - z` maps the domain of a self-adjoint `A` onto the space, for non-real `z`. -/
private lemma surjective_sub (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Surjective (A.toFun - z • A.domain.subtype) := by
  have hs := isFormalAdjoint_self hA
  set T := A.toFun - z • A.domain.subtype with hT
  have : CompleteSpace T.range :=
    IsClosed.completeSpace_coe (hs := isClosed_range_sub hs hA.isClosed hz)
  rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  have hw : ∀ x : A.domain, ⟪conj z • v, (x : E)⟫_ℂ = ⟪v, A x⟫_ℂ := by
    intro x
    have h : ⟪v, A x - z • (x : E)⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self T x) hv
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h
    rw [inner_smul_left, Complex.conj_conj, h]
  have hmem : v ∈ A.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists v ⟨_, hw⟩
  have hgraph : (v, conj z • v) ∈ A.adjoint.graph :=
    (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨v, hmem⟩, rfl, LinearPMap.adjoint_apply_eq hA.dense_domain ⟨v, hmem⟩ hw⟩
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hgraph
  obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff A).mp hgraph
  have hz' : (conj z).im ≠ 0 := by simpa using hz
  have h0 : A x - conj z • (x : E) = 0 := by
    rw [sub_eq_zero]
    exact h2.trans (congrArg (conj z • ·) h1.symm)
  have hx := norm_le_of_apply_sub_eq hs hz' h0
  rw [norm_zero, mul_zero, norm_le_zero_iff] at hx
  exact h1.symm.trans hx

/-- Every non-real `z` is in the resolvent set of a self-adjoint operator. -/
private lemma mem_resolventSet (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) : z ∈ resolventSet A := by
  have hs := isFormalAdjoint_self hA
  set T := A.toFun - z • A.domain.subtype with hT
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := norm_le_of_apply_sub_eq hs hz (x := x) (y := 0) hx
    rw [norm_zero, mul_zero, norm_le_zero_iff] at h
    exact Subtype.ext h
  set e := LinearEquiv.ofBijective T ⟨hinj, surjective_sub hA hz⟩ with he
  have happ : ∀ y : E, A (e.symm y) - z • (e.symm y : E) = y := fun y => e.apply_symm_apply y
  refine ⟨(A.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous |z.im|⁻¹
    fun y => norm_le_of_apply_sub_eq hs hz (happ y), fun y => ⟨(e.symm y).2, happ y⟩, fun x => ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply x)

/-- **The resolvent of a self-adjoint operator.** -/
theorem proof : Stmt := by
  intro E _ _ _ A
  refine ⟨fun z R R' hR hR' => ?_, fun hA => ?_⟩
  · ext y
    obtain ⟨h, hy⟩ := hR.1 y
    have h' := hR'.2 ⟨R y, h⟩
    rw [hy] at h'
    exact h'.symm
  have hs := isFormalAdjoint_self hA
  refine ⟨fun z hz => mem_resolventSet hA hz, ?_, fun G hG z hz => ⟨?_, ?_, fun w hw => ?_, fun ψ => ?_⟩⟩
  · classical
    refine ⟨fun z => if hz : z.im ≠ 0 then (mem_resolventSet hA hz).choose else 0, fun z hz => ?_⟩
    simp only [dite_eq_left hz]
    exact (mem_resolventSet hA hz).choose_spec
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    obtain ⟨h, hy⟩ := (hG z hz).1 y
    exact norm_le_of_apply_sub_eq hs hz hy
  · have hz' : (conj z).im ≠ 0 := by simpa using hz
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    obtain ⟨ha, hu⟩ := (hG _ hz').1 u
    obtain ⟨hb, hv⟩ := (hG z hz).1 v
    have h : ⟪A ⟨G (conj z) u, ha⟩, G z v⟫_ℂ = ⟪G (conj z) u, A ⟨G z v, hb⟩⟫_ℂ := hs ⟨_, ha⟩ ⟨_, hb⟩
    calc ⟪G (conj z) u, v⟫_ℂ = ⟪G (conj z) u, A ⟨G z v, hb⟩ - z • G z v⟫_ℂ := by rw [hv]
      _ = ⟪A ⟨G (conj z) u, ha⟩ - conj z • G (conj z) u, G z v⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, Complex.conj_conj, h]
      _ = ⟪u, G z v⟫_ℂ := by rw [hu]
  · ext y
    obtain ⟨hb, hy⟩ := (hG w hw).1 y
    have h1 := (hG z hz).2 ⟨G w y, hb⟩
    have h2 : y = (A ⟨G w y, hb⟩ - z • G w y) + (z - w) • G w y := by
      rw [sub_smul, sub_add_sub_cancel, hy]
    have h3 : G z y = G w y + (z - w) • G z (G w y) := by
      conv_lhs => rw [h2]
      rw [map_add, map_smul, h1]
    change G z y - G w y = (z - w) • G z (G w y)
    rw [h3, add_sub_cancel_left]
  · obtain ⟨ha, hψ⟩ := (hG z hz).1 ψ
    have h0 : (⟪A ⟨G z ψ, ha⟩, G z ψ⟫_ℂ).im = 0 := im_inner_apply_self hs ⟨_, ha⟩
    have h : ⟪ψ, G z ψ⟫_ℂ = ⟪A ⟨G z ψ, ha⟩, G z ψ⟫_ℂ - conj z * ((‖G z ψ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => arg 2; rw [← hψ]
      rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [h, Complex.sub_im, h0, Complex.im_mul_ofReal, Complex.conj_im]
    ring

end UnboundedSpectral.SelfAdjointResolvent
