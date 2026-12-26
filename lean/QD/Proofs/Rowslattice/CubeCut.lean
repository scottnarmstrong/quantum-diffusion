module

public import QD.Proofs.Rowslattice.Blocks
public import QD.Lib.DiagonalResolvent
public import QD.Lib.ExtendCube
public import QD.Lib.OpNormBilin
public import QD.Lib.SiteBlockForms
public import QD.Defs.M13.RowsEvent

/-!
# Proposition 18.2, piece (a): the observed product from the cube to the lattice (Step 1)

proof of Proposition 18.2: "Applying (15.1) to the full column at `y` and the full adjoint column at `x`, extended by zero,
changes the product tested against `f_r` by less than every fixed inverse power of `r` on the two unit spheres". Deterministic
form: if `A₁ ψ` is within `β ‖ψ‖` of the cube vector `G₁ ψ` (extended by zero) for `ψ` at the site `y`, and `A₂^* ψ` within
`β ‖ψ‖` of `G₂^* ψ` for `ψ` at `x`, then the block `[A₂ g A₁]_{xy}` is within `F β (a₁ + a₂ + β)` of the cube block
`[G₂ diag(g) G₁]_{xy}` (`‖g‖_∞ ≤ F`, `‖A_i‖ ≤ a_i`). The cube block is the pairing `rowPair (rowVector G₂ G₁ ψ₂ ψ₁) g` of
Lemma 18.7 (`rowPair_rowVector`, `form_cubeVecAt`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Rowslattice

open QD.Lib.DiagonalResolvent

variable {M : ℕ} {Λ : Finset Site}

/-- The cube vector with the amplitudes `u` at the site `x` of the cube. -/
def cubeVecAt (x : Λ) (u : Fin M → ℂ) : Λ × Fin M → ℂ :=
  fun p => if p.1 = x then u p.2 else 0

/-- The coordinates of `vecAt x u`. -/
lemma vecAt_coord (x : Site) (u : Fin M → ℂ) (a : Site × Fin M) :
    (vecAt x u : Site × Fin M → ℂ) a = if a.1 = x then u a.2 else 0 := by
  obtain ⟨z, o⟩ := a
  rw [vecAt, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, basisVec, lp.single_apply, smul_eq_mul]
  by_cases hz : z = x
  · subst hz
    rw [ite_eq_left rfl, Finset.sum_eq_single o]
    · simp
    · intro o' _ ho
      rw [Pi.single_eq_of_ne (by simp [Ne.symm ho]), mul_zero]
    · simp
  · rw [ite_eq_right hz]
    refine Finset.sum_eq_zero fun o' _ => ?_
    rw [Pi.single_eq_of_ne (by simp [hz]), mul_zero]

lemma restrictToCube_vecAt {x : Site} (hx : x ∈ Λ) (u : Fin M → ℂ) :
    restrictToCube Λ (vecAt x u) = cubeVecAt ⟨x, hx⟩ u := by
  funext p
  rw [restrictToCube, vecAt_coord, cubeVecAt]
  simp only [Subtype.ext_iff]

lemma vecAt_support (x : Site) (u : Fin M → ℂ) (p : Site × Fin M) (hp : (vecAt x u : Site × Fin M → ℂ) p ≠ 0) :
    p.1 = x := by
  rw [vecAt_coord] at hp
  by_contra h
  exact hp (ite_eq_right h)

/-- The form of a cube matrix on vectors at two sites is the form of its block. -/
lemma form_cubeVecAt (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (u v : Fin M → ℂ) :
    star (cubeVecAt x u) ⬝ᵥ (Z *ᵥ cubeVecAt y v) = star u ⬝ᵥ (block Z x y *ᵥ v) := by
  have h1 : ∀ p, (Z *ᵥ cubeVecAt y v) p = ∑ o', Z p (y, o') * v o' := by
    intro p
    simp only [Matrix.mulVec, dotProduct, cubeVecAt, Fintype.sum_prod_type, mul_ite, mul_zero]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz
      exact Finset.sum_eq_zero fun o _ => ite_eq_right hz
    · simp
  simp only [dotProduct, Fintype.sum_prod_type, h1, cubeVecAt, Pi.star_apply]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    rfl
  · intro z _ hz
    exact Finset.sum_eq_zero fun o _ => by simp [hz]
  · simp

/-- The pairing of the row vector with a site function is the form of `G₂ diag(f) G₁`. -/
lemma rowPair_rowVector (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (f : Λ → ℂ) :
    M13.rowPair (rowVector G₂ G₁ ψ₂ ψ₁) f = star ψ₂ ⬝ᵥ ((G₂ * orbDiag f * G₁) *ᵥ ψ₁) := by
  have e : orbDiag (M := M) f = ∑ x, f x • siteProj M x := by
    ext p q
    simp only [orbDiag, siteProj, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  simp only [M13.rowPair, rowVector, e, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The form of `diag(g)` between two cube vectors is the inner product of their extensions by zero, with the multiplier. -/
lemma form_orbDiag_eq_inner {g : Site → ℂ} {F : ℝ} (hg : ∀ w, ‖g w‖ ≤ F) (a b : Λ × Fin M → ℂ) :
    star a ⬝ᵥ (orbDiag (fun q : Λ => g q.1) *ᵥ b) = ⟪extendCubeVec a, siteMultiplier M g (extendCubeVec b)⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  have e : ∀ i : Site × Fin M, inner ℂ ((extendCubeVec a : Hil M) i) ((siteMultiplier M g (extendCubeVec b) :
      Site × Fin M → ℂ) i) = (conj ((extendCubeVec a : Hil M) i) * g i.1) * (extendCubeVec b : Hil M) i := by
    intro i
    rw [siteMultiplier_coord hg, RCLike.inner_apply]
    ring
  simp only [e]
  rw [QD.Lib.ExtendCube.tsum_mul_extendCubeVec]
  simp only [orbDiag, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [QD.Lib.ExtendCube.extendCubeVec_apply, dite_eq_left q.1.2, mul_assoc]

/-- The cube block of `G₂ diag(g) G₁` as an inner product on the lattice. -/
lemma form_prod_eq_inner {g : Site → ℂ} {F : ℝ} (hg : ∀ w, ‖g w‖ ≤ F) (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (c₂ c₁ : Λ × Fin M → ℂ) :
    star c₂ ⬝ᵥ ((G₂ * orbDiag (fun q : Λ => g q.1) * G₁) *ᵥ c₁) =
      ⟪extendCubeVec (G₂ᴴ *ᵥ c₂), siteMultiplier M g (extendCubeVec (G₁ *ᵥ c₁))⟫_ℂ := by
  rw [← form_orbDiag_eq_inner hg, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma norm_siteMultiplier_apply_le {g : Site → ℂ} {F : ℝ} (hg : ∀ w, ‖g w‖ ≤ F) (hF : 0 ≤ F) (v : Hil M) :
    ‖siteMultiplier M g v‖ ≤ F * ‖v‖ := by
  have e : siteMultiplier M g v = siteMulLin g hg v := lp.ext (funext fun a => siteMultiplier_coord hg v a)
  rw [e]
  exact norm_siteMulLin_le g hg hF v

/-- The norm of the extension by zero: `‖ext w‖² = Re w^* w`. -/
lemma norm_extendCubeVec_sq (w : Λ × Fin M → ℂ) : ‖(extendCubeVec w : Hil M)‖ ^ 2 = (star w ⬝ᵥ w).re := by
  have h1 : ∀ x : Site, ‖(fun _ : Site => (1 : ℂ)) x‖ ≤ 1 := fun _ => by simp
  have e := form_orbDiag_eq_inner h1 w w
  have e1 : orbDiag (fun _ : Λ => (1 : ℂ)) = (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    rw [orbDiag, Matrix.diagonal_one]
  have e2 : siteMultiplier M (fun _ : Site => (1 : ℂ)) (extendCubeVec w) = extendCubeVec w :=
    lp.ext (funext fun a => by rw [siteMultiplier_coord h1, one_mul])
  rw [e1, Matrix.one_mulVec, e2, inner_self_eq_norm_sq_to_K] at e
  rw [e]
  norm_cast

lemma re_star_dotProduct_self (u : EuclideanSpace ℂ (Fin M)) : (star u.ofLp ⬝ᵥ u.ofLp).re = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma re_star_dotProduct_self' {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (star w ⬝ᵥ w).re = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma norm_extendCubeVec (w : Λ × Fin M → ℂ) : ‖(extendCubeVec w : Hil M)‖ = ‖WithLp.toLp 2 w‖ := by
  have h := norm_extendCubeVec_sq w
  rw [re_star_dotProduct_self'] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_cubeVecAt (x : Λ) (u : EuclideanSpace ℂ (Fin M)) : ‖WithLp.toLp 2 (cubeVecAt x u.ofLp)‖ = ‖u‖ := by
  have h1 := form_cubeVecAt (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x x u.ofLp u.ofLp
  have e : block (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x x = 1 := by
    ext a b
    simp only [block, Matrix.one_apply, Prod.mk.injEq, true_and]
  rw [Matrix.one_mulVec, e, Matrix.one_mulVec] at h1
  have h2 := congrArg Complex.re h1
  rw [re_star_dotProduct_self', re_star_dotProduct_self] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

lemma norm_extendCubeVec_mulVec_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ × Fin M → ℂ) :
    ‖(extendCubeVec (G *ᵥ w) : Hil M)‖ ≤ ‖G‖ * ‖WithLp.toLp 2 w‖ := by
  rw [norm_extendCubeVec]
  exact Matrix.l2_opNorm_mulVec G (WithLp.toLp 2 w)

/-- **Step 1, deterministic**: the block `[A₂ g A₁]_{xy}` on the lattice against the cube block `[G₂ diag(g) G₁]_{xy}`, for cube
matrices with `‖G_i‖ ≤ g_i`. -/
lemma matOpNorm_siteBlock_comp_sub_le (A₁ A₂ : Hil M →L[ℂ] Hil M) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    {g : Site → ℂ} {F g₁ g₂ β : ℝ} (hg : ∀ w, ‖g w‖ ≤ F) (hF : 0 ≤ F) (hβ : 0 ≤ β) (hg₁ : ‖G₁‖ ≤ g₁)
    (hg₂ : ‖G₂‖ ≤ g₂) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (h₁ : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = y) →
      ‖A₁ ψ - extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖)
    (h₂ : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x) →
      ‖ContinuousLinearMap.adjoint A₂ ψ - extendCubeVec (G₂ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖) :
    matOpNorm (siteBlock M (A₂ ∘L siteMultiplier M g ∘L A₁) x y -
        block (G₂ * orbDiag (fun q : Λ => g q.1) * G₁) ⟨x, hx⟩ ⟨y, hy⟩) ≤ F * β * (g₁ + g₂ + β) := by
  have hg₁0 : 0 ≤ g₁ := (norm_nonneg _).trans hg₁
  have hg₂0 : 0 ≤ g₂ := (norm_nonneg _).trans hg₂
  refine QD.Lib.OpNormBilin.matOpNorm_le_of_bilin _ (by positivity) fun u u' hu hu' => ?_
  set ψ₂ : Hil M := vecAt x u.ofLp
  set ψ₁ : Hil M := vecAt y u'.ofLp
  have hψ₂ : ‖ψ₂‖ = 1 := (QD.Lib.SiteBlockForms.norm_vecAt x u).trans hu
  have hψ₁ : ‖ψ₁‖ = 1 := (QD.Lib.SiteBlockForms.norm_vecAt y u').trans hu'
  have ea : restrictToCube Λ ψ₂ = cubeVecAt ⟨x, hx⟩ u.ofLp := restrictToCube_vecAt hx _
  have eb : restrictToCube Λ ψ₁ = cubeVecAt ⟨y, hy⟩ u'.ofLp := restrictToCube_vecAt hy _
  set a : Hil M := ContinuousLinearMap.adjoint A₂ ψ₂
  set a' : Hil M := extendCubeVec (G₂ᴴ *ᵥ restrictToCube Λ ψ₂)
  set b : Hil M := A₁ ψ₁
  set b' : Hil M := extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ₁)
  set m := siteMultiplier M g
  have hab : ‖a - a'‖ ≤ β := by
    have := h₂ ψ₂ (vecAt_support x u.ofLp)
    rwa [hψ₂, mul_one] at this
  have hbb : ‖b - b'‖ ≤ β := by
    have := h₁ ψ₁ (vecAt_support y u'.ofLp)
    rwa [hψ₁, mul_one] at this
  have hb' : ‖b'‖ ≤ g₁ := by
    refine (norm_extendCubeVec_mulVec_le _ _).trans ?_
    rw [eb, norm_cubeVecAt, hu', mul_one]
    exact hg₁
  have ha' : ‖a'‖ ≤ g₂ := by
    refine (norm_extendCubeVec_mulVec_le _ _).trans ?_
    rw [ea, norm_cubeVecAt, hu, mul_one, ← Matrix.star_eq_conjTranspose, norm_star]
    exact hg₂
  have hb : ‖b‖ ≤ g₁ + β := by
    have : b = b' + (b - b') := by abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add hb' hbb)
  have e1 : star u.ofLp ⬝ᵥ (siteBlock M (A₂ ∘L m ∘L A₁) x y *ᵥ u'.ofLp) = ⟪a, m b⟫_ℂ := by
    rw [QD.Lib.SiteBlockForms.form_siteBlock_two, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
  have e2 : star u.ofLp ⬝ᵥ (block (G₂ * orbDiag (fun q : Λ => g q.1) * G₁) ⟨x, hx⟩ ⟨y, hy⟩ *ᵥ u'.ofLp) =
      ⟪a', m b'⟫_ℂ := by
    have ea' : a' = extendCubeVec (G₂ᴴ *ᵥ cubeVecAt ⟨x, hx⟩ u.ofLp) := by
      simp only [a']
      rw [ea]
    have eb' : b' = extendCubeVec (G₁ *ᵥ cubeVecAt ⟨y, hy⟩ u'.ofLp) := by
      simp only [b']
      rw [eb]
    rw [← form_cubeVecAt, form_prod_eq_inner hg, ea', eb']
  rw [Matrix.sub_mulVec, dotProduct_sub, e1, e2]
  have e3 : ⟪a, m b⟫_ℂ - ⟪a', m b'⟫_ℂ = ⟪a - a', m b⟫_ℂ + ⟪a', m (b - b')⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  have k1 : ‖⟪a - a', m b⟫_ℂ‖ ≤ β * (F * (g₁ + β)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hab ((norm_siteMultiplier_apply_le hg hF b).trans
      (mul_le_mul_of_nonneg_left hb hF)) (norm_nonneg _) hβ)
  have k2 : ‖⟪a', m (b - b')⟫_ℂ‖ ≤ g₂ * (F * β) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul ha' ((norm_siteMultiplier_apply_le hg hF _).trans
      (mul_le_mul_of_nonneg_left hbb hF)) (norm_nonneg _) hg₂0)
  nlinarith [k1, k2]

end QD.Rowslattice
