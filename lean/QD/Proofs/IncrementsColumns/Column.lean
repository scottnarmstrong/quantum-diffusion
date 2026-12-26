module

public import QD.Lib.ResolventLimit
public import QD.Lib.SumPolarization
public import QD.Defs.M1.Matrices
public import QD.Defs.Model.Semicircle
public import QD.Defs.Setting.Boundary

/-!
# Lemma 20.3: the columns of the resolvent as functions of the matrix

Source: (the Ward identity). The entries `⟪e_a, (H - w)⁻¹ e_b⟫` are read as `QD.Lib.ResolventLimit.res`,
the limit of the resolvents of the truncations of `H`; the Ward identity and the bounds of the columns pass to the limit. No
calculus of `H` enters the bounds.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace QD.IncrementsColumns

open QD.Lib.LatticeSelfAdjoint QD.Lib.ResolventLimit

variable {M : ℕ}

/-- **The Ward identity** for the resolvent of a finite Hermitian matrix, read on one column. -/
lemma sum_norm_sq_inv_column {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : T.IsHermitian) {w : ℂ}
    (hw : w.im ≠ 0) (b : ι) :
    ∑ a, ‖(T - w • (1 : Matrix ι ι ℂ))⁻¹ a b‖ ^ 2 = ((T - w • (1 : Matrix ι ι ℂ))⁻¹ b b).im / w.im := by
  have hunit := (hermitian_resolvent hT hw).1
  set R := (T - w • (1 : Matrix ι ι ℂ))⁻¹ with hR
  set v : ι → ℂ := fun a => R a b with hv
  have hsolve : (T - w • (1 : Matrix ι ι ℂ)) *ᵥ v = Pi.single b 1 := by
    have h : (T - w • (1 : Matrix ι ι ℂ)) * R = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
    funext a
    have ha := congrFun (congrFun h a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at ha
    rw [Pi.single_apply]
    exact ha
  have hsq : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  have h1 : star v ⬝ᵥ (T *ᵥ v) - w * (star v ⬝ᵥ v) = conj (v b) := by
    have h := congrArg (fun u => star v ⬝ᵥ u) hsolve
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_single, mul_one] at h
    exact h
  have h2 : (star v ⬝ᵥ (T *ᵥ v)).im = 0 := hT.im_star_dotProduct_mulVec_self v
  have h3 := congrArg Complex.im h1
  rw [Complex.sub_im, h2, hsq, Complex.im_mul_ofReal, Complex.conj_im, zero_sub, neg_inj] at h3
  rw [eq_div_iff hw, mul_comm]
  exact h3

/-- The adjoint of the resolvent of a finite Hermitian matrix is the resolvent at the conjugate point. -/
lemma conj_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : T.IsHermitian) (w : ℂ) (a b : ι) :
    conj ((T - w • (1 : Matrix ι ι ℂ))⁻¹ a b) = (T - conj w • (1 : Matrix ι ι ℂ))⁻¹ b a := by
  have h : ((T - w • (1 : Matrix ι ι ℂ))⁻¹)ᴴ = (T - conj w • (1 : Matrix ι ι ℂ))⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hT.eq]
    rfl
  rw [← h, Matrix.conjTranspose_apply]
  rfl

lemma isHermitian_trunc {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (k : ℕ) : (trunc h k).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  change conj (h j.1 i.1) = h i.1 j.1
  rw [g.herm j.1 i.1]

lemma truncRes_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (w : ℂ) {a b : Site × Fin M} {k : ℕ} (ha : a ∈ ball M k) (hb : b ∈ ball M k) :
    truncRes w a b k h = (trunc h k - w • (1 : Matrix (ball M k) (ball M k) ℂ))⁻¹ ⟨a, ha⟩ ⟨b, hb⟩ :=
  dite_eq_left ⟨g, ha, hb⟩

lemma tendsto_res {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (a b : Site × Fin M) :
    Tendsto (fun k => truncRes w a b k h) atTop (𝓝 (res w a b h)) := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  rw [res_eq g hΦ hw]
  exact tendsto_truncRes g hΦ hw a b

lemma eventually_subset_ball (F : Finset (Site × Fin M)) : ∀ᶠ k in atTop, F ⊆ ball M k := by
  filter_upwards [eventually_ge_atTop (F.sup fun p => supDist p.1 0)] with k hk p hp
  exact mem_ball.2 ((Finset.le_sup (f := fun p : Site × Fin M => supDist p.1 0) hp).trans hk)

/-- The Ward identity bounds every finite part of a column of the resolvent by the imaginary part of its diagonal entry. -/
lemma sum_norm_sq_res_le_im {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (F : Finset (Site × Fin M))
    (b : Site × Fin M) : ∑ a ∈ F, ‖res w a b h‖ ^ 2 ≤ (res w b b h).im / w.im := by
  have h1 : Tendsto (fun k => ∑ a ∈ F, ‖truncRes w a b k h‖ ^ 2) atTop (𝓝 (∑ a ∈ F, ‖res w a b h‖ ^ 2)) :=
    tendsto_finsetSum F fun a _ => (tendsto_res g hw a b).norm.pow 2
  have h2 : Tendsto (fun k => (truncRes w b b k h).im / w.im) atTop (𝓝 ((res w b b h).im / w.im)) :=
    ((Complex.continuous_im.tendsto _).comp (tendsto_res g hw b b)).div_const _
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [eventually_subset_ball (insert b F)] with k hk
  have hb : b ∈ ball M k := hk (Finset.mem_insert_self _ _)
  have hF : F ⊆ ball M k := (Finset.subset_insert _ _).trans hk
  rw [truncRes_eq g w hb hb, ← sum_norm_sq_inv_column (isHermitian_trunc g k) hw ⟨b, hb⟩]
  calc ∑ a ∈ F, ‖truncRes w a b k h‖ ^ 2 ≤ ∑ a ∈ ball M k, ‖truncRes w a b k h‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => sq_nonneg _
    _ = _ := by
        rw [← Finset.sum_coe_sort (ball M k) fun a => ‖truncRes w a b k h‖ ^ 2]
        exact Finset.sum_congr rfl fun i _ => by rw [truncRes_eq g w i.2 hb]

lemma sum_norm_sq_res_le_diag {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (F : Finset (Site × Fin M))
    (b : Site × Fin M) : ∑ a ∈ F, ‖res w a b h‖ ^ 2 ≤ ‖res w b b h‖ / |w.im| := by
  refine (sum_norm_sq_res_le_im g hw F b).trans ((le_abs_self _).trans ?_)
  rw [abs_div]
  exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)

lemma norm_res_diag_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (b : Site × Fin M) :
    ‖res w b b h‖ ≤ |w.im|⁻¹ := by
  have h1 := sum_norm_sq_res_le_diag g hw {b} b
  rw [Finset.sum_singleton, sq, div_eq_inv_mul] at h1
  rcases (norm_nonneg (res w b b h)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  exact le_of_mul_le_mul_right h1 h0

lemma sum_norm_sq_res_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (F : Finset (Site × Fin M))
    (b : Site × Fin M) : ∑ a ∈ F, ‖res w a b h‖ ^ 2 ≤ |w.im|⁻¹ ^ 2 := by
  refine (sum_norm_sq_res_le_diag g hw F b).trans ?_
  rw [div_eq_mul_inv, sq]
  exact mul_le_mul_of_nonneg_right (norm_res_diag_le g hw b) (by positivity)

/-- `G(w)^* = G(w̄)`, entry by entry. -/
lemma conj_res {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (a b : Site × Fin M) :
    conj (res w a b h) = res (conj w) b a h := by
  have hw' : (conj w).im ≠ 0 := by
    rwa [Complex.conj_im, neg_ne_zero]
  have h1 := (Complex.continuous_conj.tendsto _).comp (tendsto_res g hw a b)
  refine tendsto_nhds_unique h1 ((tendsto_res g hw' b a).congr' ?_)
  filter_upwards [eventually_subset_ball {a, b}] with k hk
  have ha : a ∈ ball M k := hk (Finset.mem_insert_self _ _)
  have hb : b ∈ ball M k := hk (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Function.comp_apply, truncRes_eq g w ha hb, truncRes_eq g (conj w) hb ha,
    conj_inv_apply (isHermitian_trunc g k)]

/-- The block `G_{x x₀}(w)` as a function of the matrix alone. -/
noncomputable def colBlock (w : ℂ) (x₀ x : Site) (h : Mat M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => res w (x, o) (x₀, o') h

/-- `M⁻¹ ‖G_{x x₀}(w)‖²_HS`, as a function of the matrix alone. -/
noncomputable def mass (w : ℂ) (x₀ x : Site) (h : Mat M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ o, ∑ o', ‖res w (x, o) (x₀, o') h‖ ^ 2

lemma mass_nonneg (w : ℂ) (x₀ x : Site) (h : Mat M) : 0 ≤ mass w x₀ x h :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma measurable_mass {w : ℂ} (hw : w.im ≠ 0) (x₀ x : Site) : Measurable (mass (M := M) w x₀ x) :=
  (Finset.measurable_fun_sum _ fun o _ => Finset.measurable_fun_sum _ fun o' _ =>
    ((measurable_res hw (x, o) (x₀, o')).norm.pow_const 2)).const_mul _

lemma hsNorm_sq_colBlock (w : ℂ) (x₀ x : Site) (h : Mat M) :
    (M : ℝ)⁻¹ * hsNorm (colBlock w x₀ x h) ^ 2 = mass w x₀ x h := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

lemma sum_mass_eq (w : ℂ) (x₀ : Site) (S : Finset Site) (h : Mat M) :
    ∑ x ∈ S, mass w x₀ x h =
      (M : ℝ)⁻¹ * ∑ o', ∑ a ∈ S ×ˢ (Finset.univ : Finset (Fin M)), ‖res w a (x₀, o') h‖ ^ 2 := by
  unfold mass
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun o' _ => (Finset.sum_product _ _ fun a => ‖res w a (x₀, o') h‖ ^ 2).symm

/-- The whole weightless column is bounded by `η⁻²`. -/
lemma sum_mass_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (x₀ : Site) (S : Finset Site) :
    ∑ x ∈ S, mass w x₀ x h ≤ |w.im|⁻¹ ^ 2 := by
  rw [sum_mass_eq]
  have h1 := QD.Lib.SumPolarization.inv_card_mul_sum_le (sq_nonneg |w.im|⁻¹) fun o' : Fin M =>
    sum_norm_sq_res_le g hw (S ×ˢ Finset.univ) (x₀, o')
  rwa [Fintype.card_fin] at h1

/-- The Ward bound of the column by the diagonal block. -/
lemma sum_mass_le_diag {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {w : ℂ} (hw : w.im ≠ 0) (x₀ : Site) (S : Finset Site) {D : ℝ}
    (hD : 0 ≤ D) (hdiag : ∀ o, ‖res w (x₀, o) (x₀, o) h‖ ≤ D) : ∑ x ∈ S, mass w x₀ x h ≤ D / |w.im| := by
  rw [sum_mass_eq]
  have h1 := QD.Lib.SumPolarization.inv_card_mul_sum_le (div_nonneg hD (abs_nonneg w.im)) fun o' : Fin M =>
    (sum_norm_sq_res_le_diag g hw (S ×ˢ Finset.univ) (x₀, o')).trans
      (div_le_div_of_nonneg_right (hdiag o') (abs_nonneg _))
  rwa [Fintype.card_fin] at h1

/-- For a calculus `Φ` of `H`, the block of `Φ` is the block read from the matrix. -/
lemma siteBlock_calculus {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {w : ℂ} (hw : w.im ≠ 0) (x₀ x : Site) :
    siteBlock M (Φ fun s => ((s : ℂ) - w)⁻¹) x x₀ = colBlock w x₀ x h := by
  ext o o'
  exact (res_eq g hΦ hw (x, o) (x₀, o')).symm

/-- The block of the adjoint is the block at the conjugate point. -/
lemma siteBlock_adjoint_calculus {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {w : ℂ} (hw : w.im ≠ 0) (x₀ x : Site) :
    siteBlock M (ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - w)⁻¹)) x x₀ = colBlock (conj w) x₀ x h := by
  ext o o'
  change ⟪basisVec x o, ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - w)⁻¹) (basisVec x₀ o')⟫_ℂ =
    res (conj w) (x, o) (x₀, o') h
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, ← res_eq g hΦ hw (x₀, o') (x, o), conj_res g hw]

end QD.IncrementsColumns
