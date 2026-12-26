module

public import QD.Proofs.M5Block.Net

/-!
# Blocks of a matrix along a set of coordinates (for Step 1 of Lemma 9.8)

For a Finset `L` of coordinates and its complement indexed by `Fin k`: restriction and extension of vectors, the Schur
determinant formula, the event `‖H_{LL} v‖ ≤ B ‖v‖` (it has probability at least `1/2`), and the lower bound
`|det(Λ_L + H_{LL})| ≥ 2^{-|L|} ∏ |λ_l|` on that event when `|λ_l| ≥ 2B`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace QD.M5Block

open QD.Lib (nv)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma nv_sq_eq_sum (x : n → ℂ) : nv x ^ 2 = ∑ a, ‖x a‖ ^ 2 := by
  rw [QD.Lib.nv, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

lemma nv_diagonal_mulVec_le {d : n → ℂ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ a, ‖d a‖ ≤ c) (y : n → ℂ) :
    nv (Matrix.diagonal d *ᵥ y) ≤ c * nv y := by
  have h : nv (Matrix.diagonal d *ᵥ y) ^ 2 ≤ (c * nv y) ^ 2 := by
    rw [nv_sq_eq_sum, mul_pow, nv_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd a) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (nv_nonneg _) (mul_nonneg hc (nv_nonneg y)) two_ne_zero).1 h

omit [DecidableEq n] in
lemma nv_restrict_le (L : Finset n) (y : n → ℂ) : nv (fun l : L => y l) ≤ nv y := by
  have h : nv (fun l : L => y l) ^ 2 ≤ nv y ^ 2 := by
    rw [nv_sq_eq_sum, nv_sq_eq_sum, Finset.sum_coe_sort L (fun a => ‖y a‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun a _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (nv_nonneg _) (nv_nonneg _) two_ne_zero).1 h

/-- Extension by zero of a vector on `L`. -/
def extL (L : Finset n) (v : L → ℂ) : n → ℂ := fun a => if h : a ∈ L then v ⟨a, h⟩ else 0

lemma sum_extL {L : Finset n} (f : n → ℂ → ℝ) (hf : ∀ a, f a 0 = 0) (v : L → ℂ) :
    ∑ a, f a (extL L v a) = ∑ l : L, f l (v l) := by
  rw [← Finset.sum_subset (Finset.subset_univ L) fun a _ ha => by simp [extL, ha, hf],
    ← Finset.sum_coe_sort L]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [extL, l.2]

lemma nv_extL (L : Finset n) (v : L → ℂ) : nv (extL L v) = nv v := by
  have h : nv (extL L v) ^ 2 = nv v ^ 2 := by
    rw [nv_sq_eq_sum, nv_sq_eq_sum]
    exact sum_extL (fun _ z => ‖z‖ ^ 2) (fun _ => by simp) v
  exact (pow_left_inj₀ (nv_nonneg _) (nv_nonneg _) two_ne_zero).1 h

lemma restrict_mulVec_extL (L : Finset n) (X : Matrix n n ℂ) (v : L → ℂ) :
    (fun l : L => (X *ᵥ extL L v) l) = X.submatrix (↑) (↑) *ᵥ v := by
  funext l
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ L) fun a _ ha => by simp [extL, ha],
    ← Finset.sum_coe_sort L]
  refine Finset.sum_congr rfl fun l' _ => ?_
  simp [extL, l'.2]

/-! ### The complement of `L` and the Schur formula -/

/-- The complement of `L`, as a Finset. -/
abbrev compL (L : Finset n) : Finset n := Finset.univ.filter (· ∉ L)

/-- The number of coordinates outside `L`. -/
abbrev kS (L : Finset n) : ℕ := Fintype.card {a // a ∉ L}

/-- The coordinates outside `L`, indexed by `Fin k`. -/
noncomputable def embS (L : Finset n) : Fin (kS L) ↪ n :=
  (Fintype.equivFin {a // a ∉ L}).symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma embS_not_mem (L : Finset n) (i : Fin (kS L)) : embS L i ∉ L :=
  ((Fintype.equivFin {a // a ∉ L}).symm i).2

/-- `L ⊕ Fin k ≃ n`. -/
noncomputable def sigmaL (L : Finset n) : L ⊕ Fin (kS L) ≃ n :=
  (Equiv.sumCongr (Equiv.refl L) (Fintype.equivFin {a // a ∉ L}).symm).trans (Equiv.sumCompl (· ∈ L))

/-- The Schur determinant formula along `L`. -/
lemma det_schur (L : Finset n) (Y : Matrix n n ℂ) (hA : (Y.submatrix ((↑) : L → n) ((↑) : L → n)).det ≠ 0) :
    Y.det = (Y.submatrix ((↑) : L → n) ((↑) : L → n)).det * (Y.submatrix (embS L) (embS L) -
      Y.submatrix (embS L) ((↑) : L → n) * (Y.submatrix ((↑) : L → n) ((↑) : L → n))⁻¹ *
        Y.submatrix ((↑) : L → n) (embS L)).det := by
  rw [← Matrix.det_submatrix_equiv_self (sigmaL L) Y, ← Matrix.fromBlocks_toBlocks (Y.submatrix (sigmaL L) (sigmaL L))]
  have h11 : (Y.submatrix (sigmaL L) (sigmaL L)).toBlocks₁₁ = Y.submatrix ((↑) : L → n) (↑) := rfl
  have h12 : (Y.submatrix (sigmaL L) (sigmaL L)).toBlocks₁₂ = Y.submatrix ((↑) : L → n) (embS L) := rfl
  have h21 : (Y.submatrix (sigmaL L) (sigmaL L)).toBlocks₂₁ = Y.submatrix (embS L) ((↑) : L → n) := rfl
  have h22 : (Y.submatrix (sigmaL L) (sigmaL L)).toBlocks₂₂ = Y.submatrix (embS L) (embS L) := rfl
  rw [h11, h12, h21, h22]
  let _ := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hA)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-! ### The event `‖H_{LL} v‖ ≤ B ‖v‖` -/

/-- The event that the block of `gue s g` on `L` has norm at most `B`. -/
def goodL (s B : ℝ) (L : Finset n) : Set (n × n → ℝ) :=
  {g | ∀ v : L → ℂ, nv ((gue s g).submatrix ((↑) : L → n) (↑) *ᵥ v) ≤ B * nv v}

omit [DecidableEq n] in
lemma measurableSet_goodL (s B : ℝ) (L : Finset n) : MeasurableSet (goodL s B L) := by
  refine IsClosed.measurableSet ?_
  have : goodL s B L = ⋂ v : L → ℂ, {g | nv ((gue s g).submatrix ((↑) : L → n) (↑) *ᵥ v) ≤ B * nv v} := by
    ext g
    simp [goodL]
  rw [this]
  refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
  unfold QD.Lib.nv
  have hc := continuous_gue (n := n) s
  fun_prop

lemma half_le_noise_goodL {K : ℝ} (hK : 0 < K) (hM : 3 ≤ Fintype.card n) {s : ℝ} (hs : s ≠ 0)
    (hsK : s ^ 2 ≤ K / Fintype.card n) {B : ℝ} (hB : opB K ≤ B) (L : Finset n) :
    1 / 2 ≤ noise n (goodL s B L) := by
  have hsub : (goodL s B L)ᶜ ⊆ {g | ∃ x, opB K * nv x < nv (gue s g *ᵥ x)} := by
    intro g hg
    simp only [goodL, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨v, hv⟩ := hg
    refine ⟨extL L v, ?_⟩
    by_contra hcon
    push Not at hcon
    rw [← restrict_mulVec_extL] at hv
    have := (nv_restrict_le L (gue s g *ᵥ extL L v)).trans hcon
    rw [nv_extL] at this
    nlinarith [nv_nonneg v]
  have hbad := (measure_mono hsub).trans (noise_bad_le hK hM hs hsK)
  have hsum := measure_add_measure_compl (μ := noise n) (measurableSet_goodL s B L)
  rw [measure_univ] at hsum
  have h1 : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ noise n (goodL s B L) + 1 / 2 := by
    rw [ENNReal.add_halves]
    calc (1 : ℝ≥0∞) = noise n (goodL s B L) + noise n (goodL s B L)ᶜ := hsum.symm
      _ ≤ noise n (goodL s B L) + 1 / 2 := add_le_add le_rfl hbad
  exact (ENNReal.add_le_add_iff_right (by norm_num)).1 h1

omit [Fintype n] in
/-- On the event, `|det(Λ_L + H_{LL})| ≥ 2^{-|L|} ∏ |λ_l|` when all `|λ_l| ≥ 2B`, `B > 0`. -/
lemma det_block_ge {L : Finset n} {lam : L → ℝ} {B : ℝ} (hB : 0 < B) (hlam : ∀ l, 2 * B ≤ |lam l|)
    {K : Matrix L L ℂ} (hK : ∀ v, nv (K *ᵥ v) ≤ B * nv v) :
    (1 / 2) ^ Fintype.card L * ∏ l, |lam l| ≤ ‖(Matrix.diagonal (fun l => (lam l : ℂ)) + K).det‖ := by
  have hne : ∀ l, lam l ≠ 0 := fun l h => by
    have := hlam l
    rw [h, abs_zero] at this
    linarith
  set Dinv := Matrix.diagonal fun l => ((lam l)⁻¹ : ℂ)
  have hfac : Matrix.diagonal (fun l => (lam l : ℂ)) + K = Matrix.diagonal (fun l => (lam l : ℂ)) * (1 + Dinv * K) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have : (fun l => (lam l : ℂ) * ((lam l)⁻¹ : ℂ)) = fun _ => 1 := funext fun l => by
      rw [mul_inv_cancel₀ (by exact_mod_cast hne l)]
    rw [this, Matrix.diagonal_one, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun l _ => abs_nonneg _)
  refine pow_le_norm_det (by norm_num) fun v => ?_
  have hD : nv (Dinv *ᵥ (K *ᵥ v)) ≤ (1 / (2 * B)) * nv (K *ᵥ v) := by
    refine nv_diagonal_mulVec_le (by positivity) (fun l => ?_) _
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, one_div]
    exact inv_anti₀ (by positivity) (hlam l)
  have h1 : nv (Dinv *ᵥ (K *ᵥ v)) ≤ 1 / 2 * nv v := by
    refine hD.trans ?_
    have := mul_le_mul_of_nonneg_left (hK v) (by positivity : (0 : ℝ) ≤ 1 / (2 * B))
    refine this.trans (le_of_eq ?_)
    field_simp
  have e : (1 + Dinv * K) *ᵥ v = v + Dinv *ᵥ (K *ᵥ v) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rw [e]
  have h2 : nv v ≤ nv (v + Dinv *ᵥ (K *ᵥ v)) + nv (Dinv *ᵥ (K *ᵥ v)) := by
    have := nv_sub_le (v + Dinv *ᵥ (K *ᵥ v)) (Dinv *ᵥ (K *ᵥ v))
    rwa [add_sub_cancel_right] at this
  linarith

end QD.M5Block
