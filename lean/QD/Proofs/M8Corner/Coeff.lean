module

public import QD.Proofs.M8Corner.Gauss
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

/-!
# Lemma 13.14: the interpolation coefficient

For a Gaussian `p × p` matrix `Z` and an independent Gaussian row `b`, `Z` is invertible almost surely and each entry of `b Z⁻¹`
is at most `T` outside a small probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace QD.M8Corner

/-- The determinant expanded along a replaced row. -/
lemma det_updateRow_eq_sum {p : ℕ} (Z : Matrix (Fin p) (Fin p) ℂ) (j : Fin p) (v : Fin p → ℂ) :
    (Z.updateRow j v).det = ∑ k, v k * (Z.updateRow j (Pi.single k 1)).det := by
  have h := congrFun (congrFun (Matrix.mul_adjugate (Z.updateRow j v)) j) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.updateRow_idem]

lemma continuous_cg_apply {m : Type*} (j : m) : Continuous fun g : m × Bool → ℝ => cg g j := by
  unfold cg
  fun_prop

lemma cg_merge {m : Type*} (s : m × Bool → Prop) [DecidablePred s] (t : m → Prop) [DecidablePred t]
    (hs : ∀ x, s x ↔ t x.1) (g g' : m × Bool → ℝ) (j : m) : cg (merge s g g') j = if t j then cg g' j else cg g j := by
  simp only [cg, merge, hs]
  split_ifs <;> rfl

/-- A square matrix of independent complex Gaussians is almost surely invertible. -/
lemma measure_det_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ℕ) (f : Fin p × Fin p → κ)
    (hf : Function.Injective f) :
    stdGaussianVec (κ × Bool) {g | (Matrix.of fun i j => cg g (f (i, j))).det = 0} = 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    set A : (κ × Bool → ℝ) → Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := fun g => Matrix.of fun i j => cg g (f (i, j))
      with hA
    set a : (κ × Bool → ℝ) → Fin (p + 1) → ℂ := fun g k => ((A g).updateRow 0 (Pi.single k 1)).det with ha
    have hmin : stdGaussianVec (κ × Bool) {g | a g 0 = 0} = 0 := by
      have hf' : Function.Injective fun q : Fin p × Fin p => f (q.1.succ, q.2.succ) := by
        intro q q' h
        have h1 := Prod.ext_iff.1 (hf h)
        exact Prod.ext (Fin.succ_injective _ h1.1) (Fin.succ_injective _ h1.2)
      have e : ∀ g, a g 0 = (Matrix.of fun i j : Fin p => cg g (f (i.succ, j.succ))).det := by
        intro g
        simp only [ha]
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
        · rw [Matrix.updateRow_self, Pi.single_eq_same, Fin.val_zero, pow_zero, one_mul, one_mul]
          congr 1
        · intro j _ hj
          rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
        · simp
      simp_rw [e]
      exact ih _ hf'
    have hE : MeasurableSet {g | (A g).det = 0} := by
      have hc : Continuous fun g => (A g).det :=
        (continuous_matrix fun i j => continuous_cg_apply (f (i, j))).matrix_det
      exact (isClosed_eq hc continuous_const).measurableSet
    have key : ∀ g, a g 0 ≠ 0 →
        stdGaussianVec (κ × Bool) {g' | merge (fun x => ∃ k, x.1 = f (0, k)) g g' ∈ {g | (A g).det = 0}} = 0 := by
      intro g hg
      have hs : ∀ g', (A (merge (fun x => ∃ k, x.1 = f (0, k)) g g')).det = ∑ k, a g k * cg g' (f (0, k)) := by
        intro g'
        set B := A (merge (fun x => ∃ k, x.1 = f (0, k)) g g') with hB
        have hrow : ∀ v, B.updateRow 0 v = (A g).updateRow 0 v := by
          intro v
          ext i j
          rcases eq_or_ne i 0 with rfl | hi
          · simp
          · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
            simp only [hB, hA, Matrix.of_apply]
            rw [cg_merge _ (fun y => ∃ k, y = f (0, k)) (fun _ => Iff.rfl), ite_eq_right]
            rintro ⟨k, hk⟩
            exact hi (Prod.ext_iff.1 (hf hk)).1
        have h0 : ∀ k, B 0 k = cg g' (f (0, k)) := by
          intro k
          simp only [hB, hA, Matrix.of_apply]
          rw [cg_merge _ (fun y => ∃ k, y = f (0, k)) (fun _ => Iff.rfl), ite_eq_left ⟨k, rfl⟩]
        conv_lhs => rw [← Matrix.updateRow_eq_self B 0]
        rw [det_updateRow_eq_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h0, hrow, mul_comm]
      have hσ : 0 < ∑ k, ‖a g k‖ ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, by positivity⟩
      have hh : Function.Injective fun k : Fin (p + 1) => f (0, k) := fun k k' h => (Prod.ext_iff.1 (hf h)).2
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      rw [zero_add]
      have hr : (0 : ℝ) < ε * √(∑ k, ‖a g k‖ ^ 2) := mul_pos (by exact_mod_cast hε) (Real.sqrt_pos.2 hσ)
      refine (measure_mono fun g' hg' => ?_).trans ((measure_small_form hh (a g) hσ
        (ε * √(∑ k, ‖a g k‖ ^ 2))).trans ?_)
      · have h1 : ∑ k, a g k * cg g' (f (0, k)) = 0 := (hs g').symm.trans hg'
        simpa only [Set.mem_ofPred_eq, h1, Complex.zero_re, abs_zero] using hr
      · rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hσ).ne', ENNReal.ofReal_coe_nnreal]
    change stdGaussianVec (κ × Bool) {g | (A g).det = 0} = 0
    rw [measure_resample (fun x => ∃ k, x.1 = f (0, k)) hE]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hmin] with g hg
    exact key g hg

/-! ### The coefficient `b Z⁻¹` -/

variable {p : ℕ}

/-- The first `p` rows of the noise: the matrix `Z`. -/
def noiseZ (g : (Fin (p + 1) × Fin p) × Bool → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j => cg g (i.castSucc, j)

/-- The last row of the noise: the row `b`. -/
def noiseB (g : (Fin (p + 1) × Fin p) × Bool → ℝ) (j : Fin p) : ℂ :=
  cg g (Fin.last p, j)

lemma continuous_noiseZ : Continuous (noiseZ (p := p)) :=
  continuous_matrix fun i j => continuous_cg_apply (i.castSucc, j)

lemma continuous_noiseB : Continuous (noiseB (p := p)) :=
  continuous_pi fun j => continuous_cg_apply (Fin.last p, j)

lemma measure_ratio (j : Fin p) {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    stdGaussianVec ((Fin (p + 1) × Fin p) × Bool)
        {g | T * ‖(noiseZ g).det‖ < ‖((noiseZ g).updateRow j (noiseB g)).det‖} ≤
      ENNReal.ofReal (s + 2 / (T * s) ^ 2) := by
  refine measure_resample_le (fun x => x.1.1 = j.castSucc ∨ x.1.1 = Fin.last p) ?_ fun g => ?_
  · exact (isOpen_lt (continuous_const.mul continuous_noiseZ.matrix_det.norm)
      (continuous_noiseZ.matrix_updateRow j continuous_noiseB).matrix_det.norm).measurableSet
  set a : Fin p → ℂ := fun k => ((noiseZ g).updateRow j (Pi.single k 1)).det with ha
  have hc : ∀ (g' : (Fin (p + 1) × Fin p) × Bool → ℝ) (y : Fin (p + 1) × Fin p),
      cg (merge (fun x => x.1.1 = j.castSucc ∨ x.1.1 = Fin.last p) g g') y =
        if y.1 = j.castSucc ∨ y.1 = Fin.last p then cg g' y else cg g y :=
    fun g' y => cg_merge _ (fun y => y.1 = j.castSucc ∨ y.1 = Fin.last p) (fun _ => Iff.rfl) g g' y
  have hrow : ∀ g' v, (noiseZ (merge (fun x => x.1.1 = j.castSucc ∨ x.1.1 = Fin.last p) g g')).updateRow j v =
      (noiseZ g).updateRow j v := by
    intro g' v
    ext i k
    rcases eq_or_ne i j with rfl | hi
    · simp
    · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
      simp only [noiseZ, Matrix.of_apply]
      rw [hc, ite_eq_right]
      rintro (h | h)
      · exact hi (Fin.castSucc_injective _ h)
      · exact Fin.castSucc_ne_last _ h
  have h1 : ∀ g', (noiseZ (merge (fun x => x.1.1 = j.castSucc ∨ x.1.1 = Fin.last p) g g')).det =
      ∑ k, a k * cg g' (j.castSucc, k) := by
    intro g'
    conv_lhs => rw [← Matrix.updateRow_eq_self (noiseZ _) j]
    rw [det_updateRow_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow, mul_comm]
    simp only [noiseZ, Matrix.of_apply, hc, true_or, ite_true]
    rfl
  have h2 : ∀ g', ((noiseZ (merge (fun x => x.1.1 = j.castSucc ∨ x.1.1 = Fin.last p) g g')).updateRow j
      (noiseB (merge (fun x => x.1.1 = j.castSucc ∨ x.1.1 = Fin.last p) g g'))).det =
      ∑ k, a k * cg g' (Fin.last p, k) := by
    intro g'
    rw [hrow, det_updateRow_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    simp only [noiseB, hc, or_true, ite_true]
    rfl
  simp only [Set.mem_ofPred_eq, h1, h2]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg ‖a k‖) with h0 | h0
  · have hz : ∀ k, a k = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖a k‖).1 h0.symm k (Finset.mem_univ _)
      simpa using this
    simp [hz]
  set σ := √(∑ k, ‖a k‖ ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 h0
  have hσ2 : σ ^ 2 = ∑ k, ‖a k‖ ^ 2 := Real.sq_sqrt h0.le
  have hj : Function.Injective fun k : Fin p => (j.castSucc, k) := fun k k' h => (Prod.ext_iff.1 h).2
  have hl : Function.Injective fun k : Fin p => (Fin.last p, k) := fun k k' h => (Prod.ext_iff.1 h).2
  refine (measure_mono (t := {g' | |(∑ k, a k * cg g' (j.castSucc, k)).re| < s * σ} ∪
    {g' | T * (s * σ) ≤ ‖∑ k, a k * cg g' (Fin.last p, k)‖}) fun g' hg' => ?_).trans ((measure_union_le _ _).trans ?_)
  · rcases lt_or_ge |(∑ k, a k * cg g' (j.castSucc, k)).re| (s * σ) with h | h
    · exact Or.inl h
    · exact Or.inr ((mul_le_mul_of_nonneg_left (h.trans (Complex.abs_re_le_norm _)) hT.le).trans (le_of_lt hg'))
  · rw [ENNReal.ofReal_add hs.le (by positivity)]
    refine add_le_add ((measure_small_form hj a h0 (s * σ)).trans (le_of_eq ?_))
      ((measure_tail_form hl a (by positivity)).trans (le_of_eq ?_))
    · rw [← hσ, mul_div_cancel_right₀ _ hσ0.ne']
    · rw [← hσ2]
      congr 1
      field_simp

/-- The coefficient row `(-b Z⁻¹, 1)` of the combination of the auxiliary rows that gives `w`. -/
noncomputable def coeffRow (g : (Fin (p + 1) × Fin p) × Bool → ℝ) : Fin (p + 1) → ℂ :=
  Fin.snoc (α := fun _ => ℂ) (-(noiseB g ᵥ* (noiseZ g)⁻¹)) 1

/-- The good event for the coefficient: `Z` invertible and the Cramer ratios at most `T`. -/
def CoeffGood (T : ℝ) (g : (Fin (p + 1) × Fin p) × Bool → ℝ) : Prop :=
  (noiseZ g).det ≠ 0 ∧ ∀ j, ‖((noiseZ g).updateRow j (noiseB g)).det‖ ≤ T * ‖(noiseZ g).det‖

lemma measure_not_coeffGood {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    stdGaussianVec ((Fin (p + 1) × Fin p) × Bool) {g | ¬ CoeffGood T g} ≤
      ENNReal.ofReal (p * (s + 2 / (T * s) ^ 2)) := by
  have hf : Function.Injective fun q : Fin p × Fin p => (q.1.castSucc, q.2) := by
    intro q q' h
    have h1 := Prod.ext_iff.1 h
    exact Prod.ext (Fin.castSucc_injective _ h1.1) h1.2
  have h0 : stdGaussianVec ((Fin (p + 1) × Fin p) × Bool) {g | (noiseZ g).det = 0} = 0 :=
    measure_det_eq_zero p _ hf
  refine (measure_mono (t := {g | (noiseZ g).det = 0} ∪
    ⋃ j, {g | T * ‖(noiseZ g).det‖ < ‖((noiseZ g).updateRow j (noiseB g)).det‖}) fun g hg => ?_).trans
    ((measure_union_le _ _).trans ?_)
  · by_cases h : (noiseZ g).det = 0
    · exact Or.inl h
    refine Or.inr (Set.mem_iUnion.2 ?_)
    by_contra hc
    push Not at hc
    exact hg ⟨h, fun j => not_lt.1 (hc j)⟩
  rw [h0, zero_add]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => measure_ratio j hT hs).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

lemma sum_normSq_coeffRow {T : ℝ} {g : (Fin (p + 1) × Fin p) × Bool → ℝ} (h : CoeffGood T g) :
    1 ≤ ∑ a, ‖coeffRow g a‖ ^ 2 ∧ ∑ a, ‖coeffRow g a‖ ^ 2 ≤ 1 + p * T ^ 2 := by
  have e : ∑ a, ‖coeffRow g a‖ ^ 2 = 1 + ∑ j, ‖(noiseB g ᵥ* (noiseZ g)⁻¹) j‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc, add_comm]
    simp [coeffRow]
  have hb : ∀ j, ‖(noiseB g ᵥ* (noiseZ g)⁻¹) j‖ ≤ T := by
    intro j
    have h1 : (noiseB g ᵥ* (noiseZ g).adjugate) j = ((noiseZ g).updateRow j (noiseB g)).det := by
      rw [det_updateRow_eq_sum]
      simp only [Matrix.vecMul, dotProduct, Matrix.adjugate_apply]
    rw [Matrix.inv_def, Matrix.vecMul_smul, Pi.smul_apply, h1, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 h.1), mul_comm]
    exact h.2 j
  rw [e]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _), add_le_add_right ?_ 1⟩
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hb j) 2).trans (le_of_eq ?_)
  simp

end QD.M8Corner
