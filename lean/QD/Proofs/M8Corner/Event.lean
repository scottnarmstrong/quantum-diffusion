module

public import QD.Defs.M8.Count
public import QD.Lib.ItoTools
public import QD.Lib.SchurComplement
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Lemma 13.14, step 3: the transport event and the site rotations

The event of Lemma 13.13 as a measurable set of pairs (matrix, auxiliary rows), and the effect of a block diagonal unitary
on the resolvent and on the interpolation row.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace QD.M8Corner

variable {Λ : Finset (Fin 3 → ℤ)} {M p : ℕ}

/-- The pairs `(H, A)` for which some list satisfies the hypotheses of Lemma 13.13 and no site of `Λ'₀` is large. -/
def transportSet (η E Θ ctr Ctr CD Ccut : ℝ) (Λ' Λ'₀ : Finset (Fin 3 → ℤ)) :
    Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) :=
  {q | ∃ 𝓔₀ : Fin p → Λ × Fin M, Function.Injective 𝓔₀ ∧ (∀ i, (𝓔₀ i).1.1 ∈ Λ'₀) ∧
    IsUnit (((q.2 * (((Real.sqrt η : ℝ) : ℂ) • matResolvent q.1 ((E : ℂ) + Complex.I * (η : ℂ)))).submatrix
      Fin.castSucc id).submatrix id 𝓔₀) ∧
    let w := M8.interpRow η (matResolvent q.1 ((E : ℂ) + Complex.I * (η : ℂ))) q.2 𝓔₀
    (∀ x : Λ, x.1 ∈ Λ' → M8.siteRowNorm w x ≤ (M8.cCut Ccut Θ)⁻¹) ∧ M8.IsBalanced Θ Λ' w 𝓔₀ ∧
    M8.cMany ctr Ctr * (Λ'.card : ℝ) ≤
      ((Finset.univ.filter fun x : Λ => x.1 ∈ Λ' ∧ x ∉ M8.pivotSites 𝓔₀ ∧
        -(10 * Real.log Θ) ≤ M8.logRowSize (M8.cCut Ccut Θ) w x).card : ℝ) ∧
    ¬ ∃ x : Λ, x.1 ∈ Λ'₀ ∧ -(10 * Real.log Θ) - CD * Θ ^ (0.95 : ℝ) ≤ M8.logRowSize (M8.cCut Ccut Θ) w x}

section Measurability

variable {X : Type*} [MeasurableSpace X]

lemma measurable_mul_apply {l m n : Type*} [Fintype m] {A : X → Matrix l m ℂ} {B : X → Matrix m n ℂ}
    (hA : ∀ i j, Measurable fun x => A x i j) (hB : ∀ i j, Measurable fun x => B x i j) (i : l) (j : n) :
    Measurable fun x => (A x * B x) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ => (hA i k).mul (hB k j)

lemma measurable_resolvent_apply {n : Type*} [Fintype n] [DecidableEq n] {H : X → Matrix n n ℂ}
    (hH : ∀ i j, Measurable fun x => H x i j) (z : ℂ) (i j : n) :
    Measurable fun x => matResolvent (H x) z i j := by
  have h : Measurable fun x => H x - z • (1 : Matrix n n ℂ) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    exact (hH a b).sub measurable_const
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (QD.Lib.ItoTools.measurable_matinv h))

lemma measurable_interpRow_apply {G : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {A : X → Matrix (Fin (p + 1)) (Λ × Fin M) ℂ} (hG : ∀ i j, Measurable fun x => G x i j)
    (hA : ∀ i j, Measurable fun x => A x i j) (η : ℝ) (E : Fin p → Λ × Fin M) (i : Λ × Fin M) :
    Measurable fun x => M8.interpRow η (G x) (A x) E i := by
  have hΦ : ∀ a b, Measurable fun x => (((Real.sqrt η : ℝ) : ℂ) • G x) a b := fun a b => (hG a b).const_mul _
  have hAΦ := measurable_mul_apply hA hΦ
  have hI : Measurable fun x => ((((A x * (((Real.sqrt η : ℝ) : ℂ) • G x)).submatrix Fin.castSucc id)).submatrix
      id E)⁻¹ := by
    refine QD.Lib.ItoTools.measurable_matinv (Measurable.of_eval fun a => Measurable.of_eval fun b => ?_)
    exact hAΦ a.castSucc (E b)
  unfold M8.interpRow
  simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.submatrix_apply, id_eq]
  refine (hAΦ _ _).sub (Finset.measurable_fun_sum _ fun j _ => Measurable.mul ?_ (hAΦ _ _))
  exact Finset.measurable_fun_sum _ fun k _ => (hAΦ _ _).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hI))

lemma measurable_siteRowNorm {w : X → Λ × Fin M → ℂ} (hw : ∀ i, Measurable fun x => w x i) (s : Λ) :
    Measurable fun x => M8.siteRowNorm (w x) s :=
  (Finset.measurable_fun_sum _ fun o _ => (hw (s, o)).norm.pow_const 2).sqrt

end Measurability

lemma measurableSet_transportSet (η E Θ ctr Ctr CD Ccut : ℝ) (Λ' Λ'₀ : Finset (Fin 3 → ℤ)) :
    MeasurableSet (transportSet (Λ := Λ) (M := M) (p := p) η E Θ ctr Ctr CD Ccut Λ' Λ'₀) := by
  set X := Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Fin (p + 1)) (Λ × Fin M) ℂ with hX
  have h1 : ∀ i j, Measurable fun q : X => q.1 i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have hA : ∀ i j, Measurable fun q : X => q.2 i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hG := measurable_resolvent_apply h1 ((E : ℂ) + Complex.I * (η : ℂ))
  refine measurableSet_setOfPred.2 (Measurable.exists fun 𝓔₀ => ?_)
  have hw := measurable_interpRow_apply hG hA η 𝓔₀
  have hn := measurable_siteRowNorm hw
  have hl : ∀ s : Λ, Measurable fun q : X => M8.logRowSize (M8.cCut Ccut Θ)
      (M8.interpRow η (matResolvent q.1 ((E : ℂ) + Complex.I * (η : ℂ))) q.2 𝓔₀) s := fun s =>
    (measurable_const.max (hn s)).log
  have hd : Measurable fun q : X => ((((q.2 * (((Real.sqrt η : ℝ) : ℂ) •
      matResolvent q.1 ((E : ℂ) + Complex.I * (η : ℂ)))).submatrix Fin.castSucc id)).submatrix id 𝓔₀).det :=
    QD.Lib.ItoTools.measurable_matdet fun a b =>
      measurable_mul_apply hA (fun i j => (hG i j).const_mul _) a.castSucc (𝓔₀ b)
  have hu : Measurable fun q : X => IsUnit ((((q.2 * (((Real.sqrt η : ℝ) : ℂ) •
      matResolvent q.1 ((E : ℂ) + Complex.I * (η : ℂ)))).submatrix Fin.castSucc id)).submatrix id 𝓔₀) := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (measurableSet_setOfPred.1 (hd (measurableSet_singleton 0))).not
  refine measurable_const.and (measurable_const.and (hu.and (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ ?_)))))
  · exact Measurable.forall fun s => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_le (hn s) measurable_const))
  · exact Measurable.forall fun s => measurable_const.imp (measurable_const.imp (Measurable.forall fun o =>
      measurableSet_setOfPred.1 (measurableSet_le (measurable_const.mul (hn s)) (hw (s, o)).norm)))
  · refine measurableSet_setOfPred.1 (measurableSet_le measurable_const
      ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp ?_))
    simp only [Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun s _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_setOfPred.2 (measurable_const.and (measurable_const.and
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const (hl s)))))
  · exact (Measurable.exists fun s => measurable_const.and
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const (hl s)))).not

/-! ### Block diagonal unitaries -/

/-- The block diagonal matrix with the blocks `W x`. -/
def blockU (W : Λ → Matrix (Fin M) (Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then W a.1 a.2 b.2 else 0

lemma blockU_eq_zero (W : Λ → Matrix (Fin M) (Fin M) ℂ) (a b : Λ × Fin M) (h : a.1 ≠ b.1) : blockU W a b = 0 :=
  ite_eq_right h

lemma vecMul_blockU_conjTranspose (W : Λ → Matrix (Fin M) (Fin M) ℂ) (w : Λ × Fin M → ℂ) (x : Λ) (o : Fin M) :
    (w ᵥ* (blockU W)ᴴ) (x, o) = ((W x).map star *ᵥ fun b => w (x, b)) o := by
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [blockU, Matrix.conjTranspose_apply, mul_comm]
  · intro y _ hy
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [blockU, Matrix.conjTranspose_apply, Ne.symm hy]
  · simp

lemma blockU_mul_conjTranspose (W : Λ → Matrix (Fin M) (Fin M) ℂ) (hW : ∀ x, W x * (W x)ᴴ = 1) :
    blockU W * (blockU W)ᴴ = 1 := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h
      have h1 := congrFun (congrFun (hW x) a) b
      rw [Matrix.mul_apply] at h1
      simpa [blockU, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    · simp [blockU, Matrix.conjTranspose_apply, Ne.symm h, h]
  · intro z _ hz
    exact Finset.sum_eq_zero fun c _ => by simp [blockU, Ne.symm hz]
  · simp

lemma matResolvent_conj {n : Type*} [Fintype n] [DecidableEq n] (B H : Matrix n n ℂ) (hB : B * Bᴴ = 1)
    (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    matResolvent (B * H * Bᴴ) z = B * matResolvent H z * Bᴴ := by
  have hB' : Bᴴ * B = 1 := mul_eq_one_comm.1 hB
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz)
  have e : B * H * Bᴴ - z • (1 : Matrix n n ℂ) = B * (H - z • 1) * Bᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hB]
  unfold matResolvent
  refine Matrix.inv_eq_right_inv ?_
  rw [e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᴴ B, hB', Matrix.one_mul, ← Matrix.mul_assoc (H - z • 1),
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, hB]

/-- The rotated data: the pivot block is unchanged and `w` becomes `w Bᴴ`. -/
lemma interpRow_conj (η : ℝ) (G B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hB : Bᴴ * B = 1)
    (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (E : Fin p → Λ × Fin M)
    (hE : ∀ q j, Bᴴ q (E j) = if q = E j then 1 else 0) :
    (((A * Bᴴ * (((Real.sqrt η : ℝ) : ℂ) • (B * G * Bᴴ))).submatrix Fin.castSucc id).submatrix id E =
        ((A * (((Real.sqrt η : ℝ) : ℂ) • G)).submatrix Fin.castSucc id).submatrix id E) ∧
      M8.interpRow η (B * G * Bᴴ) (A * Bᴴ) E = M8.interpRow η G A E ᵥ* Bᴴ := by
  set Φ := ((Real.sqrt η : ℝ) : ℂ) • G with hΦ
  have e : A * Bᴴ * (((Real.sqrt η : ℝ) : ℂ) • (B * G * Bᴴ)) = A * Φ * Bᴴ := by
    rw [hΦ]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᴴ B, hB, Matrix.one_mul]
  have hcol : ∀ (a : Fin (p + 1)) (j : Fin p), (A * Φ * Bᴴ) a (E j) = (A * Φ) a (E j) := by
    intro a j
    rw [Matrix.mul_apply]
    simp_rw [hE]
    simp
  have h1 : ((A * Φ * Bᴴ).submatrix Fin.castSucc id).submatrix id E =
      ((A * Φ).submatrix Fin.castSucc id).submatrix id E := by
    ext a j
    exact hcol a.castSucc j
  refine ⟨by rw [e, h1], ?_⟩
  have h2 : (A * Φ * Bᴴ) (Fin.last p) ∘ E = (A * Φ) (Fin.last p) ∘ E := by
    funext j
    exact hcol _ j
  have h3 : (A * Φ * Bᴴ) (Fin.last p) = (A * Φ) (Fin.last p) ᵥ* Bᴴ := rfl
  have h4 : (A * Φ * Bᴴ).submatrix Fin.castSucc id = (A * Φ).submatrix Fin.castSucc id * Bᴴ := rfl
  change (A * Bᴴ * (((Real.sqrt η : ℝ) : ℂ) • (B * G * Bᴴ))) (Fin.last p) -
      (((A * Bᴴ * (((Real.sqrt η : ℝ) : ℂ) • (B * G * Bᴴ))) (Fin.last p) ∘ E) ᵥ*
        (((A * Bᴴ * (((Real.sqrt η : ℝ) : ℂ) • (B * G * Bᴴ))).submatrix Fin.castSucc id).submatrix id E)⁻¹) ᵥ*
        (A * Bᴴ * (((Real.sqrt η : ℝ) : ℂ) • (B * G * Bᴴ))).submatrix Fin.castSucc id =
    ((A * Φ) (Fin.last p) - (((A * Φ) (Fin.last p) ∘ E) ᵥ*
      (((A * Φ).submatrix Fin.castSucc id).submatrix id E)⁻¹) ᵥ* (A * Φ).submatrix Fin.castSucc id) ᵥ* Bᴴ
  rw [e, h1, h2, h3, h4, Matrix.sub_vecMul, ← Matrix.vecMul_vecMul]

end QD.M8Corner
