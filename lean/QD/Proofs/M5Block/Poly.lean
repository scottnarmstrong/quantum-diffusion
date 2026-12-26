module

public import QD.Proofs.M5Block.Noise
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The polynomials of the Gaussian entries used in Lemma 9.8

* The principal minor `det(X_{ee})` of the matrix of variables has coefficient `1` at the diagonal monomial (the fresh block of
  Step 1, proof of Lemma 9.8: "the degree `q` terms … give all `q!` permutations"; its diagonal term is the identity bijection).
* `det(Y + H)` as a polynomial of the noise, with the column groups: degree at most two in each group (the type
  of Lemma 9.6 with `q = M`).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix Pointwise

namespace QD.M5Block

variable {T : Type*} [Fintype T] [DecidableEq T]

/-! ### The diagonal coefficient of a principal minor -/

omit [Fintype T] in
lemma sum_single_apply_of_inj {α : Type*} [DecidableEq α] {k : ℕ} {f : Fin k → α} (hf : Function.Injective f)
    (i : Fin k) : (∑ j, Finsupp.single (f j) 1 : α →₀ ℕ) (f i) = 1 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, hf.eq_iff]
  simp

omit [Fintype T] in
lemma sum_single_apply_of_ne {α : Type*} [DecidableEq α] {k : ℕ} {f : Fin k → α} {a : α} (h : ∀ j, f j ≠ a) :
    (∑ j, Finsupp.single (f j) 1 : α →₀ ℕ) a = 0 := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j _ => by simp [h j]

omit [Fintype T] in
lemma coeff_det_submatrix_X {k : ℕ} (e : Fin k ↪ T) :
    (((Matrix.of fun a b => (X (a, b) : MvPolynomial (T × T) ℂ)).submatrix e e).det).coeff
      (∑ j : (Finset.univ.map e), Finsupp.single ((j : T), (j : T)) 1) = 1 := by
  have hm : (∑ j : (Finset.univ.map e), Finsupp.single ((j : T), (j : T)) 1) =
      ∑ i, Finsupp.single (e i, e i) 1 := by
    rw [Finset.sum_coe_sort (Finset.univ.map e) (fun t => Finsupp.single (t, t) 1), Finset.sum_map]
  rw [hm, Matrix.det_apply, coeff_sum]
  have hprod : ∀ σ : Equiv.Perm (Fin k), ∏ i, ((Matrix.of fun a b => (X (a, b) : MvPolynomial (T × T) ℂ)).submatrix e e)
      (σ i) i = monomial (∑ i, Finsupp.single (e (σ i), e i) 1) 1 := by
    intro σ
    rw [monomial_sum_one]
    rfl
  simp only [hprod, coeff_smul, coeff_monomial]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    rw [ite_eq_right_iff.2 fun h => absurd h ?_, smul_zero]
    intro h
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra hc
      push Not at hc
      exact hσ (Equiv.ext hc)
    have h1 := congrArg (fun f => f (e (σ i), e i)) h
    rw [sum_single_apply_of_inj (f := fun j => (e (σ j), e j)) (fun a b hab => e.injective (Prod.ext_iff.1 hab).2),
      sum_single_apply_of_ne (f := fun j => (e j, e j))] at h1
    · exact one_ne_zero h1
    · intro j hj
      rw [Prod.ext_iff] at hj
      exact hi (e.injective (hj.1.symm.trans hj.2))
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype T] [DecidableEq T] in
lemma eval_det_submatrix_X {k : ℕ} (r c : Fin k → T) (Z : Matrix T T ℂ) :
    eval (fun ab : T × T => Z ab.1 ab.2) ((Matrix.of fun a b => (X (a, b) : MvPolynomial (T × T) ℂ)).submatrix r c).det =
      (Z.submatrix r c).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-! ### `det(Y + H)` as a polynomial of the noise -/

/-- The entry `Y_{ab} + H_{ab}` as a polynomial of the noise. -/
noncomputable def entP (Y : Matrix T T ℂ) (s : ℝ) (a b : T) : MvPolynomial (T × T) ℂ :=
  C (Y a b) + C (((s / 2 : ℝ) : ℂ) * (1 + Complex.I)) * X (a, b) + C (((s / 2 : ℝ) : ℂ) * (1 - Complex.I)) * X (b, a)

/-- `det(Y + H)` as a polynomial of the noise. -/
noncomputable def detP (Y : Matrix T T ℂ) (s : ℝ) : MvPolynomial (T × T) ℂ := (Matrix.of fun a b => entP Y s a b).det

lemma eval_detP (Y : Matrix T T ℂ) (s : ℝ) (x : T × T → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (detP Y s) = (Y + gue s x).det := by
  rw [detP, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, entP, Matrix.add_apply,
    gue_apply]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  push_cast
  ring

/-- The weight counting the variables of the column group `j`. -/
def grpW {M : ℕ} (eqv : T ≃ Fin M) (j : Fin M) (p : T × T) : ℕ := if eqv p.2 = j then 1 else 0

/-- Every monomial of `f` has weight at most `d`. -/
def WBound (w : T × T → ℕ) (f : MvPolynomial (T × T) ℂ) (d : ℕ) : Prop :=
  ∀ m ∈ f.support, Finsupp.weight w m ≤ d

omit [Fintype T] in
lemma WBound.add {w : T × T → ℕ} {f g : MvPolynomial (T × T) ℂ} {d : ℕ} (hf : WBound w f d) (hg : WBound w g d) :
    WBound w (f + g) d := fun m hm => by
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hf m h
  · exact hg m h

omit [Fintype T] in
lemma WBound.mul {w : T × T → ℕ} {f g : MvPolynomial (T × T) ℂ} {a b : ℕ} (hf : WBound w f a) (hg : WBound w g b) :
    WBound w (f * g) (a + b) := fun m hm => by
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 (support_mul f g hm)
  rw [map_add]
  exact add_le_add (hf y hy) (hg z hz)

omit [Fintype T] [DecidableEq T] in
lemma WBound.mono {w : T × T → ℕ} {f : MvPolynomial (T × T) ℂ} {a b : ℕ} (hf : WBound w f a) (hab : a ≤ b) :
    WBound w f b := fun m hm => (hf m hm).trans hab

omit [Fintype T] in
lemma WBound.prod {ι : Type*} {w : T × T → ℕ} (s : Finset ι) {f : ι → MvPolynomial (T × T) ℂ} {d : ι → ℕ}
    (h : ∀ i ∈ s, WBound w (f i) (d i)) : WBound w (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, support_one, Finset.mem_singleton] at hm
    rw [hm, map_zero]
    exact Nat.zero_le _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype T] [DecidableEq T] in
lemma WBound.monomial {w : T × T → ℕ} (p : T × T) (c : ℂ) : WBound w (C c * X p) (w p) := fun m hm => by
  rw [C_mul_X_eq_monomial] at hm
  rw [Finset.mem_singleton.1 (support_monomial_subset hm), Finsupp.weight_single, smul_eq_mul, one_mul]

omit [Fintype T] [DecidableEq T] in
lemma WBound.const {w : T × T → ℕ} (c : ℂ) : WBound w (C c) 0 := fun m hm => by
  rw [C_apply] at hm
  rw [Finset.mem_singleton.1 (support_monomial_subset hm), map_zero]

omit [Fintype T] in
lemma wBound_entP (w : T × T → ℕ) (Y : Matrix T T ℂ) (s : ℝ) (a b : T) :
    WBound w (entP Y s a b) (w (a, b) + w (b, a)) := by
  unfold entP
  refine ((WBound.const _).mono (Nat.zero_le _)).add ?_ |>.add ?_
  · exact (WBound.monomial _ _).mono (Nat.le_add_right _ _)
  · exact (WBound.monomial _ _).mono (Nat.le_add_left _ _)

lemma sum_grpW {M : ℕ} (eqv : T ≃ Fin M) (j : Fin M) (σ : Equiv.Perm T) :
    ∑ i, (grpW eqv j (σ i, i) + grpW eqv j (i, σ i)) = 2 := by
  have h1 : ∑ i : T, grpW eqv j (σ i, i) = 1 := by
    simp only [grpW]
    have : ∀ i : T, (eqv i = j) ↔ i = eqv.symm j := fun i => eqv.eq_symm_apply.symm
    simp only [this]
    simp
  have h2 : ∑ i : T, grpW eqv j (i, σ i) = 1 := by
    rw [← h1]
    simp only [grpW]
    exact Equiv.sum_comp σ (fun i => if eqv i = j then 1 else 0)
  rw [Finset.sum_add_distrib, h1, h2]

lemma hasGroupDegreeAtMost_detP {M : ℕ} (eqv : T ≃ Fin M) (Y : Matrix T T ℂ) (s : ℝ) :
    HasGroupDegreeAtMost (detP Y s) (fun p : T × T => eqv p.2) 2 := by
  intro m hm j
  have hW : WBound (grpW eqv j) (detP Y s) 2 := by
    intro m hm
    rw [detP, Matrix.det_apply] at hm
    obtain ⟨σ, -, hσ⟩ := Finset.mem_biUnion.1 (support_sum hm)
    have := WBound.prod Finset.univ (w := grpW eqv j)
      (f := fun i => (Matrix.of fun a b => entP Y s a b) (σ i) i) (fun i _ => wBound_entP _ Y s (σ i) i)
    rw [sum_grpW eqv j σ] at this
    exact this m (support_smul hσ)
  have h := hW m hm
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  classical
  convert h using 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [grpW, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

end QD.M5Block
