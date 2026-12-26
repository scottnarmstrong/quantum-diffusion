module

public import QD.Defs.M5.Gaussian
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Partial evaluation of polynomials, and splitting the Gaussian vector along a set of coordinates

`partialEval T v p` substitutes the values `v i` for the variables outside `T`; evaluating it at `x` evaluates `p` at
the point equal to `x` on `T` and to `v` off `T`. `mergeOn T y z` is that point for real vectors, and it carries two
independent standard Gaussian vectors to one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace QD.M5Groups

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Substitute `v i` for the variables `i` with `¬ T i`. -/
noncomputable def partialEval (T : κ → Prop) [DecidablePred T] (v : κ → ℂ) (p : MvPolynomial κ ℂ) :
    MvPolynomial κ ℂ :=
  ∑ m ∈ p.support, monomial (m.filter T) (p.coeff m * ∏ i ∈ Finset.univ.filter (fun i => ¬ T i), v i ^ m i)

/-- The point equal to `y` on `T` and to `z` off `T`. -/
def mergeOn {α : Type*} (T : κ → Prop) [DecidablePred T] (y z : κ → α) : κ → α :=
  fun i => if T i then y i else z i

example : mergeOn (fun _ : Fin 1 => True) (fun _ => (1 : ℝ)) (fun _ => 0) = fun _ => 1 := by
  funext i; simp [mergeOn]

variable (T : κ → Prop) [DecidablePred T]

omit [DecidableEq κ] in
lemma eval_partialEval (v x : κ → ℂ) (p : MvPolynomial κ ℂ) :
    eval x (partialEval T v p) = eval (mergeOn T x v) p := by
  rw [partialEval, map_sum, eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, mul_assoc]
  congr 1
  rw [Finsupp.prod_fintype (m.filter T) (fun i e => x i ^ e) (fun i => pow_zero _)]
  simp only [mergeOn, Finsupp.filter_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ T (fun i => (if T i then x i else v i) ^ m i),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ T (fun i => x i ^ (if T i then m i else 0))]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => ¬ T i), x i ^ (if T i then m i else 0) = 1 :=
    Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.1 hi).2]
  rw [h1, mul_one, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.1 hi).2]
  · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.1 hi).2]

lemma mem_support_partialEval {v : κ → ℂ} {p : MvPolynomial κ ℂ} {m' : κ →₀ ℕ}
    (h : m' ∈ (partialEval T v p).support) : ∃ m ∈ p.support, m' = m.filter T := by
  rw [partialEval] at h
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.1 (support_sum h)
  exact ⟨m, hm, Finset.mem_singleton.1 (support_monomial_subset hm')⟩

omit [Fintype κ] [DecidableEq κ] in
lemma measurable_mergeOn : Measurable fun w : (κ → ℝ) × (κ → ℝ) => mergeOn T w.1 w.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [mergeOn]
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

omit [DecidableEq κ] in
/-- Two independent standard Gaussian vectors merged along `T` give a standard Gaussian vector. -/
theorem measurePreserving_mergeOn :
    MeasurePreserving (fun w : (κ → ℝ) × (κ → ℝ) => mergeOn T w.1 w.2)
      ((stdGaussianVec κ).prod (stdGaussianVec κ)) (stdGaussianVec κ) := by
  have hP : IsProbabilityMeasure (stdGaussianVec κ) := by unfold stdGaussianVec; infer_instance
  refine ⟨measurable_mergeOn T, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_mergeOn T) (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : (κ → ℝ) × (κ → ℝ) => mergeOn T w.1 w.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if T i then s i else Set.univ) ×ˢ (Set.univ.pi fun i => if T i then Set.univ else s i) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, mergeOn, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> split_ifs at this ⊢ <;> simp_all
    · rintro ⟨h1, h2⟩ i
      have a1 := h1 i
      have a2 := h2 i
      split_ifs at a1 a2 ⊢ <;> simp_all
  rw [hpre, Measure.prod_prod, stdGaussianVec, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit [DecidableEq κ] in
/-- Fubini along the splitting: `𝔼 h = 𝔼_y 𝔼_z h(merge y z)`. -/
theorem lintegral_eq_lintegral_mergeOn {h : (κ → ℝ) → ENNReal} (hh : Measurable h) :
    ∫⁻ x, h x ∂stdGaussianVec κ = ∫⁻ y, ∫⁻ z, h (mergeOn T y z) ∂stdGaussianVec κ ∂stdGaussianVec κ := by
  have hP : IsProbabilityMeasure (stdGaussianVec κ) := by unfold stdGaussianVec; infer_instance
  rw [← (measurePreserving_mergeOn T).lintegral_comp hh]
  exact lintegral_prod _ (hh.comp (measurable_mergeOn T)).aemeasurable

/-- The variables of `p` lie in the groups of `S`. -/
def VarsIn {β : Type*} (grp : κ → β) (S : Set β) (p : MvPolynomial κ ℂ) : Prop :=
  ∀ m ∈ p.support, ∀ i ∈ m.support, grp i ∈ S

example : VarsIn (fun _ : Fin 1 => (0 : Fin 1)) Set.univ (1 : MvPolynomial (Fin 1) ℂ) :=
  fun _ _ _ _ => Set.mem_univ _

section groups

variable {β : Type*} (grp : κ → β) (g : β) {T : κ → Prop} [DecidablePred T]

/-- Keeping one group: the partial evaluation has total degree at most two. -/
lemma totalDegree_partialEval_le (hT : ∀ i, T i ↔ grp i = g) {p : MvPolynomial κ ℂ}
    (hp : HasGroupDegreeAtMost p grp 2) (v : κ → ℂ) : (partialEval T v p).totalDegree ≤ 2 := by
  classical
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := mem_support_partialEval _ hm'
  refine le_trans (le_of_eq ?_) (hp m hm g)
  rw [Finsupp.sum, Finset.sum_filter, Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.filter_apply]
  have := hT i
  split_ifs <;> simp_all

omit [Fintype κ] [DecidableEq κ] in
/-- Freezing one group: a polynomial whose monomials are restrictions of those of `p` to the other groups keeps the
group degrees. -/
lemma hasGroupDegreeAtMost_of_support {p q : MvPolynomial κ ℂ} (hp : HasGroupDegreeAtMost p grp 2)
    (hq : ∀ m' ∈ q.support, ∃ m ∈ p.support, m' = m.filter fun i => ¬ T i) :
    HasGroupDegreeAtMost q grp 2 := by
  classical
  intro m' hm' j
  obtain ⟨m, hm, rfl⟩ := hq m' hm'
  refine le_trans ?_ (hp m hm j)
  rw [Finset.sum_filter, Finset.sum_filter, Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finsupp.filter_apply]
  split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] in
/-- Freezing one group removes it from the variables. -/
lemma varsIn_of_support (hT : ∀ i, T i ↔ grp i = g) {p q : MvPolynomial κ ℂ} {S : Set β}
    (hp : VarsIn grp (insert g S) p) (hq : ∀ m' ∈ q.support, ∃ m ∈ p.support, m' = m.filter fun i => ¬ T i) :
    VarsIn grp S q := by
  intro m' hm' i hi
  obtain ⟨m, hm, rfl⟩ := hq m' hm'
  rw [Finsupp.support_filter, Finset.mem_filter, hT] at hi
  rcases hp m hm i hi.1 with h | h
  · exact absurd h hi.2
  · exact h

end groups

end QD.M5Groups
