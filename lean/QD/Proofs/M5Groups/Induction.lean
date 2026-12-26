module

public import QD.Proofs.M5Groups.OneGroup
public import QD.Proofs.M5Groups.Split
public import QD.Proofs.M5Groups.Convex

/-!
# Induction on the groups

`𝔼|p|^{-a} ≤ K₁^{|S|} (𝔼|p|²)^{-a/2}` for a polynomial of group degree at most two whose variables lie in the groups of
`S`: freeze the other groups and apply the one-group bound to the first group, expand its second moment as `∑ j |p_j|²`,
and use convexity of `u ↦ u^{-a/2}` with the bound for the `p_j` (one group fewer).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace QD.M5Groups

variable {κ : Type} [Fintype κ]

lemma ennreal_rpow_neg_anti {x y : ENNReal} {t : ℝ} (ht : 0 ≤ t) (h : x ≤ y) : y ^ (-t) ≤ x ^ (-t) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h ht)

lemma ofReal_m2 (P : MvPolynomial κ ℂ) :
    ENNReal.ofReal (m2 P) = ∫⁻ x, ENNReal.ofReal (‖evalR P x‖ ^ 2) ∂stdGaussianVec κ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_norm_evalR_sq P) (ae_of_all _ fun _ => by positivity)

/-- Integrated convexity: the inverse moment of `∑ j |p_j|²` from those of the `p_j`. -/
theorem lintegral_sum_sq_rpow_neg_le {J : Type*} [Fintype J] (pj : J → MvPolynomial κ ℂ) {a L : ℝ} (ha : 0 < a)
    (hL : 0 < L) (hIH : ∀ j, ∫⁻ x, ‖evalR (pj j) x‖ₑ ^ (-a) ∂stdGaussianVec κ ≤
      ENNReal.ofReal L * ENNReal.ofReal (m2 (pj j)) ^ (-(a / 2))) :
    ∫⁻ z, ENNReal.ofReal (∑ j, ‖evalR (pj j) z‖ ^ 2) ^ (-(a / 2)) ∂stdGaussianVec κ ≤
      ENNReal.ofReal L * ENNReal.ofReal (∑ j, m2 (pj j)) ^ (-(a / 2)) := by
  classical
  set s := Finset.univ.filter fun j => 0 < m2 (pj j)
  have hR : ∑ j, m2 (pj j) = ∑ j ∈ s, m2 (pj j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.1 h) (m2_nonneg _)
  obtain ⟨R, hRdef⟩ : ∃ R, ∑ j ∈ s, m2 (pj j) = R := ⟨_, rfl⟩
  rw [hRdef] at hR
  rcases (hRdef ▸ Finset.sum_nonneg (fun j _ => m2_nonneg (pj j)) : 0 ≤ R).eq_or_lt with hR0 | hRpos
  · rw [hR, ← hR0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hL).ne']
    exact le_top
  set w : J → ℝ := fun j => m2 (pj j) / R
  have hw : ∀ j ∈ s, 0 < w j := fun j hj => div_pos (Finset.mem_filter.1 hj).2 hRpos
  have hw1 : ∑ j ∈ s, w j = 1 := by rw [← Finset.sum_div, hRdef, div_self hRpos.ne']
  have ht : 0 < a / 2 := by linarith
  have hpt : ∀ z, ENNReal.ofReal (∑ j, ‖evalR (pj j) z‖ ^ 2) ^ (-(a / 2)) ≤
      ∑ j ∈ s, ENNReal.ofReal (w j ^ (1 + a / 2)) * ‖evalR (pj j) z‖ₑ ^ (-a) := by
    intro z
    calc _ ≤ ENNReal.ofReal (∑ j ∈ s, ‖evalR (pj j) z‖ ^ 2) ^ (-(a / 2)) := by
          refine ennreal_rpow_neg_anti ht.le (ENNReal.ofReal_le_ofReal ?_)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ ≤ _ := ofReal_rpow_neg_sum_le s hw hw1 (fun _ _ => by positivity) ht
      _ = _ := by simp_rw [enorm_rpow_neg]
  have hmeas : ∀ j, Measurable fun z => ‖evalR (pj j) z‖ₑ ^ (-a) := fun j =>
    (measurable_evalR _).enorm.pow_const _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun j _ => (hmeas j).const_mul _]
  calc ∑ j ∈ s, ∫⁻ z, ENNReal.ofReal (w j ^ (1 + a / 2)) * ‖evalR (pj j) z‖ₑ ^ (-a) ∂stdGaussianVec κ
      ≤ ∑ j ∈ s, ENNReal.ofReal (w j ^ (1 + a / 2)) *
          (ENNReal.ofReal L * ENNReal.ofReal (m2 (pj j)) ^ (-(a / 2))) := by
        gcongr with j hj
        rw [lintegral_const_mul _ (hmeas j)]
        gcongr
        exact hIH j
    _ = ∑ j ∈ s, ENNReal.ofReal (w j * (L * R ^ (-(a / 2)))) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hm := (Finset.mem_filter.1 hj).2
        rw [ENNReal.ofReal_rpow_of_pos hm, ← ENNReal.ofReal_mul hL.le,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hw j hj) _).le]
        congr 1
        simp only [w]
        have h1 : 0 < m2 (pj j) ^ (a / 2) := Real.rpow_pos_of_pos hm _
        have h2 : 0 < R ^ (a / 2) := Real.rpow_pos_of_pos hRpos _
        rw [Real.rpow_add (div_pos hm hRpos), Real.rpow_one, Real.div_rpow hm.le hRpos.le, Real.rpow_neg hm.le,
          Real.rpow_neg hRpos.le]
        field_simp
    _ = ENNReal.ofReal L * ENNReal.ofReal (∑ j, m2 (pj j)) ^ (-(a / 2)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j hj => (mul_pos (hw j hj) (by positivity)).le, ← Finset.sum_mul, hw1,
          one_mul, hR, ENNReal.ofReal_mul hL.le, ENNReal.ofReal_rpow_of_pos hRpos]

/-- No groups: the polynomial is a constant. -/
lemma lintegral_rpow_neg_of_varsIn_empty {β : Type*} (grp : κ → β) (p : MvPolynomial κ ℂ) (hp : VarsIn grp ∅ p)
    (a : ℝ) : ∫⁻ x, ‖evalR p x‖ₑ ^ (-a) ∂stdGaussianVec κ = ENNReal.ofReal (m2 p) ^ (-(a / 2)) := by
  have hP := isProbabilityMeasure_stdGaussianVec (κ := κ)
  have hconst : ∀ x, evalR p x = evalR p 0 := fun x => by
    rw [evalR, evalR, eval_eq', eval_eq']
    refine Finset.sum_congr rfl fun m hm => ?_
    have h0 : ∀ i, m i = 0 := fun i => by
      by_contra hi
      exact hp m hm i (Finsupp.mem_support_iff.2 hi)
    simp [h0]
  simp_rw [hconst, m2, hconst]
  rw [lintegral_const, measure_univ, mul_one, integral_const, probReal_univ, one_smul, enorm_rpow_neg]

variable [DecidableEq κ]

/-- **Induction on the groups.** -/
theorem lintegral_rpow_neg_le_groups (h : QD.CarberyWright.Stmt) {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) {q : ℕ}
    (grp : κ → Fin q) (S : Finset (Fin q)) :
    ∀ p : MvPolynomial κ ℂ, HasGroupDegreeAtMost p grp 2 → VarsIn grp (S : Set (Fin q)) p →
      ∫⁻ x, ‖evalR p x‖ₑ ^ (-a) ∂stdGaussianVec κ ≤
        ENNReal.ofReal (oneConst h a ^ S.card) * ENNReal.ofReal (m2 p) ^ (-(a / 2)) := by
  have hP := isProbabilityMeasure_stdGaussianVec (κ := κ)
  have hK : 0 < oneConst h a := lt_of_lt_of_le one_pos (one_le_oneConst h ha)
  induction S using Finset.induction_on with
  | empty =>
    intro p _ hp
    rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one, one_mul,
      lintegral_rpow_neg_of_varsIn_empty grp p (by simpa using hp)]
  | insert g S hg IH =>
    intro p hdeg hp
    rw [Finset.coe_insert] at hp
    set T : κ → Prop := fun i => grp i = g
    obtain ⟨pj, hsupp, hdec⟩ := exists_decomp T p
    have hswap : ∀ y z : κ → ℝ, mergeOn (fun i => ¬ T i) z y = mergeOn T y z := fun y z => by
      funext i
      simp only [mergeOn]
      split_ifs <;> rfl
    have hev : ∀ y z : κ → ℝ, evalR p (mergeOn T y z) = evalR (partialEval T (fun i => (z i : ℂ)) p) y :=
      fun y z => by
        rw [evalR, evalR, eval_partialEval]
        congr 1
        congr 1
        funext i
        simp only [mergeOn]
        split_ifs <;> rfl
    have hm2z : ∀ z, m2 (partialEval T (fun i => (z i : ℂ)) p) = ∑ j, ‖evalR (pj j) z‖ ^ 2 := fun z => by
      rw [← hdec z, m2]
      simp_rw [hev]
    have hinner : ∀ z, ∫⁻ y, ‖evalR p (mergeOn T y z)‖ₑ ^ (-a) ∂stdGaussianVec κ ≤
        ENNReal.ofReal (oneConst h a) * ENNReal.ofReal (∑ j, ‖evalR (pj j) z‖ ^ 2) ^ (-(a / 2)) := fun z => by
      simp_rw [hev]
      rw [← hm2z]
      exact lintegral_rpow_neg_le_one h ha0 ha _ (totalDegree_partialEval_le grp g (fun _ => Iff.rfl) hdeg _)
    have hIH : ∀ j, ∫⁻ x, ‖evalR (pj j) x‖ₑ ^ (-a) ∂stdGaussianVec κ ≤
        ENNReal.ofReal (oneConst h a ^ S.card) * ENNReal.ofReal (m2 (pj j)) ^ (-(a / 2)) := fun j =>
      IH (pj j) (hasGroupDegreeAtMost_of_support grp hdeg (hsupp j))
        (varsIn_of_support grp g (fun _ => Iff.rfl) hp (hsupp j))
    have hsum : ∑ j, m2 (pj j) = m2 p := by
      have hmeas : Measurable fun x => ENNReal.ofReal (‖evalR p x‖ ^ 2) :=
        ((measurable_evalR p).norm.pow_const 2).ennreal_ofReal
      have h1 : ENNReal.ofReal (m2 p) = ENNReal.ofReal (∑ j, m2 (pj j)) := by
        rw [ofReal_m2, lintegral_eq_lintegral_mergeOn (fun i => ¬ T i) hmeas,
          ENNReal.ofReal_sum_of_nonneg fun j _ => m2_nonneg _]
        simp_rw [hswap, ofReal_m2]
        rw [← lintegral_finsetSum _ fun j _ => ((measurable_evalR (pj j)).norm.pow_const 2).ennreal_ofReal]
        refine lintegral_congr fun z => ?_
        simp_rw [hev]
        rw [← ofReal_m2, hm2z, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun j _ => m2_nonneg _) (m2_nonneg p)).1 h1.symm
    have hmeas : Measurable fun x => ‖evalR p x‖ₑ ^ (-a) := (measurable_evalR p).enorm.pow_const _
    rw [lintegral_eq_lintegral_mergeOn (fun i => ¬ T i) hmeas]
    simp_rw [hswap]
    calc ∫⁻ z, ∫⁻ y, ‖evalR p (mergeOn T y z)‖ₑ ^ (-a) ∂stdGaussianVec κ ∂stdGaussianVec κ
        ≤ ∫⁻ z, ENNReal.ofReal (oneConst h a) * ENNReal.ofReal (∑ j, ‖evalR (pj j) z‖ ^ 2) ^ (-(a / 2))
            ∂stdGaussianVec κ := lintegral_mono hinner
      _ = ENNReal.ofReal (oneConst h a) * ∫⁻ z, ENNReal.ofReal (∑ j, ‖evalR (pj j) z‖ ^ 2) ^ (-(a / 2))
            ∂stdGaussianVec κ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (oneConst h a) * (ENNReal.ofReal (oneConst h a ^ S.card) *
            ENNReal.ofReal (∑ j, m2 (pj j)) ^ (-(a / 2))) := by
          gcongr
          exact lintegral_sum_sq_rpow_neg_le pj ha0 (pow_pos hK _) hIH
      _ = _ := by
          rw [hsum, ← mul_assoc, ← ENNReal.ofReal_mul hK.le, Finset.card_insert_of_notMem hg, pow_succ,
            mul_comm (oneConst h a)]

end QD.M5Groups
