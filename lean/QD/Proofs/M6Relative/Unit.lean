module

public import QD.Proofs.M6Relative.Assemble
public import QD.Proofs.M6Relative.Start
public import QD.Lib.Walk
public import QD.Lib.BranchRegularity.Margin

/-!
# Lemma 10.7: the invertibility clauses (Step 1)

Up to the stopping time the distance bound (10.10) at the start `s_a` of a doubling interval gives the continuation
inverse of (10.26) to every time reached in the interval and, at `η = 0`, the inverse of (10.28) for the continued
data (`Start.lean`). No probability enters: the bad events are empty once `M^{-0.49} ≤ 1/256`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6Relative

/-- Eventually `M^{-0.49} ≤ 1/256`. -/
lemma eventually_small : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 / 256 := by
  have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ (-0.49 : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (y := 0.49) (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 (h1.eventually_le_const (show (0 : ℝ) < 1 / 256 by norm_num))
  exact ⟨M₁, hM₁⟩

/-- The two invertibility clauses hold on the whole live path. -/
theorem part_units : Part (fun M Λ S E η Cq s sa vs Xs va Xa =>
    unitClause M Λ S E η Cq s sa vs Xs va Xa ∧ realUnitClause M Λ S E η Cq s sa vs Xs va Xa) := by
  intro a b' ha hab hb' cstar hcs _ A _
  obtain ⟨M₁, hM₁⟩ := eventually_small
  refine ⟨1, le_rfl, fun Cpr _ CH Cpos _ _ b _ => ⟨10003, le_rfl, fun q _ Cmom Cop _ _ => ⟨1, 1, one_pos, one_pos, M₁,
    fun M hM n _ Λ _ cd hcd hdeg E haE hEb η hη Ω _ P _ W _ gp => ?_⟩⟩⟩
  have hε := hM₁ M hM
  have hε0 : 0 ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hη0 : 0 ≤ η := by
    rcases hη with h | h
    · exact h.ge
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h.1
  have hη1 : η ≤ 1 := by
    rcases hη with h | h
    · rw [h]; exact zero_le_one
    · exact h.2
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cd) (Λ := Λ) (fun x j => hcs.le.trans (hcd x j)) hdeg
  set A' : ℝ := max |a| |b'| with hA'
  have hA2 : A' < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb'⟩) (abs_lt.2 ⟨ha.trans_le hab, hb'⟩)
  have hEA : |E| ≤ A' := by
    rcases le_total 0 E with h | h
    · rw [abs_of_nonneg h]
      exact (hEb.trans (le_abs_self b')).trans (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg haE).trans ((neg_le_abs a).trans (le_max_left _ _))
  set m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E with hmdef
  obtain ⟨-, hm2, hmim⟩ := QD.Lib.ContinuationInverses.msc_facts hA2 hEA hη0 hη1 hmdef
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at hmim
    have : 0 < (4 - A' ^ 2) / 64 := by
      have := abs_nonneg E
      nlinarith
    exact absurd hmim (not_le.2 (Real.sqrt_pos.2 this))
  have hΔ : ‖specGap (⟨E, η⟩ : ℂ) (conj ⟨E, η⟩)‖ = η := by
    rw [QD.Lib.SpecGapConj.specGap_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
  suffices h : Bad (fun M Λ S E η Cq s sa vs Xs va Xa =>
      unitClause M Λ S E η Cq s sa vs Xs va Xa ∧ realUnitClause M Λ S E η Cq s sa vs Xs va Xa)
      M n Λ cd E η b A Cpr q CH Cpos Cmom Cop 1 W gp = ∅ by
    rw [h, measure_empty]
    exact bot_le
  refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => hω fun s hs sa hsa _ hh => ?_
  obtain ⟨hs1, hsη, -, -, -⟩ := hs s le_rfl
  obtain ⟨-, -, -, -, hstop⟩ := hs sa hsa
  have hdist := (distOpp_parts hε0 hstop.2.1).2.1
  rw [hΔ] at hdist
  have hsas : (sa : ℝ) ≤ s := hsa
  have hpos : 0 < 1 - (s : ℝ) + η := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · subst h
      linarith [hsη rfl]
  refine ⟨(start_continuation hS sa.2 hsas hη0 hpos hh hm2 hm0 hdist (hε.trans (by norm_num))).1, fun h0 => ?_⟩
  subst h0
  have hm1 : ‖m‖ = 1 := by
    rw [hmdef, ite_eq_right (lt_irrefl (0 : ℝ))]
    refine QD.Lib.BranchRegularity.norm_mscBoundary ?_
    have h3 : |E| < 2 := hEA.trans_lt hA2
    nlinarith [abs_nonneg E, sq_abs E]
  exact (start_transfer hS sa.2 hsas (hsη rfl) hh hm1 hdist hε hε0).1

/-- The continuation inverse clause. -/
theorem part_unit : Part unitClause :=
  Part.imp 1 le_rfl (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.1) part_units

/-- The clause of the inverse of (10.28) at `η = 0`. -/
theorem part_realUnit : Part realUnitClause :=
  Part.imp 1 le_rfl (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.2) part_units

end QD.M6Relative
