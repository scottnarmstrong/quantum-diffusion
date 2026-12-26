module

public import QD.Proofs.Persist.Height
public import QD.Proofs.Persist.PieceNorm

/-!
# Persistence: the variance cut at `h ≤ n`

Proposition 8.11 (Step 3: "the bounds `h ≤ n` ... before `s_ex` give
`∫_{s_in}^{s_ex} h² ds = 2 log(h(s_ex)/h(s_in)) ≤ 2R`"). The brackets are bounded only where the bounds hold, hence where
`h ≤ n`; the deterministic variance `v = K' h² 𝟙_{h ≤ N}` therefore serves, and since `h` increases,
`∫_a^b v ≤ 2K' (log N - log h(a))₊`.
-/

public section

open MeasureTheory Set

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- `h(s) ≤ N` iff `s ≤ 1 + η - N⁻²`. -/
lemma heightLength_le_iff {η s N : ℝ} (hN : 0 < N) (hs : 0 < 1 - s + η) :
    heightLength (1 - s) η ≤ N ↔ s ≤ 1 + η - (N ^ 2)⁻¹ := by
  have hpos := heightLength_pos hs
  rw [← pow_le_pow_iff_left₀ hpos.le hN.le two_ne_zero, QD.Lib.PersistShared.heightLength_sq hs, inv_le_comm₀ hs (by positivity)]
  constructor <;> intro h <;> linarith

/-- **The variance cut at `h ≤ N`**: integrable, and its integral is at most `2K' (log N - log h(a))₊`. -/
theorem integral_varCut_le {η a b K' N : ℝ} (hab : a ≤ b) (hpos : 0 < 1 - b + η) (hN : 0 < N) (hK : 0 ≤ K') :
    IntervalIntegrable (fun s => if heightLength (1 - s) η ≤ N then K' * heightLength (1 - s) η ^ 2 else 0)
        MeasureTheory.volume a b ∧
      ∫ s in a..b, (if heightLength (1 - s) η ≤ N then K' * heightLength (1 - s) η ^ 2 else 0) ≤
        2 * K' * max 0 (Real.log N - Real.log (heightLength (1 - a) η)) := by
  set c := 1 + η - (N ^ 2)⁻¹ with hc
  set f : ℝ → ℝ := fun s => K' * heightLength (1 - s) η ^ 2 with hfdef
  set v : ℝ → ℝ := fun s => if heightLength (1 - s) η ≤ N then K' * heightLength (1 - s) η ^ 2 else 0 with hv
  have hposs : ∀ s, s ≤ b → 0 < 1 - s + η := fun s hs => by linarith
  have hfc : ContinuousOn f (Iic b) := continuousOn_const.mul ((continuousOn_heightLength hpos).pow 2)
  have hf_int : ∀ a' b', b' ≤ b → a' ≤ b' → IntervalIntegrable f volume a' b' := fun a' b' hb' hab' =>
    (hfc.mono fun s hs => by rw [uIcc_of_le hab'] at hs; exact hs.2.trans hb').intervalIntegrable
  -- on `(-∞, b]`, `v` is `f` cut at `c`
  have hveq : EqOn v ((Iic c).indicator f) (Iic b) := by
    intro s hs
    simp only [hv, heightLength_le_iff hN (hposs s hs)]
    rfl
  have hvi : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hf_int a b le_rfl hab)).indicator
      measurableSet_Iic).congr_fun (fun s hs => (hveq hs.2).symm) measurableSet_Ioc
  refine ⟨hvi, ?_⟩
  have hlogpos : ∀ t, t ≤ b → 0 < heightLength (1 - t) η := fun t ht => heightLength_pos (hposs t ht)
  -- the integral where `v = f`
  have hon : ∀ d, d ≤ b → d ≤ c → a ≤ d → ∫ s in a..d, v s = 2 * K' * (Real.log (heightLength (1 - d) η) -
      Real.log (heightLength (1 - a) η)) := by
    intro d hdb hdc had
    have e : EqOn v f (uIcc a d) := by
      intro s hs
      rw [uIcc_of_le had] at hs
      rw [hveq (hs.2.trans hdb), indicator_of_mem (show s ∈ Iic c from hs.2.trans hdc)]
    rw [intervalIntegral.integral_congr e, hfdef, intervalIntegral.integral_const_mul,
      integral_heightLength_sq had (hposs d hdb)]
    ring
  have hlogN : ∀ d, d ≤ b → d ≤ c → Real.log (heightLength (1 - d) η) ≤ Real.log N := fun d hdb hdc =>
    Real.log_le_log (hlogpos d hdb) ((heightLength_le_iff hN (hposs d hdb)).2 hdc)
  have hK2 : 0 ≤ 2 * K' := by positivity
  rcases le_or_gt b c with hbc | hcb
  · rw [hon b le_rfl hbc hab]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_right (hlogN b le_rfl hbc) _).trans (le_max_right _ _)) hK2
  -- beyond `c`, `v = 0`
  have hzero : ∀ d, c ≤ d → d ≤ b → ∫ s in d..b, v s = 0 := by
    intro d hcd hdb
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) (Filter.Eventually.of_forall fun s hs => ?_)]
    · simp
    rw [uIoc_of_le hdb] at hs
    rw [hveq hs.2, indicator_of_notMem (show s ∉ Iic c from fun h => absurd (hcd.trans_lt hs.1) (not_lt.2 h))]
  rcases le_or_gt a c with hac | hca
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      ((hvi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hac]; exact Icc_subset_Icc le_rfl hcb.le)))
      ((hvi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hcb.le]; exact Icc_subset_Icc hac le_rfl))),
      hzero c le_rfl hcb.le, add_zero, hon c hcb.le le_rfl hac]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_right (hlogN c hcb.le le_rfl) _).trans (le_max_right _ _)) hK2
  · rw [hzero a hca.le hab]
    exact mul_nonneg hK2 (le_max_left _ _)

end QD.Persist
