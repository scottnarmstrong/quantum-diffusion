module

public import QD.Lib.M8Path
public import QD.Lib.M8GoodSet.Cap
public import QD.Lib.HeightLength

/-!
# `M8RankClaim`: the intervals between correction times

§13.2, §13.3. The drift integral `Y'` at a correction time `s'` runs over `(s_prev, s']`; these
intervals are disjoint and lie in `[0, s_fin]`, and `h̃(s')² (s' - s_prev) ≤ 3ℓ_in²` ("The first term uses `h̃² = ℓ_in²`"; at the
later corrections `h̃` doubles, so the factor is at most `3`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace QD.M8RankClaim

variable {ℓ ℓin : ℝ}

lemma prev_bdd (s : ℝ) : BddAbove ({0} ∪ {s' : ℝ | M8.IsCorrectionTime ℓ ℓin s' ∧ s' < s}) :=
  ⟨max 0 s, by
    rintro x (hx | ⟨-, hx⟩)
    · rw [Set.mem_singleton_iff.1 hx]
      exact le_max_left _ _
    · exact hx.le.trans (le_max_right _ _)⟩

lemma prev_nonneg (s : ℝ) : 0 ≤ M8.prevCorrectionTime ℓ ℓin s :=
  le_csSup (prev_bdd s) (Or.inl rfl)

lemma le_prev {a s : ℝ} (ha : M8.IsCorrectionTime ℓ ℓin a) (has : a < s) : a ≤ M8.prevCorrectionTime ℓ ℓin s :=
  le_csSup (prev_bdd s) (Or.inr ⟨ha, has⟩)

lemma prev_le {s : ℝ} (hs : 0 ≤ s) : M8.prevCorrectionTime ℓ ℓin s ≤ s := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (hx | ⟨-, hx⟩)
  · rw [Set.mem_singleton_iff.1 hx]
    exact hs
  · exact hx.le

lemma nonneg_of_ct (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) {s : ℝ} (hs : M8.IsCorrectionTime ℓ ℓin s) : 0 ≤ s := by
  have := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ hs
  have h1 : ℓin ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  unfold M8.startTime at this
  linarith

/-- The factor of one correction: `h̃(s')² (s' - s_prev) ≤ 3ℓ_in²`. -/
lemma coeff_le (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) {s : ℝ} (hs : M8.IsCorrectionTime ℓ ℓin s) :
    heightLength (1 - s) 0 ^ 2 * (s - M8.prevCorrectionTime ℓ ℓin s) ≤ 3 * ℓin ^ 2 := by
  have hL0 : 0 < ℓin := by linarith
  have hℓ0 : 0 < ℓ := hL0.trans_le hLℓ
  have hs0 := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ hs
  have hsF := QD.Lib.M8GoodSet.le_finTime hL0 hLℓ hs
  have hLi : ℓin ^ (-2 : ℝ) = (ℓin ^ 2)⁻¹ := QD.Lib.M8GoodSet.rpow_neg_two hL0
  have hLi1 : (ℓin ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hFi : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have h1s : 0 < 1 - s := by unfold M8.finTime at hsF; linarith
  have hst0 : 0 ≤ s := by unfold M8.startTime at hs0; linarith
  have hh : heightLength (1 - s) 0 ^ 2 = (1 - s)⁻¹ := by
    simpa using QD.Lib.HeightLength.heightLength_sq (τ := 1 - s) (η := 0) (by linarith)
  have hp0 := prev_nonneg (ℓ := ℓ) (ℓin := ℓin) s
  have hps := prev_le (ℓ := ℓ) (ℓin := ℓin) hst0
  have hL2 : 1 ≤ ℓin ^ 2 := one_le_pow₀ hL
  rw [hh]
  rcases hs0.eq_or_lt with h | h
  · rw [← h, M8.startTime, hLi, sub_sub_cancel, inv_inv]
    have : M8.startTime ℓin - M8.prevCorrectionTime ℓ ℓin (M8.startTime ℓin) ≤ 1 := by
      have : 0 < (ℓin ^ 2)⁻¹ := by positivity
      rw [← h] at hp0; unfold M8.startTime at hp0 ⊢; rw [hLi] at hp0 ⊢; linarith
    rw [M8.startTime, hLi] at this
    nlinarith
  · have hfin : {x : ℝ | M8.IsCorrectionTime ℓ ℓin x ∧ x < s}.Finite :=
      (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).subset fun x hx => hx.1
    obtain ⟨sa, ⟨hsa, hsas⟩, hmax⟩ := Set.exists_max_image _ id hfin ⟨M8.startTime ℓin, Or.inl rfl, h⟩
    have h4 := QD.Lib.M8GoodSet.one_sub_le_four_mul hL0 hLℓ hsa hs hsas fun x hx ⟨h1, h2⟩ => by
      have := hmax x ⟨hx, h2⟩
      simp only [id] at this
      linarith
    have hpa := le_prev hsa hsas
    have : s - M8.prevCorrectionTime ℓ ℓin s ≤ 3 * (1 - s) := by linarith
    calc (1 - s)⁻¹ * (s - M8.prevCorrectionTime ℓ ℓin s) ≤ (1 - s)⁻¹ * (3 * (1 - s)) := by
          gcongr
      _ = 3 := by field_simp
      _ ≤ 3 * ℓin ^ 2 := by linarith

lemma disjoint_Ioc {a b : ℝ} (ha : M8.IsCorrectionTime ℓ ℓin a) (hb : M8.IsCorrectionTime ℓ ℓin b) (hab : a ≠ b) :
    Disjoint (Set.Ioc (M8.prevCorrectionTime ℓ ℓin a) a) (Set.Ioc (M8.prevCorrectionTime ℓ ℓin b) b) := by
  wlog h : a < b generalizing a b
  · exact (this hb ha hab.symm (lt_of_le_of_ne (not_lt.1 h) hab.symm)).symm
  have := le_prev ha h
  rw [Set.disjoint_left]
  rintro x ⟨-, hx⟩ ⟨hx', -⟩
  linarith

/-- The integrals over the intervals between correction times add up to at most the integral over `[0, s_fin]`. -/
lemma sum_lintegral_Ioc_le (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (T : Finset ℝ) (hT : ∀ s ∈ T, M8.IsCorrectionTime ℓ ℓin s)
    (f : ℝ → ℝ≥0∞) :
    ∑ s ∈ T, ∫⁻ u in Set.Ioc (M8.prevCorrectionTime ℓ ℓin s) s, f u ≤ ∫⁻ u in Set.Icc 0 (M8.finTime ℓ), f u := by
  rw [← lintegral_biUnion_finset (fun a ha b hb hab => disjoint_Ioc (hT a ha) (hT b hb) hab)
    (fun _ _ => measurableSet_Ioc) f]
  refine lintegral_mono_set (Set.iUnion₂_subset fun s hs => ?_)
  rintro x ⟨h1, h2⟩
  exact ⟨(prev_nonneg s).trans h1.le, h2.trans (QD.Lib.M8GoodSet.le_finTime (by linarith) hLℓ (hT s hs))⟩

end QD.M8RankClaim
