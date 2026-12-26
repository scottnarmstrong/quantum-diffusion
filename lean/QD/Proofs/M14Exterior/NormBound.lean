module

public import QD.Proofs.M14Exterior.MinorCount

/-!
# Lemma 19.6, Step 4: the union over the entries

If the counts of Step 3 hold on the sites of the coordinates `S`, an entry of the
resolvent on `S × S` larger than `L` has probability at most `2 (e/(L (m-1) s₀² τ))^{m-1}`, with `m = q - 4`; the union over
the `|S|²` entries (`measure_entry_bad_le`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The event of Step 4: the counts hold on the sites `X a` of the coordinates `a ∈ S`, and some entry on `S × S` is larger
than `L`. -/
def EntryBad (S : Finset ι) (X : ι → Finset ι) (z : ℂ) (τ L : ℝ) (q : ℕ) : Set (Matrix ι ι ℂ) :=
  {H | H.IsHermitian ∧ (∀ a ∈ S, q ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) (X a)) τ) ∧
    ∃ a ∈ S, ∃ b ∈ S, L < ‖matResolvent H z a b‖}

/-- **Step 4.** -/
lemma measure_entry_bad_le (hGB : QD.GaussBallClaim.Stmt) (sd : ι → ι → ℝ) (S : Finset ι) (X : ι → Finset ι)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hsd : ∀ a ∈ S, ∀ r ∈ X a, s₀ ≤ sd r a) {q : ℕ} (hq : 6 ≤ q) {z : ℂ} (hz : 0 < z.im)
    {τ : ℝ} (hτ : 0 < τ) {L : ℝ} (hL : 0 < L) :
    gaussMatLaw sd (EntryBad S X z τ L q) ≤
      (S.card : ℝ≥0∞) ^ 2 * (2 * ENNReal.ofReal ((Real.exp 1 * (1 / L) / ((q - 4 - 1 : ℕ) * (s₀ ^ 2 * τ))) ^
        (q - 4 - 1))) := by
  set β := 2 * ENNReal.ofReal ((Real.exp 1 * (1 / L) / ((q - 4 - 1 : ℕ) * (s₀ ^ 2 * τ))) ^ (q - 4 - 1)) with hβ
  have hm : 2 ≤ q - 4 := by omega
  have hsub : EntryBad S X z τ L q ⊆ ⋃ a ∈ S, ⋃ b ∈ S,
      {H : Matrix ι ι ℂ | H.IsHermitian ∧ L < ‖matResolvent H z a b‖ ∧
        (if a = b then FrameOK {a} (keptOf {a} (X a)) z τ (q - 4) H
          else FrameOK {a, b} (keptOf {a, b} (X a)) z τ (q - 4) H ∧
            FrameOK {a, b} (keptOf {a, b} (X b)) z τ (q - 4) H)} := by
    rintro H ⟨hH, hcnt, a, ha, b, hb, hL'⟩
    refine Set.mem_iUnion₂.2 ⟨a, ha, Set.mem_iUnion₂.2 ⟨b, hb, hH, hL', ?_⟩⟩
    split_ifs with hab
    · exact frameOK_of_count hH hz {a} (X a) (p := 4) (by simp) (by omega) (hcnt a ha)
    · exact ⟨frameOK_of_count hH hz {a, b} (X a) (p := 4) (by rw [Finset.card_pair hab]) (by omega) (hcnt a ha),
        frameOK_of_count hH hz {a, b} (X b) (p := 4) (by rw [Finset.card_pair hab]) (by omega) (hcnt b hb)⟩
  refine (measure_mono hsub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hpair : ∀ a ∈ S, ∀ b ∈ S, gaussMatLaw sd {H : Matrix ι ι ℂ | H.IsHermitian ∧ L < ‖matResolvent H z a b‖ ∧
        (if a = b then FrameOK {a} (keptOf {a} (X a)) z τ (q - 4) H
          else FrameOK {a, b} (keptOf {a, b} (X a)) z τ (q - 4) H ∧
            FrameOK {a, b} (keptOf {a, b} (X b)) z τ (q - 4) H)} ≤ β := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      refine (measure_diagEntry_le hGB sd a _ hs₀ (fun r hr => hsd a ha r ?_) hm hz hτ hL).trans ?_
      · simpa [keptOf] using hr
      · rw [hβ]
        exact le_mul_of_one_le_left' (by norm_num)
    · simp only [hab, ite_false]
      refine measure_offEntry_le hGB sd hab _ _ hs₀ (fun r hr => hsd a ha r ?_) (fun r hr => hsd b hb r ?_) hm hz
        hτ hL
      · simpa [keptOf] using hr
      · simpa [keptOf] using hr
  calc ∑ a ∈ S, gaussMatLaw sd (⋃ b ∈ S, _) ≤ ∑ _a ∈ S, ∑ _b ∈ S, β :=
        Finset.sum_le_sum fun a ha => (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun b hb => hpair a ha b hb)
    _ = (S.card : ℝ≥0∞) ^ 2 * β := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]

end QD.M14Exterior
