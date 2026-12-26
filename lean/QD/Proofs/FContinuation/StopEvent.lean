module

public import QD.Proofs.FContinuation.Stop
public import QD.Proofs.FContinuation.Doubling
public import QD.Proofs.FContinuation.Heights

/-!
# Proposition 11.5: on the event the stop is `σ ∧ s_b`

  and the proof of Proposition 11.1 ("on the event of Proposition 11.5"). On the event `B`, off the null set of
discontinuous paths, the input continued by the regularized family is the given input (`contInput_eq_of_formula`), and the
conditions of the statement give the condition of the stop at every time of `[s_a, σ ∧ s_b]`: before `s_b` the boxes of the tests
read with `s_fin` are those read with `s_b` (`doublingStart_eq_of_lt`); at `s_b` itself the condition follows by closedness
(`forall_mem_of_lt`), unless `s_b = s_fin`, where the two readings agree, or `s_a = s_b`, which forces `s_b = s_fin`
(`lt_or_eq_final`).
-/

@[expose] public section

open MeasureTheory Set QD.Lib.DoublingScales
open scoped NNReal

namespace QD.FContinuation

variable {Ω : Type} {ι n : Type} [Fintype ι]

/-- The continued input has continuous paths where the family has. -/
lemma continuous_contInput (H₀ : Ω → Matrix n n ℂ) (sJ : ℝ≥0) {W : ι → ℝ≥0 → Ω → ℝ} (V : ι → Matrix n n ℂ) {ω : Ω}
    (hW : ∀ i, Continuous fun t => W i t ω) : Continuous fun t => contInput H₀ sJ W V t ω := by
  refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
  exact (Complex.continuous_ofReal.comp ((hW i).sub continuous_const)).smul continuous_const

/-- Where the input follows the Brownian formula along `W'` and the family `W` agrees with `W'`, the continued input is the
input. -/
lemma contInput_eq_of_formula {H : ℝ≥0 → Ω → Matrix n n ℂ} {sJ : ℝ≥0} {W W' : ι → ℝ≥0 → Ω → ℝ}
    {V : ι → Matrix n n ℂ} {ω : Ω} {t : ℝ≥0} (hW : ∀ i u, W i u ω = W' i u ω)
    (hH : H t ω = H sJ ω + ∑ i, ((W' i t ω - W' i sJ ω : ℝ) : ℂ) • V i) :
    contInput (fun ω => H sJ ω) sJ W V t ω = H t ω := by
  rw [hH, contInput]
  simp only [hW]

/-- Before `s_b` the boxes of the tests read with the final time `s_fin` are those read with `s_b`. -/
lemma doublingStart_eq_of_lt {η sJ sa sb sF t : ℝ} {k : ℕ} (hJ0 : 0 < heightLength (1 - sJ) η)
    (hpos : 0 < 1 - sF + η) (hsb : sb ≤ sF) (hsat : sa ≤ t) (htb : t < sb)
    (hak : heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η)
    (hbm : heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η)) :
    M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sF) η) (heightLength (1 - t) η) =
      M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - t) η) := by
  have hposb : 0 < 1 - sb + η := by linarith
  have hab : heightLength (1 - sa) η < heightLength (1 - sb) η := heightLength_lt (hsat.trans_lt htb) hposb
  have hb2 : heightLength (1 - sb) η ≤ 2 * heightLength (1 - sa) η := hbm ▸ min_le_left _ _
  have hbF : heightLength (1 - sb) η ≤ heightLength (1 - sF) η := hbm ▸ min_le_right _ _
  have hah : heightLength (1 - sa) η ≤ heightLength (1 - t) η := heightLength_le hsat (by linarith)
  have hhb : heightLength (1 - t) η < heightLength (1 - sb) η := heightLength_lt htb hposb
  rw [doublingStart_of_lt hJ0 hak hab hb2 hbF hah hhb, doublingStart_closed hJ0 hak hab hb2 hah]

/-- A doubling interval is not a single point unless it ends at `s_fin`. -/
lemma lt_or_eq_final {η sJ sa sb sF : ℝ} {k : ℕ} (hJ0 : 0 < heightLength (1 - sJ) η) (hpos : 0 < 1 - sF + η)
    (hsa : sa ≤ sF) (hsb : sb ≤ sF)
    (hak : heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η)
    (hbm : heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η)) :
    sa < sb ∨ sb = sF := by
  rcases lt_or_ge sa sb with h | h
  · exact Or.inl h
  · right
    have hposa : 0 < 1 - sa + η := by linarith
    have hposb : 0 < 1 - sb + η := by linarith
    have ha0 : 0 < heightLength (1 - sa) η := by rw [hak]; positivity
    have hle : heightLength (1 - sb) η ≤ heightLength (1 - sa) η := heightLength_le h hposa
    have hbF : heightLength (1 - sb) η = heightLength (1 - sF) η := by
      rw [hbm] at hle ⊢
      rcases min_choice (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η) with e | e
      · rw [e] at hle; linarith
      · exact e
    exact eq_of_heightLength_eq hposb hpos hbF

/-- **Membership up to `s_b` from membership before it.** A path continuous from `s_a` on, in a closed set at the times of
`[s_a, s]` (`s ≤ s_b`) before `s_b`, or at all of them if `s_b = s_fin`, is in it at every time of `[s_a, s]` when `s_a < s_b` or
`s_b = s_fin`. -/
lemma forall_mem_of_lt {E : Type} [TopologicalSpace E] {f : ℝ≥0 → E} {F : Set E} (hF : IsClosed F) {sa s sb sF : ℝ≥0}
    (hf : ContinuousOn f (Ici sa)) (hsb : s ≤ sb) (hab : sa < sb ∨ sb = sF)
    (h : ∀ t, sa ≤ t → t ≤ s → (t < sb ∨ sb = sF) → f t ∈ F) : ∀ t, sa ≤ t → t ≤ s → f t ∈ F := by
  intro t hst hts
  rcases lt_or_eq_of_le (hts.trans hsb) with hlt | heq
  · exact h t hst hts (Or.inl hlt)
  rcases hab with hab | hab
  · subst heq
    refine mem_of_forall_lt hF hab ((hf t hst).mono Ico_subset_Ici_self) fun u hu hut => ?_
    exact h u hu (hut.le.trans hts) (Or.inl hut)
  · exact h t hst hts (Or.inr hab)

end QD.FContinuation
