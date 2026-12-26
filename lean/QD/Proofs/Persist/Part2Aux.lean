module

public import QD.Proofs.Persist.Part2Num
public import QD.Proofs.Persist.ColumnOk
public import QD.Lib.BranchRegularity.Thresholds
public import Mathlib.Data.Fintype.BigOperators

/-!
# Persistence, part 2 (block): the index sets and the coefficient bounds

Proposition 8.11. The families (`famFinset`, at most `|further| + 1`) and the multi-indices
(`kSet B`: `|k| ≤ B`, at most `(B + 1)³`) indexing the union bound of part 2; `famOrd_le`, `Cq_famOrd_le`: the order and the
constant of Lemma 8.20 of a family are at most their sums over the families; `block_ratio_le`: `𝖻 > 0` and
`υ/𝖻 (+ L^{-20}) ≤ Υ = (√|C_d| + 2) R² L^{-9·10⁻⁵}` in both systems; `ennreal_count`: the count times the probability.
-/

public section

open scoped NNReal ENNReal

namespace QD.Persist

/-- The families of the tests: the base family `none` and the further families. -/
@[expose] noncomputable def famFinset (further : List (ℕ × ℝ)) : Finset (Option (ℕ × ℝ)) := by
  classical exact insert none (further.toFinset.image some)

lemma mem_famFinset {further : List (ℕ × ℝ)} {cont : Bool} {F : Option (ℕ × ℝ)}
    (h : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) : F ∈ famFinset further := by
  classical
  unfold famFinset
  rcases h with rfl | ⟨-, F', hF', rfl⟩
  · exact Finset.mem_insert_self _ _
  · rw [Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨F', List.mem_toFinset.2 hF', rfl⟩

lemma card_famFinset (further : List (ℕ × ℝ)) : (famFinset further).card ≤ further.length + 1 := by
  classical
  unfold famFinset
  refine (Finset.card_insert_le _ _).trans ?_
  have := (Finset.card_image_le (s := further.toFinset) (f := some)).trans (List.toFinset_card_le further)
  convert Nat.add_le_add_right this 1

/-- The multi-indices with `kᵢ ≤ B`. -/
@[expose] def kSet (B : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (B + 1)

lemma mem_kSet {B : ℕ} {k : Fin 3 → ℕ} (h : multiIndexAbs k ≤ B) : k ∈ kSet B := by
  unfold kSet
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have : k i ≤ multiIndexAbs k := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma card_kSet (B : ℕ) : (kSet B).card = (B + 1) ^ 3 := by
  simp [kSet]

lemma famOrd_le {qstar : ℕ} {further : List (ℕ × ℝ)} {cont : Bool} {F : Option (ℕ × ℝ)}
    (h : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) :
    famOrd qstar F ≤ qstar + (further.map Prod.fst).sum := by
  rcases h with rfl | ⟨-, F', hF', rfl⟩
  · exact Nat.le_add_right _ _
  · change F'.1 ≤ _
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) hF')).trans (Nat.le_add_left _ _)

lemma Cq_famOrd_le {Cq : ℕ → ℝ} (hCq : ∀ q, 0 < Cq q) {qstar : ℕ} {further : List (ℕ × ℝ)} {cont : Bool}
    {F : Option (ℕ × ℝ)} (h : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) :
    Cq (famOrd qstar F) ≤ Cq qstar + (further.map fun F => Cq F.1).sum := by
  have hnn : ∀ x ∈ further.map (fun F => Cq F.1), 0 ≤ x := by
    intro x hx
    obtain ⟨F, -, rfl⟩ := List.mem_map.1 hx
    exact (hCq _).le
  rcases h with rfl | ⟨-, F', hF', rfl⟩
  · exact le_add_of_nonneg_right (List.sum_nonneg hnn)
  · exact (List.single_le_sum hnn _ (List.mem_map_of_mem (f := fun F => Cq F.1) hF')).trans
      (le_add_of_nonneg_left (hCq _).le)

/-- **`𝖻 > 0` and `υ/𝖻 (+ L^{-20}) ≤ Υ`** in both systems. -/
lemma block_ratio_le {cont : Bool} {Cd J L R η u : ℝ} {k qstar : ℕ} (hL : 2 ≤ L) (hR : 1 ≤ R)
    (hpos : 0 < 1 - u + η) (hη : 0 ≤ η) (hc : cont = true → 1 ≤ Cd ∧ L = J ∧ timeOf J ≤ u) :
    0 < (if cont then M4.bCont J (heightLength (1 - u) η) else M4.bJump L) ∧
    (if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - u) η)
        (heightLength (1 - timeOf J) η)) (heightLength (1 - u) η) else M4.upsilonJump L) /
        (if cont then M4.bCont J (heightLength (1 - u) η) else M4.bJump L) +
      (if cont = false ∧ qstar < k then L ^ (-20 : ℤ) else 0) ≤
      (Real.sqrt |Cd| + 2) * R ^ 2 * L ^ (-(9 / 10 ^ 5 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hh : 0 < heightLength (1 - u) η := QD.Lib.BranchRegularity.heightLength_pos hpos
  cases cont
  · simp only [Bool.false_eq_true, ite_false, true_and]
    refine ⟨by unfold M4.bJump; positivity, ?_⟩
    have h1 := jump_ratio_le (Cd := Cd) (by linarith : (1 : ℝ) ≤ L) hR
    have h2 : (0 : ℝ) ≤ L ^ (-20 : ℤ) := by positivity
    split_ifs <;> linarith
  · obtain ⟨hCd, hLJ, hJu⟩ := hc rfl
    subst hLJ
    simp only [ite_true, Bool.true_eq_false, false_and, ite_false, add_zero]
    have hJpos : 0 < 1 - timeOf L + η := by
      unfold timeOf
      have : 0 < L ^ (-2 : ℝ) := by positivity
      linarith
    have hJ0 : 0 ≤ heightLength (1 - timeOf L) η := (QD.Lib.BranchRegularity.heightLength_pos hJpos).le
    have hJle : heightLength (1 - timeOf L) η ≤ heightLength (1 - u) η :=
      QD.Lib.BranchRegularity.heightLength_mono hpos hJu
    refine ⟨by unfold M4.bCont; positivity, ?_⟩
    exact upsilonCont_div_bCont_le hCd (by linarith) hh hJ0 hJle

/-- The count times the probability, in `ℝ≥0∞`. -/
lemma ennreal_count (a b c : ℕ) (e : ℝ) (X : ℝ≥0∞) :
    (a : ℝ≥0∞) * ((b : ℝ≥0∞) * ((c : ℝ≥0∞) * ENNReal.ofReal e * X)) =
      ENNReal.ofReal (((a * b * c : ℕ) : ℝ) * e) * X := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  push_cast
  ring

end QD.Persist
