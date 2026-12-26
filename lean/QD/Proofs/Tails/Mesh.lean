module

public import QD.Proofs.Tails.Mass
public import Mathlib.Data.Fintype.BigOperators

/-!
# Proposition 20.1: meshes and union bounds

Source: ("Take a mesh of spacing `(rR)^{-b}` in the admissible set, choosing one point in each occupied
mesh cube") and : the cubes `∏ [h kᵢ, h (kᵢ + 1))` of a mesh of spacing `h` that meet a set bounded by `B` are at most
`(2B/h + 2)^k`; choosing a point of the set in each occupied cube, the union of the bad events at the chosen points has
probability at most the number of cubes times the bound at one point.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.Tails

/-- The number of integers `⌊a⌋ ≤ j ≤ ⌊b⌋`. -/
lemma card_Icc_floor_le (a b : ℝ) : ((Finset.Icc ⌊a⌋ ⌊b⌋).card : ℝ) ≤ max (b - a + 2) 0 := by
  rw [Int.card_Icc]
  have h : (((⌊b⌋ + 1 - ⌊a⌋).toNat : ℤ) : ℝ) = max ((⌊b⌋ + 1 - ⌊a⌋ : ℤ) : ℝ) 0 := by
    rw [Int.toNat_eq_max]
    push_cast
    rfl
  have h' : (((⌊b⌋ + 1 - ⌊a⌋).toNat : ℕ) : ℝ) = (((⌊b⌋ + 1 - ⌊a⌋).toNat : ℤ) : ℝ) := rfl
  rw [h', h]
  refine max_le_max ?_ le_rfl
  push_cast
  linarith [Int.floor_le b, Int.sub_one_lt_floor a]

/-- The mesh cube of spacing `h` containing a point. -/
noncomputable def meshIdx {k : ℕ} (h : ℝ) (v : Fin k → ℝ) : Fin k → ℤ :=
  fun i => ⌊v i / h⌋

/-- The mesh cubes meeting the box `[-B, B]^k`. -/
noncomputable def meshBox (k : ℕ) (h B : ℝ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc ⌊-B / h⌋ ⌊B / h⌋

lemma abs_sub_lt_of_meshIdx_eq {k : ℕ} {h : ℝ} (hh : 0 < h) {v w : Fin k → ℝ} (e : meshIdx h v = meshIdx h w)
    (i : Fin k) : |v i - w i| < h := by
  have e' : ⌊v i / h⌋ = ⌊w i / h⌋ := congrFun e i
  have h1 := Int.floor_le (v i / h)
  have h2 := Int.lt_floor_add_one (v i / h)
  have h3 := Int.floor_le (w i / h)
  have h4 := Int.lt_floor_add_one (w i / h)
  rw [e'] at h1 h2
  have k1 : v i / h - w i / h < 1 := by linarith
  have k2 : w i / h - v i / h < 1 := by linarith
  rw [← sub_div] at k1
  rw [← sub_div] at k2
  rw [div_lt_one hh] at k1 k2
  exact abs_sub_lt_iff.2 ⟨k1, k2⟩

lemma meshIdx_mem {k : ℕ} {h B : ℝ} (hh : 0 < h) {v : Fin k → ℝ} (hv : ∀ i, |v i| ≤ B) :
    meshIdx h v ∈ meshBox k h B := by
  rw [meshBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hv' := abs_le.1 (hv i)
  exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right hv'.1 hh.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right hv'.2 hh.le)⟩

lemma card_meshBox_le (k : ℕ) {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) :
    ((meshBox k h B).card : ℝ) ≤ (2 * B / h + 2) ^ k := by
  rw [meshBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k
  refine (card_Icc_floor_le _ _).trans (le_of_eq ?_)
  rw [max_eq_left]
  · ring
  · have : 0 ≤ B / h := by positivity
    rw [neg_div]
    linarith

/-- **Union bound over a mesh.** For each point of `S` there is a representative in `S` with the same mesh index, and the
bad events at the representatives lie in one set of probability at most `#J β`. -/
lemma mesh_union {Ω X ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Set X) (κ : X → ι) (J : Finset ι)
    (hJ : ∀ p ∈ S, κ p ∈ J) (bad : X → Set Ω) {β : ℝ≥0∞} (hβ : ∀ p ∈ S, P (bad p) ≤ β) :
    ∃ (rep : X → X) (B : Set Ω), P B ≤ J.card * β ∧ ∀ p ∈ S, rep p ∈ S ∧ κ (rep p) = κ p ∧ bad (rep p) ⊆ B := by
  classical
  let pick : ι → Set Ω := fun j => if h : ∃ p ∈ S, κ p = j then bad h.choose else ∅
  let rep : X → X := fun p => if h : ∃ p' ∈ S, κ p' = κ p then h.choose else p
  refine ⟨rep, ⋃ j ∈ J, pick j, ?_, fun p hp => ?_⟩
  · refine (measure_biUnion_finset_le J pick).trans ?_
    calc ∑ j ∈ J, P (pick j) ≤ ∑ _j ∈ J, β := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h : ∃ p ∈ S, κ p = j
          · have e : pick j = bad h.choose := dite_eq_left h
            rw [e]
            exact hβ _ h.choose_spec.1
          · have e : pick j = ∅ := dite_eq_right h
            rw [e, measure_empty]
            exact zero_le
      _ = J.card * β := by rw [Finset.sum_const, nsmul_eq_mul]
  · have h : ∃ p' ∈ S, κ p' = κ p := ⟨p, hp, rfl⟩
    have e : rep p = h.choose := dite_eq_left h
    refine ⟨by rw [e]; exact h.choose_spec.1, by rw [e]; exact h.choose_spec.2, ?_⟩
    intro w hw
    refine Set.mem_biUnion (hJ p hp) ?_
    have e' : pick (κ p) = bad h.choose := dite_eq_left h
    rw [e']
    rw [e] at hw
    exact hw

end QD.Tails
