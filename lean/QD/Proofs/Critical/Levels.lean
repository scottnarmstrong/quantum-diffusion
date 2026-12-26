module

public import QD.Proofs.Critical.Tests
public import QD.Statements.Exist.ExistLevel
public import QD.Lib.BoundaryLevels

/-!
# Proposition 22.2, Step 1: the list of tests handed to Proposition 21.4

proof of Proposition 22.2: at the level `J` of `r` (Definition 18.1; unique by `ExistLevel`) the tests are
`ζ(R(· - u))²`, `u ∈ U(R)`, with `R = y⁸`, `y = J^{σ/16}`; when `y` is large they satisfy the hypotheses of Proposition
21.4.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Critical

/-- The level of `r` is unique. -/
lemma level_unique (hLevel : QD.ExistLevel.Stmt) {M : ℕ} {B r : ℝ} (hM : 1 ≤ M) (hB : 1 < B) {j j' : ℕ}
    (hj : IsLevelOf M B r j) (hj' : IsLevelOf M B r j') : j = j' := by
  have hmono := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB.le
  have h0 : lengthJ M B 0 ^ (200 : ℝ) ≤ r :=
    (Real.rpow_le_rpow (by linarith [hmono.2 0]) (hmono.1 (Nat.zero_le j)) (by norm_num)).trans hj.1
  exact (hLevel M B hM hB r h0).unique hj hj'

/-- The scale `y = J^{σ/16}` of the tests at the level `j`. -/
noncomputable def scaleY (M : ℕ) (B σ : ℝ) (j : ℕ) : ℝ :=
  lengthJ M B j ^ (σ / 16)

/-- The tests handed to Proposition 21.4: `ζ(y⁸(· - u))²`, `u ∈ U(y⁸)`, at the level of `r` when the scale is
good. -/
noncomputable def testList (ζ : R3 → ℝ) (U : ℝ → Finset R3) (B σ : ℝ) (good : ℝ → ℕ → Prop) (M r : ℕ) :
    List (R3 → ℝ) := by
  classical
  exact if h : 1 ≤ M ∧ ∃ j, IsLevelOf M B r j ∧ good (scaleY M B σ j) r then
    (U (scaleY M B σ h.2.choose ^ 8)).toList.map (testFn ζ (scaleY M B σ h.2.choose ^ 8)) else []

lemma mem_testList {ζ : R3 → ℝ} {U : ℝ → Finset R3} {B σ : ℝ} {good : ℝ → ℕ → Prop} (hLevel : QD.ExistLevel.Stmt)
    (hB : 1 < B) {M r j : ℕ} (hj : IsLevelOf M B r j) {f : R3 → ℝ} (hf : f ∈ testList ζ U B σ good M r) :
    1 ≤ M ∧ good (scaleY M B σ j) r ∧ ∃ u ∈ U (scaleY M B σ j ^ 8), f = testFn ζ (scaleY M B σ j ^ 8) u := by
  classical
  unfold testList at hf
  split_ifs at hf with h
  · have hj' := h.2.choose_spec
    have he : h.2.choose = j := level_unique hLevel h.1 hB hj'.1 hj
    rw [he] at hf hj'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
    exact ⟨h.1, hj'.2, u, Finset.mem_toList.1 hu, rfl⟩
  · simp at hf

lemma mem_testList_of {ζ : R3 → ℝ} {U : ℝ → Finset R3} {B σ : ℝ} {good : ℝ → ℕ → Prop} (hLevel : QD.ExistLevel.Stmt)
    (hB : 1 < B) {M r j : ℕ} (hM : 1 ≤ M) (hj : IsLevelOf M B r j) (hg : good (scaleY M B σ j) r) {u : R3}
    (hu : u ∈ U (scaleY M B σ j ^ 8)) : testFn ζ (scaleY M B σ j ^ 8) u ∈ testList ζ U B σ good M r := by
  classical
  have h : 1 ≤ M ∧ ∃ j, IsLevelOf M B r j ∧ good (scaleY M B σ j) r := ⟨hM, j, hj, hg⟩
  have he : h.2.choose = j := level_unique hLevel hM hB h.2.choose_spec.1 hj
  unfold testList
  rw [dite_eq_left_of_eq_true (eq_true h), he]
  exact List.mem_map.2 ⟨u, Finset.mem_toList.2 hu, rfl⟩

lemma length_testList_le {ζ : R3 → ℝ} {U : ℝ → Finset R3} {B σ : ℝ} {good : ℝ → ℕ → Prop}
    {M r : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hgood : ∀ y, good y r → ((U (y ^ 8)).card : ℝ) ≤ N) : ((testList ζ U B σ good M r).length : ℝ) ≤ N := by
  classical
  unfold testList
  split_ifs with h
  · have hj' := h.2.choose_spec
    rw [List.length_map, Finset.length_toList]
    exact hgood _ hj'.2
  · simpa using hN

end QD.Critical
