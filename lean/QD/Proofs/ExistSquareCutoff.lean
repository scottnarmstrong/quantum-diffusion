module

public import QD.Statements.Exist.ExistSquareCutoff
public import QD.Lib.CoordDist
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Proof of the claim `ExistSquareCutoff` (square partitions of unity with bounded overlap)

§14.10. The cutoffs are products over the coordinates of the profile `cos (π/2 · min |s| 1)` at spacing
`a`. Two neighbouring translates of the profile have squares `cos²` and `sin²`, so no normalization is needed. The overlap bound
is `11³ = 1331`.
-/

public section

open Real QD.Lib.CoordDist

namespace QD.ExistSquareCutoff

/-- The one-dimensional profile: one at `0`, zero outside `(-1, 1)`. -/
noncomputable def profile (s : ℝ) : ℝ :=
  cos (π / 2 * min |s| 1)

lemma profile_arg_mem (s : ℝ) : π / 2 * min |s| 1 ∈ Set.Icc (-(π / 2)) (π / 2) := by
  have h0 : 0 ≤ min |s| 1 := le_min (abs_nonneg s) zero_le_one
  have h1 : min |s| 1 ≤ 1 := min_le_right _ _
  have hπ := pi_pos
  exact ⟨by nlinarith, by nlinarith⟩

lemma profile_nonneg (s : ℝ) : 0 ≤ profile s :=
  cos_nonneg_of_mem_Icc (profile_arg_mem s)

lemma profile_le_one (s : ℝ) : profile s ≤ 1 :=
  cos_le_one _

lemma abs_lt_one_of_profile_ne_zero {s : ℝ} (h : profile s ≠ 0) : |s| < 1 := by
  by_contra hs
  push Not at hs
  exact h (by rw [profile, min_eq_right hs, mul_one, cos_pi_div_two])

lemma abs_profile_sub_le (s t : ℝ) : |profile s - profile t| ≤ π / 2 * |s - t| := by
  have hπ : 0 ≤ π / 2 := by positivity
  have h1 : |min |s| 1 - min |t| 1| ≤ |s - t| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact abs_abs_sub_abs_le_abs_sub s t
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hπ]
  exact mul_le_mul_of_nonneg_left h1 hπ

/-- The two translates that meet a point have squares summing to one. -/
lemma sum_profile_sq (s : ℝ) : ∑ m ∈ {⌊s⌋, ⌊s⌋ + 1}, profile (s - m) ^ 2 = 1 := by
  have h0 : 0 ≤ s - ⌊s⌋ := sub_nonneg.2 (Int.floor_le s)
  have h1 : s - ⌊s⌋ ≤ 1 := by linarith [Int.lt_floor_add_one s]
  have hne : ⌊s⌋ ≠ ⌊s⌋ + 1 := by omega
  have hA : profile (s - ⌊s⌋) = cos (π / 2 * (s - ⌊s⌋)) := by
    rw [profile, abs_of_nonneg h0, min_eq_left h1]
  have hB : profile (s - (⌊s⌋ + 1 : ℤ)) = sin (π / 2 * (s - ⌊s⌋)) := by
    have h2 : s - (⌊s⌋ + 1 : ℤ) = -(1 - (s - ⌊s⌋)) := by push_cast; ring
    rw [h2, profile, abs_neg, abs_of_nonneg (by linarith), min_eq_left (by linarith), mul_sub, mul_one,
      cos_pi_div_two_sub]
  rw [Finset.sum_pair hne, hA, hB, cos_sq_add_sin_sq]

/-- A product of numbers in `[0, 1]` moves by at most the sum of the moves of its factors. -/
lemma abs_prod_three_sub_le (f g : Fin 3 → ℝ) (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 1) :
    |∏ j, f j - ∏ j, g j| ≤ ∑ j, |f j - g j| := by
  have key : ∀ a b c d : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → d ∈ Set.Icc (0 : ℝ) 1 →
      |a * b - c * d| ≤ |a - c| + |b - d| := by
    intro a b c d ha hd
    have h : a * b - c * d = a * (b - d) + (a - c) * d := by ring
    rw [h, add_comm |a - c|]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    · rw [abs_mul, abs_of_nonneg hd.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hd.2
  have h01 : g 0 * g 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hg 0).1 (hg 1).1, (mul_le_mul (hg 0).2 (hg 1).2 (hg 1).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hf01 : f 0 * f 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hf 0).1 (hf 1).1, (mul_le_mul (hf 0).2 (hf 1).2 (hf 1).1 zero_le_one).trans_eq (one_mul 1)⟩
  simp only [Fin.prod_univ_three, Fin.sum_univ_three]
  exact (key _ _ _ _ hf01 (hg 2)).trans (add_le_add (key _ _ _ _ (hf 0) (hg 1)) le_rfl)

/-- The cutoff with index `k` at spacing `a`. -/
noncomputable def cutoff (a : ℝ) (k x : Fin 3 → ℤ) : ℝ :=
  ∏ j, profile (x j / a - k j)

/-- The indices of the cutoffs that can be nonzero at the site `x`. -/
noncomputable def nearIndices (a : ℝ) (x : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun j => {⌊(x j : ℝ) / a⌋, ⌊(x j : ℝ) / a⌋ + 1}

lemma sum_cutoff_sq {a : ℝ} {x : Fin 3 → ℤ} {K : Finset (Fin 3 → ℤ)} (hK : nearIndices a x ⊆ K) :
    ∑ k ∈ K, cutoff a k x ^ 2 = 1 := by
  have hzero : ∀ k ∈ K, k ∉ nearIndices a x → cutoff a k x ^ 2 = 0 := by
    intro k _ hk
    obtain ⟨j, hj⟩ : ∃ j, k j ∉ ({⌊(x j : ℝ) / a⌋, ⌊(x j : ℝ) / a⌋ + 1} : Finset ℤ) := by
      simpa only [nearIndices, Fintype.mem_piFinset, not_forall] using hk
    have h0 : profile (x j / a - k j) = 0 := by
      by_contra h
      have h1 := abs_lt.1 (abs_lt_one_of_profile_ne_zero h)
      have h2 : k j - 1 ≤ ⌊(x j : ℝ) / a⌋ := Int.le_floor.2 (by push_cast; linarith [h1.1])
      have h3 : ⌊(x j : ℝ) / a⌋ < k j + 1 := Int.floor_lt.2 (by push_cast; linarith [h1.2])
      exact hj (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [cutoff, Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_pow two_ne_zero]
  rw [← Finset.sum_subset hK hzero]
  simp only [cutoff, nearIndices, ← Finset.prod_pow]
  rw [← Finset.prod_univ_sum (fun j => {⌊(x j : ℝ) / a⌋, ⌊(x j : ℝ) / a⌋ + 1}) fun j m => profile (x j / a - m) ^ 2]
  exact Finset.prod_eq_one fun j _ => sum_profile_sq _

lemma abs_div_sub_lt_of_cutoff_ne_zero {a : ℝ} {k x : Fin 3 → ℤ} (h : cutoff a k x ≠ 0) (j : Fin 3) :
    |(x j : ℝ) / a - k j| < 1 :=
  abs_lt_one_of_profile_ne_zero (Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j))

lemma realSupDist_le_of_cutoff_ne_zero {a : ℝ} (ha : 0 < a) {k x : Fin 3 → ℤ} (h : cutoff a k x ≠ 0) :
    realSupDist (fun j => a * k j) x ≤ 2 * a := by
  refine Finset.sup'_le _ _ fun j _ => ?_
  have h1 := abs_div_sub_lt_of_cutoff_ne_zero h j
  have h2 : (x j : ℝ) - a * k j = a * (x j / a - k j) := by field_simp
  rw [h2, abs_mul, abs_of_pos ha, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

lemma abs_cutoff_sub_le {a : ℝ} (ha : 0 < a) (k x y : Fin 3 → ℤ) :
    |cutoff a k x - cutoff a k y| ≤ 3 * (π / 2) / a * supDist x y := by
  have hmem : ∀ s : ℝ, profile s ∈ Set.Icc (0 : ℝ) 1 := fun s => ⟨profile_nonneg s, profile_le_one s⟩
  refine (abs_prod_three_sub_le _ _ (fun _ => hmem _) fun _ => hmem _).trans ?_
  have h : ∀ j : Fin 3, |profile (x j / a - k j) - profile (y j / a - k j)| ≤ π / 2 * (supDist x y / a) := by
    intro j
    refine (abs_profile_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (abs_coord_sub_le_supDist x y j) ha.le
  refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  rw [Fin.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- At most `11³` centers `a k` have `x` in their box of radius `5 a`. -/
lemma card_overlap_le {a : ℝ} (ha : 0 < a) (x : Fin 3 → ℤ) (K : Finset (Fin 3 → ℤ)) :
    (K.filter fun k => x ∈ realBox (fun j => a * k j) (5 * a)).card ≤ 1331 := by
  have hsub : (K.filter fun k => x ∈ realBox (fun j => a * k j) (5 * a)) ⊆
      Fintype.piFinset fun j => Finset.Icc (⌊(x j : ℝ) / a⌋ - 5) (⌊(x j : ℝ) / a⌋ + 5) := by
    intro k hk
    have hx := (Finset.mem_filter.1 hk).2
    rw [realBox, Finset.mem_Icc] at hx
    refine Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_
    have h1 : a * k j - 5 * a ≤ x j := Int.ceil_le.1 (hx.1 j)
    have h2 : (x j : ℝ) ≤ a * k j + 5 * a := Int.le_floor.1 (hx.2 j)
    have h3 : (k j : ℝ) - 5 ≤ x j / a := (le_div_iff₀ ha).2 (by linarith)
    have h4 : (x j : ℝ) / a ≤ k j + 5 := (div_le_iff₀ ha).2 (by linarith)
    have h5 : k j - 5 ≤ ⌊(x j : ℝ) / a⌋ := Int.le_floor.2 (by push_cast; exact h3)
    have h6 : ⌊(x j : ℝ) / a⌋ ≤ k j + 5 := by
      have h7 := (Int.floor_le ((x j : ℝ) / a)).trans h4
      exact_mod_cast h7
    omega
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  have h11 : ∀ m : ℤ, (Finset.Icc (m - 5) (m + 5)).card = 11 := fun m => by
    rw [Int.card_Icc]; omega
  simp only [Fintype.card_piFinset, h11, Fin.prod_const]
  norm_num

theorem proof : QD.ExistSquareCutoff.Stmt := by
  refine ⟨1331, by norm_num, fun a ha Λ => ?_⟩
  have ha0 : 0 < a := one_pos.trans_le ha
  let K : Finset (Fin 3 → ℤ) := Λ.biUnion (nearIndices a)
  refine ⟨K, inferInstance, fun k => cutoff a k.1, fun k j => a * k.1 j, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.sum_coe_sort K fun k => cutoff a k x ^ 2]
    exact sum_cutoff_sq (Finset.subset_biUnion_of_mem (nearIndices a) hx)
  · exact fun k x h => realSupDist_le_of_cutoff_ne_zero ha0 h
  · intro k x y
    refine (abs_cutoff_sub_le ha0 k.1 x y).trans ?_
    have hC : 3 * (π / 2) ≤ 1331 := by linarith [pi_le_four]
    gcongr
  · intro x
    have hcard : (Finset.univ.filter fun k : K => x ∈ realBox (fun j => a * k.1 j) (5 * a)).card ≤ 1331 := by
      refine le_trans ?_ (card_overlap_le ha0 x K)
      refine Finset.card_le_card_of_injOn Subtype.val (fun k hk => ?_) Subtype.val_injective.injOn
      exact Finset.mem_filter.2 ⟨k.2, (Finset.mem_filter.1 hk).2⟩
    exact_mod_cast hcard

end QD.ExistSquareCutoff
