module

public import QD.Proofs.Blocks.Tests
public import QD.Defs.Model.Lattice
public import Mathlib.Data.Fintype.Pi

/-!
# Proposition 21.1: the frequency mesh and the deterministic list of tests

Source: ("Use Proposition 21.4 … at the points of a frequency mesh of spacing `r^{-10}`. The mesh has
at most `Cr^{31}` points"). The mesh points are `h n`, `n ∈ ℤ³`, `|h n| ≤ R + 1`; every `|q| ≤ R` is within `h` of one. The list
holds the cut-off cosine and sine tests at the mesh points; for `h = r^{-10}`, `1 ≤ R ≤ r` its length is at most `r^{43}`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace QD.Blocks

/-- The mesh point `h n`. -/
noncomputable def meshPt (h : ℝ) (n : Site) : R3 :=
  h • Site.toE n

/-- The box size `N = ⌈(R + 1)/h⌉`. -/
noncomputable def meshN (h R : ℝ) : ℕ :=
  ⌈(R + 1) / h⌉₊

/-- The mesh: `n` in the box `[-N, N]³` with `|h n| ≤ R + 1`. -/
noncomputable def meshSet (h R : ℝ) : Finset Site :=
  open Classical in
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(meshN h R : ℤ)) (meshN h R)).filter
    fun n => ‖meshPt h n‖ ≤ R + 1

/-- The tests at the mesh points. -/
noncomputable def testList (ρ h R : ℝ) : List (R3 → ℝ) :=
  (meshSet h R).toList.flatMap fun n => [cosTest zeta ρ (meshPt h n), sinTest zeta ρ (meshPt h n)]

lemma mem_testList_cos {ρ h R : ℝ} {n : Site} (hn : n ∈ meshSet h R) :
    cosTest zeta ρ (meshPt h n) ∈ testList ρ h R := by
  unfold testList
  rw [List.mem_flatMap]
  exact ⟨n, Finset.mem_toList.2 hn, by simp⟩

lemma mem_testList_sin {ρ h R : ℝ} {n : Site} (hn : n ∈ meshSet h R) :
    sinTest zeta ρ (meshPt h n) ∈ testList ρ h R := by
  unfold testList
  rw [List.mem_flatMap]
  exact ⟨n, Finset.mem_toList.2 hn, by simp⟩

lemma mem_testList {ρ h R : ℝ} {f : R3 → ℝ} (hf : f ∈ testList ρ h R) :
    ∃ n ∈ meshSet h R, f = cosTest zeta ρ (meshPt h n) ∨ f = sinTest zeta ρ (meshPt h n) := by
  unfold testList at hf
  rw [List.mem_flatMap] at hf
  obtain ⟨n, hn, hf⟩ := hf
  refine ⟨n, Finset.mem_toList.1 hn, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  exact hf

lemma norm_meshPt_le {h R : ℝ} {n : Site} (hn : n ∈ meshSet h R) : ‖meshPt h n‖ ≤ R + 1 := by
  unfold meshSet at hn
  exact (Finset.mem_filter.1 hn).2

lemma length_testList (ρ h R : ℝ) : (testList ρ h R).length = 2 * (meshSet h R).card := by
  unfold testList
  rw [List.length_flatMap]
  simp [List.map_const', Finset.length_toList, mul_comm]

lemma card_meshSet_le (h R : ℝ) : (meshSet h R).card ≤ (2 * meshN h R + 1) ^ 3 := by
  classical
  unfold meshSet
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply le_of_eq
  congr 1
  omega

/-- Every `|q| ≤ R` is within `h` of a mesh point. -/
lemma exists_meshPt {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {q : R3} (hq : ‖q‖ ≤ R) :
    ∃ n ∈ meshSet h R, ‖q - meshPt h n‖ ≤ h := by
  classical
  set n : Site := fun i => round (q i / h) with hn
  have hcoord : ∀ i : Fin 3, |q i - h * n i| ≤ h / 2 := by
    intro i
    have h1 := abs_sub_round (q i / h)
    have h2 : q i - h * (round (q i / h) : ℝ) = h * (q i / h - round (q i / h)) := by field_simp
    rw [hn]
    simp only
    rw [h2, abs_mul, abs_of_pos hh]
    nlinarith
  have hdist : ‖q - meshPt h n‖ ≤ h := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hh.le]
    simp only [meshPt, Site.toE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_three]
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    have e0 : (q 0 - h * (n 0 : ℝ)) ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
    have e1 : (q 1 - h * (n 1 : ℝ)) ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have e2 : (q 2 - h * (n 2 : ℝ)) ^ 2 ≤ (h / 2) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    nlinarith
  refine ⟨n, ?_, hdist⟩
  unfold meshSet
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  have hnorm : ‖meshPt h n‖ ≤ R + 1 := by
    have := norm_sub_norm_le (meshPt h n) q
    rw [norm_sub_rev] at this
    linarith
  refine ⟨fun i => ?_, hnorm⟩
  rw [Finset.mem_Icc]
  have hqi : |q i| ≤ R := (PiLp.norm_apply_le q i).trans hq
  have hround : |(n i : ℝ)| ≤ |q i / h| + 1 / 2 := by
    have := abs_sub_round (q i / h)
    rw [hn]
    have h3 := abs_sub_abs_le_abs_sub (round (q i / h) : ℝ) (q i / h)
    rw [abs_sub_comm] at h3
    linarith
  have hN : (R + 1) / h ≤ (meshN h R : ℝ) := Nat.le_ceil _
  have hqh : |q i / h| ≤ R / h := by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hqi hh.le
  have hR1 : R / h + 1 / 2 ≤ (R + 1) / h := by
    rw [add_div]
    have : 1 / 2 ≤ 1 / h := by rw [div_le_div_iff₀ (by norm_num) hh]; linarith
    linarith
  have hfin : |(n i : ℝ)| ≤ meshN h R := by linarith
  rw [abs_le] at hfin
  constructor
  · exact_mod_cast hfin.1
  · exact_mod_cast hfin.2

/-- The length of the list for `h = r^{-10}` and `1 ≤ R ≤ r`, `r ≥ 2`. -/
lemma length_testList_le {r : ℕ} (hr : 2 ≤ r) {R : ℝ} (hR1 : 1 ≤ R) (hRr : R ≤ r) (ρ : ℝ) :
    ((testList ρ ((r : ℝ) ^ (-10 : ℝ)) R).length : ℝ) ≤ (r : ℝ) ^ (43 : ℕ) := by
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hh : (r : ℝ) ^ (-10 : ℝ) = ((r : ℝ) ^ (10 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hrpos.le]
    norm_cast
  have hN : (meshN ((r : ℝ) ^ (-10 : ℝ)) R : ℝ) ≤ 3 * (r : ℝ) ^ (11 : ℕ) := by
    unfold meshN
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (R + 1) / (r : ℝ) ^ (-10 : ℝ) by positivity)).le
    rw [hh, div_inv_eq_mul] at h1 ⊢
    have h10 : (1 : ℝ) ≤ (r : ℝ) ^ (10 : ℕ) := one_le_pow₀ (by linarith)
    have : (R + 1) * (r : ℝ) ^ (10 : ℕ) + 1 ≤ 3 * (r : ℝ) ^ (11 : ℕ) := by
      rw [pow_succ]
      nlinarith
    linarith
  rw [length_testList]
  push_cast
  have hc : ((meshSet ((r : ℝ) ^ (-10 : ℝ)) R).card : ℝ) ≤ (2 * (meshN ((r : ℝ) ^ (-10 : ℝ)) R : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_meshSet_le _ _
  have h11 : (1 : ℝ) ≤ (r : ℝ) ^ (11 : ℕ) := one_le_pow₀ (by linarith)
  have h7 : 2 * (meshN ((r : ℝ) ^ (-10 : ℝ)) R : ℝ) + 1 ≤ 7 * (r : ℝ) ^ (11 : ℕ) := by linarith
  have hc' : ((meshSet ((r : ℝ) ^ (-10 : ℝ)) R).card : ℝ) ≤ 343 * (r : ℝ) ^ (33 : ℕ) := by
    refine hc.trans ?_
    calc (2 * (meshN ((r : ℝ) ^ (-10 : ℝ)) R : ℝ) + 1) ^ 3 ≤ (7 * (r : ℝ) ^ (11 : ℕ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h7 3
      _ = 343 * (r : ℝ) ^ (33 : ℕ) := by ring
  have h10 : (1024 : ℝ) ≤ (r : ℝ) ^ (10 : ℕ) := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ (r : ℝ) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) hr0 10
  have h33 : (0 : ℝ) ≤ (r : ℝ) ^ (33 : ℕ) := by positivity
  calc 2 * ((meshSet ((r : ℝ) ^ (-10 : ℝ)) R).card : ℝ) ≤ 686 * (r : ℝ) ^ (33 : ℕ) := by linarith
    _ ≤ (r : ℝ) ^ (10 : ℕ) * (r : ℝ) ^ (33 : ℕ) := by nlinarith
    _ = (r : ℝ) ^ (43 : ℕ) := by rw [← pow_add]

end QD.Blocks
