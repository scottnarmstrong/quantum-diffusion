module

public import QD.Defs.M9.Tests
public import QD.Lib.BoxPoincare
public import QD.Lib.NeumannBands

/-!
# Library: Poincaré inequalities on boxes of sites (§14.10)
-/

@[expose] public section

namespace QD.Lib.AltSlopes

open Finset

/-- The Poincaré inequality for a real function on a box, with the internal bonds only. -/
lemma box_poincare_real (f : (Fin 3 → ℤ) → ℝ) (lo hi : Fin 3 → ℤ) (hle : lo ≤ hi) (N : ℝ)
    (hN : ∀ i, (boxSide lo hi i : ℝ) ≤ N) :
    ∑ x ∈ box lo hi, (f x - (∑ y ∈ box lo hi, f y) / (box lo hi).card) ^ 2 ≤
      3 * N ^ 2 * ∑ k, ∑ x ∈ box lo hi, (if x k < hi k then (f (x + coordVec k) - f x) ^ 2 else 0) := by
  have h := Lib.BoxPoincare.box_poincare (fun x => (f x : ℂ)) lo hi hle hN
  have hn : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have havg : Lib.BoxPoincare.boxAvg (fun x => (f x : ℂ)) (box lo hi) =
      (((∑ y ∈ box lo hi, f y) / (box lo hi).card : ℝ) : ℂ) := by
    unfold Lib.BoxPoincare.boxAvg
    push_cast
    rfl
  rw [havg] at h
  simp only [← Complex.ofReal_sub, hn] at h
  refine h.trans (le_of_eq ?_)
  refine congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_)
  unfold Lib.BoxPoincare.bondSq
  split_ifs
  · rw [← Complex.ofReal_sub, hn]
    rfl
  · rfl

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The sites of `Λ` in `R`. -/
def sites (Λ R : Finset (Fin 3 → ℤ)) : Finset Λ :=
  univ.filter fun x => x.1 ∈ R

lemma mem_sites {R : Finset (Fin 3 → ℤ)} {x : Λ} : x ∈ sites Λ R ↔ x.1 ∈ R := by
  simp [sites]

lemma sum_sites {R : Finset (Fin 3 → ℤ)} (hR : R ⊆ Λ) (h : (Fin 3 → ℤ) → ℝ) :
    ∑ x ∈ sites Λ R, h x.1 = ∑ y ∈ R, h y := by
  rw [sites, sum_filter, sum_coe_sort Λ (fun y => if y ∈ R then h y else 0), sum_ite_mem,
    inter_eq_right.2 hR]

lemma card_sites {R : Finset (Fin 3 → ℤ)} (hR : R ⊆ Λ) : (sites Λ R).card = R.card := by
  have h := sum_sites hR (fun _ => 1)
  simpa using h

/-- The mean of `g` over the sites of `R`. -/
noncomputable def smean (R : Finset (Fin 3 → ℤ)) (g : Λ → ℝ) : ℝ :=
  (∑ x ∈ sites Λ R, g x) / (sites Λ R).card

lemma sub_poincare {lo hi : Fin 3 → ℤ} (hle : lo ≤ hi) (hR : box lo hi ⊆ Λ) {N : ℝ}
    (hN : ∀ i, (boxSide lo hi i : ℝ) ≤ N) (g : Λ → ℝ) :
    ∑ x ∈ sites Λ (box lo hi), (g x - smean (box lo hi) g) ^ 2 ≤
      3 * N ^ 2 * ∑ x ∈ sites Λ (box lo hi), ∑ k, edgeGrad g x k ^ 2 := by
  have h := box_poincare_real (M7.extendZero g) lo hi hle N hN
  have hmean : smean (box lo hi) g = (∑ y ∈ box lo hi, M7.extendZero g y) / (box lo hi).card := by
    rw [smean, card_sites hR, ← sum_sites hR]
    simp only [extendZero_val]
  have hl : ∑ x ∈ sites Λ (box lo hi), (g x - smean (box lo hi) g) ^ 2 =
      ∑ y ∈ box lo hi, (M7.extendZero g y - smean (box lo hi) g) ^ 2 := by
    rw [← sum_sites hR]
    simp only [extendZero_val]
  rw [hl, hmean]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_comm (s := sites Λ (box lo hi))]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_sites hR]
  refine sum_le_sum fun x hx => ?_
  split_ifs with hk
  · rw [mem_sites] at hx
    have hmem : x.1 + coordVec k ∈ box lo hi := by
      rw [Lib.Box.mem_box_iff] at hx ⊢
      intro i
      rw [Pi.add_apply]
      unfold coordVec
      by_cases hik : i = k
      · subst hik
        rw [Pi.single_eq_same]
        have := hx i
        omega
      · rw [Pi.single_eq_of_ne hik]
        simpa using hx i
    rw [edgeGrad, ite_eq_left (hR hmem), extendZero_val]
  · exact sq_nonneg _

/-- The mean over a part of `R` differs from any constant by at most the `ℓ²` distance on `R`. -/
lemma smean_sub_sq_le {Q R : Finset (Fin 3 → ℤ)} (hQR : Q ⊆ R) (hQ : 0 < (sites Λ Q).card) (g : Λ → ℝ) (c : ℝ) :
    (smean Q g - c) ^ 2 ≤ (∑ x ∈ sites Λ R, (g x - c) ^ 2) / (sites Λ Q).card := by
  have hc : (0 : ℝ) < (sites Λ Q).card := by exact_mod_cast hQ
  have hsub : sites Λ Q ⊆ sites Λ R := fun x hx => mem_sites.2 (hQR (mem_sites.1 hx))
  have e : smean Q g - c = (∑ x ∈ sites Λ Q, (g x - c)) / (sites Λ Q).card := by
    rw [smean, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [e, div_pow, div_le_div_iff₀ (by positivity) hc, sq ((sites Λ Q).card : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hc.le
  refine (sq_sum_le_card_mul_sum_sq (s := sites Λ Q) (f := fun x => g x - c)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) hc.le

/-- The mean differences of two parts of a box, by the Poincaré inequality on the box. -/
lemma mean_diff_le {lo hi : Fin 3 → ℤ} (hle : lo ≤ hi) (hR : box lo hi ⊆ Λ) {N v : ℝ} (hv : 0 < v)
    (hN : ∀ i, (boxSide lo hi i : ℝ) ≤ N) {Q Q' : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ box lo hi) (hQ' : Q' ⊆ box lo hi)
    (hQv : v ≤ (sites Λ Q).card) (hQ'v : v ≤ (sites Λ Q').card) (g : Λ → ℝ) :
    v * (smean Q' g - smean Q g) ^ 2 ≤ 12 * N ^ 2 * ∑ x ∈ sites Λ (box lo hi), ∑ k, edgeGrad g x k ^ 2 := by
  set c := smean (box lo hi) g with hc
  set D := ∑ x ∈ sites Λ (box lo hi), (g x - c) ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ P : Finset (Fin 3 → ℤ), P ⊆ box lo hi → v ≤ (sites Λ P).card → v * (smean P g - c) ^ 2 ≤ D := by
    intro P hP hPv
    have hpos : 0 < (sites Λ P).card := by exact_mod_cast hv.trans_le hPv
    have h := smean_sub_sq_le hP hpos g c
    rw [le_div_iff₀ (by exact_mod_cast hpos), mul_comm] at h
    exact (mul_le_mul_of_nonneg_right hPv (sq_nonneg _)).trans h
  have h1 := key Q hQ hQv
  have h2 := key Q' hQ' hQ'v
  have h3 := sub_poincare hle hR hN g
  rw [← hc, ← hD] at h3
  have h4 : (smean Q' g - smean Q g) ^ 2 ≤ 2 * (smean Q' g - c) ^ 2 + 2 * (smean Q g - c) ^ 2 := by
    nlinarith [sq_nonneg (smean Q' g - c + (smean Q g - c))]
  have h5 := mul_le_mul_of_nonneg_left h4 hv.le
  linarith

end QD.Lib.AltSlopes
