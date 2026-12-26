module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Lemma 20.5: a plateau with derivative bounds uniform in its endpoints

"choose a real smooth cutoff equal to one on `supp χ₁ ∪ supp χ₂` and supported in a neighborhood
smaller than the bulk margin". The cutoff of an interval `[lo, hi]` with margin `r` is a product of two rescaled smooth
transitions, so its derivatives are bounded independently of `lo` and `hi`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace QD.IncrementsCharacter

/-- Every derivative of the smooth transition is bounded. -/
lemma exists_bound_smoothTransition (j : ℕ) : ∃ B : ℝ, ∀ x, |iteratedDeriv j Real.smoothTransition x| ≤ B := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, fun x => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (iteratedDeriv j Real.smoothTransition) :=
    hs.continuous_iteratedDeriv j (by exact_mod_cast le_top)
  have h0 : ∀ x ∉ Icc (0 : ℝ) 1, iteratedDeriv j Real.smoothTransition x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    have key : ∀ (c : ℝ), Real.smoothTransition =ᶠ[nhds x] (fun _ => c) →
        iteratedDeriv j Real.smoothTransition x = 0 := fun c e => by
      rw [e.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hj.ne']
    rcases hx with hx | hx
    · refine key 0 (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => ?_)
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    · refine key 1 (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ?_)
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [h0 x hx, abs_zero]
    exact le_max_right _ _

/-- The derivatives of the smooth transition after an affine change of variable. -/
lemma abs_iteratedDeriv_transition_affine (j : ℕ) (a b : ℝ) {B : ℝ}
    (hB : ∀ x, |iteratedDeriv j Real.smoothTransition x| ≤ B) (θ : ℝ) :
    |iteratedDeriv j (fun x => Real.smoothTransition (a * x + b)) θ| ≤ |a| ^ j * B := by
  have h1 : ContDiff ℝ j fun y => Real.smoothTransition (y + b) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have h2 := congrFun (iteratedDeriv_comp_const_mul h1 a) θ
  have h3 := congrFun (iteratedDeriv_comp_add_const j Real.smoothTransition b) (a * θ)
  rw [h2, h3, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg (abs_nonneg _) _)

/-- **The plateau**: equal to one on `[lo, hi]`, supported in its `r`-neighbourhood, with derivative bounds up to order `n` that
depend only on `n` and `r`. -/
lemma exists_uniform_plateau (n : ℕ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ lo hi : ℝ, ∃ χ : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ θ ∈ Icc lo hi, χ θ = 1) ∧ (∀ θ, |χ θ| ≤ 1) ∧ tsupport χ ⊆ Icc (lo - r) (hi + r) ∧
      ∀ i ≤ n, ∀ θ, |iteratedDeriv i χ θ| ≤ K := by
  choose B hB using exists_bound_smoothTransition
  set B' : ℝ := ∑ j ∈ Finset.range (n + 1), |r⁻¹| ^ j * |B j| with hB'
  have hB0 : 0 ≤ B' := Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  refine ⟨2 ^ n * B' * B', mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hB0) hB0, fun lo hi => ?_⟩
  set f : ℝ → ℝ := fun x => Real.smoothTransition (r⁻¹ * x + (1 - r⁻¹ * lo)) with hf
  set g : ℝ → ℝ := fun x => Real.smoothTransition (-r⁻¹ * x + (1 + r⁻¹ * hi)) with hg
  have hfs : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hgs : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have hterm : ∀ (a b : ℝ), |a| = |r⁻¹| → ∀ j ≤ n, ∀ θ,
      |iteratedDeriv j (fun x => Real.smoothTransition (a * x + b)) θ| ≤ B' := by
    intro a b ha j hj θ
    refine (abs_iteratedDeriv_transition_affine j a b (hB j) θ).trans ?_
    rw [ha]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (abs_nonneg _) _)).trans ?_
    exact Finset.single_le_sum (f := fun j => |r⁻¹| ^ j * |B j|)
      (fun j _ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨fun x => f x * g x, hfs.mul hgs, fun θ hθ => ?_, fun θ => ?_, ?_, fun i hi' θ => ?_⟩
  · have h1 : 1 ≤ r⁻¹ * θ + (1 - r⁻¹ * lo) := by
      have := mul_le_mul_of_nonneg_left hθ.1 hri.le
      linarith only [this]
    have h2 : 1 ≤ -r⁻¹ * θ + (1 + r⁻¹ * hi) := by
      have := mul_le_mul_of_nonneg_left hθ.2 hri.le
      linarith only [this]
    simp only [hf, hg, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  · rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
    exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)
  · refine closure_minimal (fun θ hθ => ?_) isClosed_Icc
    rw [Function.mem_support, mul_ne_zero_iff] at hθ
    refine ⟨not_lt.1 fun h => hθ.1 (Real.smoothTransition.zero_of_nonpos ?_),
      not_lt.1 fun h => hθ.2 (Real.smoothTransition.zero_of_nonpos ?_)⟩
    · have := mul_le_mul_of_nonneg_left h.le hri.le
      rw [mul_sub, hrr] at this
      linarith only [this]
    · have := mul_le_mul_of_nonneg_left h.le hri.le
      rw [mul_add, hrr] at this
      linarith only [this]
  · have hN : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hfs hgs θ (n := i) hN
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
    refine h.trans ?_
    have hk : ∀ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * |iteratedDeriv k f θ| * |iteratedDeriv (i - k) g θ| ≤
        (i.choose k : ℝ) * (B' * B') := by
      intro k hk
      have h1 : |iteratedDeriv k f θ| ≤ B' :=
        hterm _ _ rfl k (le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hi') θ
      have h2 : |iteratedDeriv (i - k) g θ| ≤ B' :=
        hterm _ _ (abs_neg _) (i - k) (le_trans (Nat.sub_le _ _) hi') θ
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hB0) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hk).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi') hB0) hB0

/-- **The cutoff of a compact set**: equal to one on `S` (zero if `S` is empty) and supported within distance `r` of the convex
hull of `S`, with derivative bounds that do not depend on `S`. -/
lemma exists_uniform_cover (n : ℕ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Set ℝ, IsCompact S → ∃ χ : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ θ ∈ S, χ θ = 1) ∧ (∀ θ, |χ θ| ≤ 1) ∧
      (∀ θ ∈ tsupport χ, ∃ a ∈ S, ∃ b ∈ S, a - r ≤ θ ∧ θ ≤ b + r) ∧ ∀ i ≤ n, ∀ θ, |iteratedDeriv i χ θ| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_uniform_plateau n hr
  refine ⟨K, hK0, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨fun _ => 0, contDiff_const, fun θ hθ => by simp [h] at hθ,
      fun _ => by rw [abs_zero]; exact zero_le_one, fun θ hθ => ?_, fun i _ θ => ?_⟩
    · rw [show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, tsupport_zero] at hθ
      exact hθ.elim
    · rw [iteratedDeriv_const, ite_self, abs_zero]
      exact hK0
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hK (sInf S) (sSup S)
  refine ⟨χ, h1, fun θ hθ => h2 θ ⟨csInf_le hS.bddBelow hθ, le_csSup hS.bddAbove hθ⟩, h3, fun θ hθ => ?_, h5⟩
  have k := h4 hθ
  exact ⟨_, hS.sInf_mem h, _, hS.sSup_mem h, k.1, k.2⟩

end QD.IncrementsCharacter
