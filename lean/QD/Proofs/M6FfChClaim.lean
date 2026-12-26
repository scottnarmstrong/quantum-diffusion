module

public import QD.Statements.M6.M6FfChClaim
public import QD.Lib.Shells
public import QD.Lib.Profile

/-!
# Claim `M6FfChClaim`: `f * f ≤ C h` and `p * p ≤ C h²` with `C` independent of the order

The profile of order `q ≥ 40` is at most the profile of order `40` at the same length scale (Bernoulli). Shell summation gives
`∑ f ≤ C h²` and `∑ f² ≤ C h`, and Cauchy–Schwarz concludes.
-/

@[expose] public section

open Finset

namespace QD.M6FfChClaim

lemma supDist_symm (x y : Fin 3 → ℤ) : supDist x y = supDist y x := by
  unfold supDist
  exact Finset.sup_congr rfl fun i _ => by omega

/-- `∑_j (1 + j/L)⁻² ≤ 2 L` for `L ≥ 2`, by telescoping. -/
lemma sum_inv_sq_le {L : ℝ} (hL : 2 ≤ L) (N : ℕ) : ∑ j ∈ range N, ((1 + (j : ℝ) / L)⁻¹) ^ 2 ≤ 2 * L := by
  have hL0 : 0 < L := by linarith
  set a : ℕ → ℝ := fun j => L ^ 2 / (L - 1 + j) with ha
  have hpos : ∀ j : ℕ, 0 < L - 1 + (j : ℝ) := fun j => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hterm : ∀ j ∈ range N, ((1 + (j : ℝ) / L)⁻¹) ^ 2 ≤ a j - a (j + 1) := by
    intro j _
    have h1 := hpos j
    have h2 : 0 < L + (j : ℝ) := by linarith
    have e1 : ((1 + (j : ℝ) / L)⁻¹) ^ 2 = L ^ 2 / ((L + j) * (L + j)) := by
      field_simp
    have e2 : a j - a (j + 1) = L ^ 2 / ((L - 1 + j) * (L + j)) := by
      have h3 : L - 1 + ((j + 1 : ℕ) : ℝ) = L + j := by
        push_cast
        ring
      simp only [ha]
      rw [h3, div_sub_div _ _ h1.ne' h2.ne']
      congr 1
      ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (sq_nonneg L) (mul_pos h1 h2) (mul_le_mul_of_nonneg_right (by linarith) h2.le)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_range_sub']
  have h1 : 0 ≤ a N := div_nonneg (sq_nonneg L) (hpos N).le
  have h2 : a 0 ≤ 2 * L := by
    simp only [ha, Nat.cast_zero, add_zero]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The profile of order `q ≥ 40` is at most the one of order `40` at the length scale `L = 40 C h`. -/
lemma sqProfile_le {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hh : 0 < h) (x y : Fin 3 → ℤ) :
    M6.sqProfile Cpr q h x y ≤
      (1 + (supDist x y : ℝ))⁻¹ * ((1 + (supDist x y : ℝ) / (40 * Cpr * h))⁻¹) ^ 40 := by
  unfold M6.sqProfile
  set r : ℝ := (supDist x y : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hq0 : 0 < q := by linarith
  set t : ℝ := r / (Cpr * q * h) with ht
  have ht0 : 0 ≤ t := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb : 1 + r / (40 * Cpr * h) ≤ (1 + t) ^ (q / 40) := by
    have h1 := one_add_mul_self_le_rpow_one_add (s := t) (by linarith) (p := q / 40) (by linarith)
    have e : q / 40 * t = r / (40 * Cpr * h) := by
      rw [ht]
      field_simp
    rwa [e] at h1
  have h2 : (1 + r / (40 * Cpr * h)) ^ 40 ≤ (1 + t) ^ q := by
    refine (pow_le_pow_left₀ (by positivity) hb 40).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by linarith)]
    congr 1
    push_cast
    ring
  rw [Real.rpow_neg (by linarith), inv_pow]
  exact inv_anti₀ (by positivity) h2

lemma sqProfile_nonneg {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hh : 0 < h) (x y : Fin 3 → ℤ) :
    0 ≤ M6.sqProfile Cpr q h x y := by
  have hq0 : 0 < q := by linarith
  unfold M6.sqProfile
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

/-- The two shell sums `∑ f ≤ 54 L²` and `∑ f² ≤ 54 L`, `L = 40 C h`. -/
lemma sums_le {Cpr q h : ℝ} (hC : 1 ≤ Cpr) (hq : 40 ≤ q) (hh : 1 / 2 ≤ h) (Λ : Finset (Fin 3 → ℤ))
    (y : Fin 3 → ℤ) :
    ∑ u ∈ Λ, M6.sqProfile Cpr q h u y ≤ 54 * (40 * Cpr * h) ^ 2 ∧
      ∑ u ∈ Λ, M6.sqProfile Cpr q h u y ^ 2 ≤ 54 * (40 * Cpr * h) := by
  have hC0 : 0 < Cpr := by linarith
  have hh0 : 0 < h := by linarith
  set L : ℝ := 40 * Cpr * h with hL
  have hL2 : 2 ≤ L := by
    have h1 : 1 / 2 ≤ Cpr * h := hh.trans (le_mul_of_one_le_left hh0.le hC)
    rw [hL, mul_assoc]
    linarith
  have hL0 : 0 < L := by linarith
  set g : ℕ → ℝ := fun j => (1 + (j : ℝ) / L)⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hg1 : ∀ j, g j ≤ 1 := fun j => by
    have : (0 : ℝ) ≤ (j : ℝ) / L := by positivity
    exact inv_le_one_of_one_le₀ (by linarith)
  have hf : ∀ u, M6.sqProfile Cpr q h u y ≤ (1 + (supDist u y : ℝ))⁻¹ * g (supDist u y) ^ 40 :=
    fun u => sqProfile_le hC0 hq hh0 u y
  constructor
  · set F : ℕ → ℝ := fun j => (1 + (j : ℝ))⁻¹ * g j ^ 40 with hF
    have hF0 : ∀ j, 0 ≤ F j := fun j => mul_nonneg (by positivity) (pow_nonneg (hg0 j) _)
    obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ y F hF0
    refine (sum_le_sum fun u _ => hf u).trans (hN.trans ?_)
    have hterm : ∀ j ∈ range N, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤ 27 * L * g j ^ 2 := by
      intro j _
      have hj : (0 : ℝ) < 1 + (j : ℝ) := by positivity
      have h1 : (1 + (j : ℝ)) * g j ≤ L := by
        rw [hg]
        change (1 + (j : ℝ)) * (1 + (j : ℝ) / L)⁻¹ ≤ L
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hL0.ne']
        linarith
      have h2 : g j ^ 39 ≤ g j ^ 2 := pow_le_pow_of_le_one (hg0 j) (hg1 j) (by norm_num)
      have e : 27 * (1 + (j : ℝ)) ^ 2 * F j = 27 * (((1 + (j : ℝ)) * g j) * g j ^ 39) := by
        rw [hF]
        field_simp
      rw [e, mul_assoc 27 L]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg (hg0 j) _) hL0.le) (by norm_num : (0 : ℝ) ≤ 27)
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le hL2 N) (by positivity)).trans_eq ?_
    ring
  · set F : ℕ → ℝ := fun j => ((1 + (j : ℝ))⁻¹ * g j ^ 40) ^ 2 with hF
    obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ y F fun j => sq_nonneg _
    refine (sum_le_sum fun u _ => pow_le_pow_left₀ (sqProfile_nonneg hC0 hq hh0 u y) (hf u) 2).trans (hN.trans ?_)
    have hterm : ∀ j ∈ range N, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤ 27 * g j ^ 2 := by
      intro j _
      have hj : (0 : ℝ) < 1 + (j : ℝ) := by positivity
      have e : 27 * (1 + (j : ℝ)) ^ 2 * F j = 27 * g j ^ 80 := by
        rw [hF]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hg0 j) (hg1 j) (by norm_num)) (by norm_num)
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le hL2 N) (by norm_num)).trans_eq ?_
    ring

lemma sum_mul_le_of_sq_le (Λ : Finset (Fin 3 → ℤ)) (a b : (Fin 3 → ℤ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∑ u ∈ Λ, a u ^ 2 ≤ M) (hb : ∑ u ∈ Λ, b u ^ 2 ≤ M) : ∑ u ∈ Λ, a u * b u ≤ M := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt Λ a b).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  exact Real.mul_self_sqrt hM

theorem proof : QD.M6FfChClaim.Stmt := by
  intro Cpr hC
  have hC0 : 0 < Cpr := by linarith
  refine ⟨54 * 1600 * Cpr ^ 2, by positivity, ?_⟩
  intro q hq Λ h hh x y
  have hh2 : 1 / 2 ≤ h := by
    refine le_trans ?_ hh
    have h1 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    exact one_div_le_one_div_of_le (by positivity) h1
  have hh0 : 0 < h := by linarith
  have hx := sums_le hC hq hh2 Λ x
  have hy := sums_le hC hq hh2 Λ y
  have hsym : ∀ u, M6.sqProfile Cpr q h x u = M6.sqProfile Cpr q h u x := fun u => by
    unfold M6.sqProfile
    rw [supDist_symm]
  have hpsym : ∀ u, profile Cpr q h x u = profile Cpr q h u x := fun u => by
    unfold profile
    rw [supDist_symm]
  constructor
  · simp only [hsym]
    refine (sum_mul_le_of_sq_le Λ _ _ (by positivity) hx.2 hy.2).trans ?_
    have h1 : Cpr ≤ Cpr ^ 2 := by nlinarith
    have h2 : Cpr * h ≤ Cpr ^ 2 * h := mul_le_mul_of_nonneg_right h1 hh0.le
    have h3 : 0 ≤ Cpr ^ 2 * h := mul_nonneg (sq_nonneg _) hh0.le
    linarith
  · simp only [hpsym]
    have hsq : ∀ z u, profile Cpr q h u z ^ 2 = M6.sqProfile Cpr q h u z := fun z u => by
      rw [sq, QD.Lib.Profile.profile_mul_self hC0 hq hh0]
    refine (sum_mul_le_of_sq_le Λ _ _ (M := 54 * (40 * Cpr * h) ^ 2) (by positivity) ?_ ?_).trans_eq (by ring)
    · simp only [hsq]
      exact hx.1
    · simp only [hsq]
      exact hy.1

end QD.M6FfChClaim
