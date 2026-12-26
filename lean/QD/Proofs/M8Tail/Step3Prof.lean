module

public import QD.Lib.Shells
public import QD.Lib.NoiseCore
public import QD.Defs.Setting.Inputs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The profile of the initial data in Step 3 of Lemma 13.9

"The profile gives a Euclidean row norm of `X_{s₀}/h(s₀)²` at most `C_{q_in}R²h(s₀)^{-3/2}` by summing its square. Its row mass
outside `r'/2` is at most `C_{q_in}R²(1 + r'/ℓ_in)^{2-q_in}` by summing the profile squared."

With `p = p_J` of order `q` (`QD.profile`, `K = C_pr q J`):
* `twoRes_entry_le`: `‖G_{xy}‖ ≤ Rp(x, y)` gives `|𝒳(G, G^*)_{xy}| ≤ (Rp(x, y))²` (Hilbert–Schmidt);
* `sum_profile_four_le`: `∑_x p(x, y)⁴ ≤ 2(1 + K)·27` over any finite set of sites (shells of `ℤ³`, `QD.Lib.Shells`, and the
  telescoping sum `sum_range_inv_sq_le`: `∑_{j ≤ N} (1 + j/K)^{-2} ≤ 1 + K`);
* `profile_sq_far_le`: `p(x, y)² ≤ (1 + r/K)^{-q}` for `|x - y|_∞ > r` (the far part is summed with the number of sites).
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

/-- `|𝒳(G, G^*)_{xy}| ≤ c²` from `‖G_{xy}‖ ≤ c`. -/
lemma twoRes_entry_le {σ : Type*} {M : ℕ} (hM : 1 ≤ M) (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) {c : ℝ}
    (h : matOpNorm (block G x y) ≤ c) : ‖twoRes G Gᴴ x y‖ ≤ c ^ 2 := by
  have h1 := QD.Lib.Resolvent.norm_twoRes_le G Gᴴ x y
  rw [QD.Lib.NoiseCore.blockSq_conjTranspose, Real.mul_self_sqrt (QD.Lib.Resolvent.blockSq_nonneg G x y)] at h1
  exact h1.trans (QD.Lib.NoiseCore.blockSq_le_sq G x y hM h)

lemma inv_one_add_sq {K : ℝ} (hK : 0 < K) (x : ℝ) (hx : 0 ≤ x) : ((1 + x / K) ^ 2)⁻¹ = K ^ 2 / (K + x) ^ 2 := by
  have : 0 < K + x := by linarith
  field_simp

/-- The telescoping bound `∑_{j ≤ N} (1 + j/K)^{-2} ≤ 1 + K - K²/(K + N)` for `K ≥ 1`. -/
lemma sum_range_inv_sq_le {K : ℝ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ((1 + (j : ℝ) / K) ^ 2)⁻¹ ≤ 1 + K - K ^ 2 / (K + N) := by
  have hK0 : 0 < K := by linarith
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_div, add_zero, one_pow, inv_one]
    rw [sq, mul_div_assoc, div_self hK0.ne', mul_one]
    linarith
  | succ N ih =>
    rw [Finset.sum_range_succ, inv_one_add_sq hK0 _ (Nat.cast_nonneg _)]
    have ha : 1 ≤ K + N := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    push_cast
    have e : K ^ 2 / (K + N) - K ^ 2 / (K + (N + 1)) = K ^ 2 / ((K + N) * (K + (N + 1))) := by
      field_simp
      ring
    have h2 : K ^ 2 / (K + (N + 1)) ^ 2 ≤ K ^ 2 / ((K + N) * (K + (N + 1))) :=
      div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) (by nlinarith)
    linarith

/-- `p⁴ ≤ (1 + d)^{-2}(1 + d/K)^{-2}` for `q ≥ 1`. -/
lemma profile_four_le {Cpr q J : ℝ} (hK : 0 < Cpr * q * J) (hq : 1 ≤ q) (x y : Fin 3 → ℤ) :
    profile Cpr q J x y ^ 4 ≤
      ((1 + (supDist x y : ℝ)) ^ 2)⁻¹ * ((1 + (supDist x y : ℝ) / (Cpr * q * J)) ^ 2)⁻¹ := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have hb1 : 0 < 1 + (supDist x y : ℝ) := by linarith
  have hb2 : 1 ≤ 1 + (supDist x y : ℝ) / (Cpr * q * J) := by
    have : 0 ≤ (supDist x y : ℝ) / (Cpr * q * J) := div_nonneg hd hK.le
    linarith
  unfold profile
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ (-(q / 2))), ← Real.rpow_mul hb1.le,
    ← Real.rpow_mul (by linarith)]
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (by linarith) _) (by positivity)
  · rw [← Real.rpow_two, ← Real.rpow_neg hb1.le]
    norm_num
  · rw [← Real.rpow_two, ← Real.rpow_neg (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hb2 ?_
    push_cast
    linarith

/-- **The Euclidean sum of the profile**: `∑_{x ∈ T} p(x, y)⁴ ≤ 54K` for `K = C_pr q J ≥ 1`, `q ≥ 1`. -/
lemma sum_profile_four_le {Cpr q J : ℝ} (hK : 1 ≤ Cpr * q * J) (hq : 1 ≤ q) (T : Finset (Fin 3 → ℤ))
    (y : Fin 3 → ℤ) : ∑ x ∈ T, profile Cpr q J x y ^ 4 ≤ 54 * (Cpr * q * J) := by
  set K := Cpr * q * J with hKd
  have hK0 : 0 < K := by linarith
  set F : ℕ → ℝ := fun j => ((1 + (j : ℝ)) ^ 2)⁻¹ * ((1 + (j : ℝ) / K) ^ 2)⁻¹ with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => by positivity
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le T y F hF0
  have h1 : ∑ x ∈ T, profile Cpr q J x y ^ 4 ≤ ∑ x ∈ T, F (supDist x y) :=
    Finset.sum_le_sum fun x _ => profile_four_le hK0 hq x y
  have h2 : ∑ j ∈ Finset.range N, 27 * (1 + (j : ℝ)) ^ 2 * F j =
      27 * ∑ j ∈ Finset.range N, ((1 + (j : ℝ) / K) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (1 + (j : ℝ)) ^ 2 ≠ 0 := by positivity
    simp only [hF]
    field_simp
  have h3 : ∑ j ∈ Finset.range N, ((1 + (j : ℝ) / K) ^ 2)⁻¹ ≤
      ∑ j ∈ Finset.range (N + 1), ((1 + (j : ℝ) / K) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ N)) fun j _ _ => by positivity
  have h4 := sum_range_inv_sq_le hK N
  have h5 : 0 ≤ K ^ 2 / (K + N) := by positivity
  linarith

/-- The far profile: `p(x, y)² ≤ (1 + r/K)^{-q}` for `|x - y|_∞ > r`. -/
lemma profile_sq_far_le {Cpr q J : ℝ} (hK : 0 < Cpr * q * J) (hq : 0 ≤ q) {x y : Fin 3 → ℤ} {r : ℝ} (hr : 0 ≤ r)
    (h : r < supDist x y) : profile Cpr q J x y ^ 2 ≤ (1 + r / (Cpr * q * J)) ^ (-q) := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have hb : 0 < 1 + r / (Cpr * q * J) := by have := div_nonneg hr hK.le; linarith
  have hb' : 1 + r / (Cpr * q * J) ≤ 1 + (supDist x y : ℝ) / (Cpr * q * J) := by
    have := div_le_div_of_nonneg_right h.le hK.le
    linarith
  unfold profile
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ (-(q / 2))), ← Real.rpow_mul (by linarith),
    ← Real.rpow_mul (by linarith)]
  have h1 : (1 + (supDist x y : ℝ)) ^ (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h2 : (1 + (supDist x y : ℝ) / (Cpr * q * J)) ^ (-(q / 2) * ((2 : ℕ) : ℝ)) ≤ (1 + r / (Cpr * q * J)) ^ (-q) := by
    have e : -(q / 2) * ((2 : ℕ) : ℝ) = -q := by push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hb hb' (by linarith)
  calc _ ≤ 1 * (1 + r / (Cpr * q * J)) ^ (-q) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) zero_le_one
    _ = _ := one_mul _

end QD.M8Tail
