module

public import QD.Lib.SqProfileSum
public import QD.Lib.Profile
public import QD.Lib.Walk

/-!
# Library: profile facts for removing a correction (proof of Lemma 14.17)

For the profile `p_J` of order `q` and length `L = C_pr q J`: positivity, `p(x,x) = 1`, symmetry, the lower bound
`p(x,y) ≥ (1 + |x-y|)^{-(q+1)/2}` (for `L ≥ 1`), the scaling `p(u,v) ≤ k^{(q+1)/2} p(x,y)` when `|x-y| ≤ k|u-v|`, and the sums
`∑_y p(x,y)² ≤ 54L²` (row sums of `p²`) and `∑_y p(x,y)⁴ ≤ 54L` (columns of `p²` of Euclidean norm `C√J` ).
-/

@[expose] public section

open Finset

namespace QD.Lib.M9RemovalProfile

variable {Λ : Finset (Fin 3 → ℤ)} {Cpr q J : ℝ}

/-- The profile is positive. -/
lemma profile_pos (hL : 0 < Cpr * q * J) (x y : Fin 3 → ℤ) : 0 < profile Cpr q J x y := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg hd hL.le)) _)

/-- The profile is one on the diagonal. -/
lemma profile_self (x : Fin 3 → ℤ) : profile Cpr q J x x = 1 := by
  simp [profile, QD.Lib.Walk.supDist_self]

/-- The profile is symmetric. -/
lemma profile_symm (x y : Fin 3 → ℤ) : profile Cpr q J x y = profile Cpr q J y x := by
  rw [profile, profile, QD.Lib.SupDist.supDist_comm]

/-- `p(x,y) ≥ (1 + |x-y|)^{-(q+1)/2}` when `C_pr q J ≥ 1`. -/
lemma rpow_le_profile (hq : 0 ≤ q) (hL : 1 ≤ Cpr * q * J) (x y : Fin 3 → ℤ) :
    (1 + (supDist x y : ℝ)) ^ (-((q + 1) / 2)) ≤ profile Cpr q J x y := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have h1 : 0 < 1 + (supDist x y : ℝ) := by linarith
  have h2 : 0 < 1 + (supDist x y : ℝ) / (Cpr * q * J) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (by linarith))
  have h3 : 1 + (supDist x y : ℝ) / (Cpr * q * J) ≤ 1 + (supDist x y : ℝ) := by
    have := div_le_self hd hL
    linarith
  have e : -((q + 1) / 2) = -(1 / 2 : ℝ) + -(q / 2) := by ring
  rw [e, Real.rpow_add h1, profile]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 h3 (by linarith))
    (Real.rpow_nonneg h1.le _)

/-- `a^{-r} ≤ k^r b^{-r}` when `b ≤ k a`. -/
lemma rpow_neg_le_of_le_mul {a b k r : ℝ} (hb : 0 < b) (hk : 0 < k) (hr : 0 ≤ r) (h : b ≤ k * a) :
    a ^ (-r) ≤ k ^ r * b ^ (-r) := by
  have hba : b / k ≤ a := by rwa [div_le_iff₀ hk, mul_comm]
  have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hb hk) hba (neg_nonpos.2 hr)
  rw [Real.div_rpow hb.le hk.le, Real.rpow_neg hk.le, div_inv_eq_mul, mul_comm] at h1
  exact h1

/-- The scaling of the profile: `|x-y| ≤ k|u-v|` with `k ≥ 1` gives `p(u,v) ≤ k^{(q+1)/2} p(x,y)`. -/
lemma profile_le_scale {k : ℝ} (hk : 1 ≤ k) (hq : 0 ≤ q) (hL : 0 < Cpr * q * J) {x y u v : Fin 3 → ℤ}
    (h : (supDist x y : ℝ) ≤ k * supDist u v) : profile Cpr q J u v ≤ k ^ ((q + 1) / 2) * profile Cpr q J x y := by
  set d : ℝ := ((supDist x y : ℕ) : ℝ)
  set e : ℝ := ((supDist u v : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have he : 0 ≤ e := Nat.cast_nonneg _
  have hk0 : 0 < k := one_pos.trans_le hk
  have h1 : 1 + d ≤ k * (1 + e) := by nlinarith
  have h2 : 1 + d / (Cpr * q * J) ≤ k * (1 + e / (Cpr * q * J)) := by
    rw [mul_add, mul_one, mul_div_assoc']
    have : d / (Cpr * q * J) ≤ k * e / (Cpr * q * J) := div_le_div_of_nonneg_right h hL.le
    linarith
  have hp1 := rpow_neg_le_of_le_mul (by linarith) hk0 (by norm_num : (0 : ℝ) ≤ 1 / 2) h1
  have hp2 := rpow_neg_le_of_le_mul (add_pos_of_pos_of_nonneg one_pos (div_nonneg hd hL.le)) hk0
    (by linarith : (0 : ℝ) ≤ q / 2) h2
  have e2 : k ^ ((q + 1) / 2) = k ^ (1 / 2 : ℝ) * k ^ (q / 2) := by
    rw [← Real.rpow_add hk0]
    ring_nf
  rw [profile, profile, e2]
  calc (1 + e) ^ (-(1 / 2 : ℝ)) * (1 + e / (Cpr * q * J)) ^ (-(q / 2))
      ≤ (k ^ (1 / 2 : ℝ) * (1 + d) ^ (-(1 / 2 : ℝ))) * (k ^ (q / 2) * (1 + d / (Cpr * q * J)) ^ (-(q / 2))) :=
        mul_le_mul hp1 hp2 (Real.rpow_nonneg (add_pos_of_pos_of_nonneg one_pos (div_nonneg he hL.le)).le _)
          (mul_nonneg (Real.rpow_nonneg hk0.le _) (Real.rpow_nonneg (by linarith) _))
    _ = k ^ (1 / 2 : ℝ) * k ^ (q / 2) * ((1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / (Cpr * q * J)) ^ (-(q / 2))) := by
        ring

/-- The row sums of `p²`: `∑_y p(x,y)² ≤ 54 (C_pr q J)²`. -/
lemma sum_profile_sq_le (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J) (x : Fin 3 → ℤ) :
    ∑ y : Λ, profile Cpr q J x y.1 ^ 2 ≤ 54 * (Cpr * q * J) ^ 2 := by
  have h : ∀ y : Λ, profile Cpr q J x y.1 ^ 2 = M6.sqProfile Cpr q J x y.1 := fun y => by
    rw [sq, QD.Lib.Profile.profile_mul_self hC hq hJ]
  simp_rw [h]
  exact QD.Lib.SqProfileSum.sum_sqProfile_le hL (by linarith) x

/-- One shell of the sum of `p⁴`. -/
lemma shell_four_le {L q : ℝ} (hL : 1 ≤ L) (hq : 1 ≤ q) (j : ℕ) :
    27 * (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q)) ^ 2 ≤ 27 * L ^ 2 * ((L + j) ^ 2)⁻¹ := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + (j : ℝ) / L := le_add_of_nonneg_right (div_nonneg hj hL0.le)
  have h2 : (1 + (j : ℝ) / L) ^ (-q) ≤ (1 + (j : ℝ) / L)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h0 : 0 ≤ (1 + (j : ℝ) / L) ^ (-q) := Real.rpow_nonneg (by linarith) _
  have e1 : (1 + (j : ℝ) / L)⁻¹ = L * (L + j)⁻¹ := by field_simp
  have e2 : 27 * (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q)) ^ 2 =
      27 * ((1 + (j : ℝ) / L) ^ (-q)) ^ 2 := by
    field_simp
  rw [e2]
  calc 27 * ((1 + (j : ℝ) / L) ^ (-q)) ^ 2 ≤ 27 * ((1 + (j : ℝ) / L)⁻¹) ^ 2 := by gcongr
    _ = 27 * L ^ 2 * ((L + j) ^ 2)⁻¹ := by rw [e1, mul_pow, inv_pow]; ring

/-- `∑_y p(x,y)⁴ ≤ 54 C_pr q J`: the columns of the matrix `p²` have Euclidean norm at most `C√J` (proof of Lemma
14.17). -/
lemma sum_profile_four_le (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J) (x : Fin 3 → ℤ) :
    ∑ y : Λ, profile Cpr q J x y.1 ^ 4 ≤ 54 * (Cpr * q * J) := by
  set L := Cpr * q * J with hLdef
  have hL0 : 0 < L := one_pos.trans_le hL
  let F : ℕ → ℝ := fun j => ((1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q)) ^ 2
  have hF : ∀ j, 0 ≤ F j := fun j => sq_nonneg _
  have e : ∑ y : Λ, profile Cpr q J x y.1 ^ 4 = ∑ w ∈ Λ, F (supDist w x) := by
    rw [← sum_coe_sort Λ fun w => F (supDist w x)]
    refine sum_congr rfl fun y _ => ?_
    have h4 : profile Cpr q J x y.1 ^ 4 = (profile Cpr q J x y.1 * profile Cpr q J x y.1) ^ 2 := by ring
    rw [h4, QD.Lib.Profile.profile_mul_self hC hq hJ, M6.sqProfile, QD.Lib.SupDist.supDist_comm x y.1, ← hLdef]
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ x F hF
  rw [e]
  refine hN.trans ((sum_le_sum fun j _ => shell_four_le hL (by linarith) j).trans ?_)
  rw [← mul_sum]
  have h1 : ∑ j ∈ range N, ((L + j) ^ 2)⁻¹ ≤ 2 / L :=
    (QD.Lib.SqProfileSum.sum_inv_sq_shift_le hL N).trans (sub_le_self _ (by positivity))
  calc 27 * L ^ 2 * ∑ j ∈ range N, ((L + j) ^ 2)⁻¹ ≤ 27 * L ^ 2 * (2 / L) := by gcongr
    _ = 54 * L := by field_simp; ring

/-- Cauchy-Schwarz against a row of the profile: `(∑_u p(x,u) a_u)² ≤ 54 (C_pr q J)² ∑_u a_u²`. -/
lemma sum_profile_mul_sq_le (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J) (x : Fin 3 → ℤ)
    (a : Λ → ℝ) : (∑ u : Λ, profile Cpr q J x u.1 * a u) ^ 2 ≤ 54 * (Cpr * q * J) ^ 2 * ∑ u : Λ, a u ^ 2 :=
  (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (sum_profile_sq_le hC hq hJ hL x) (sum_nonneg fun _ _ => sq_nonneg _))

end QD.Lib.M9RemovalProfile
