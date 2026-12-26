module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M9.Replacement
public import QD.Proofs.M9Change.Sums
public import QD.Lib.CubeDist
public import QD.Lib.ProfileBounds
public import QD.Lib.Walk

/-!
# Lemma 14.19: the profile and the tails after the change

The middle profile with the shell bound `∑_y p_J(x,y) ≤ CJ^{5/2}`; "Keep
`⌈(N+4)B³/6⌉` terms … Replacing the factors by their truncations at the old radius gives the asserted tails because this fixed
multiple of the old radius fits inside the new one." Here `a_{xy} = ‖G_{xy}‖`, `b_{xy} = ‖G₀_{xy}‖`, `υ = ‖Υ‖`.
-/

public section

open Finset

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma profile_pos {Cpr q J : ℝ} (hC : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) (x y : Fin 3 → ℤ) : 0 < profile Cpr q J x y := by
  unfold profile
  refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos ?_ _)
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hC hq) hJ))

lemma profile_comm (Cpr q J : ℝ) (x y : Fin 3 → ℤ) : profile Cpr q J x y = profile Cpr q J y x := by
  unfold profile
  rw [QD.Lib.SupDist.supDist_comm x y]

/-- **The middle profile persists** with twice the constant. -/
lemma profile_persist {Cpr q J R Cpp υ : ℝ} (hC : 0 ≤ Cpr) (hq : 8 ≤ q) (hJ : 0 ≤ J) (hr : 2 ≤ Cpr * q * J) (hR : 0 ≤ R)
    (hprod : ∀ x u y : Fin 3 → ℤ, profile Cpr q J x u * profile Cpr q J u y ≤
      Cpp * profile Cpr q J x y * (profile Cpr q J x u + profile Cpr q J u y))
    {a b : Λ → Λ → ℝ} (ha : ∀ x y, 0 ≤ a x y) (hυ : 0 ≤ υ) (hb : ∀ x y, b x y ≤ R * profile Cpr q J x.1 y.1)
    (hrec : ∀ x y, a x y ≤ b x y + ∑ u, a x u * υ * b u y)
    (hsmall : υ * R * (|Cpp| * (2 * (54 * (Cpr * q * J) ^ (5 / 2 : ℝ)))) ≤ 1 / 2) (x y : Λ) :
    a x y ≤ 2 * R * profile Cpr q J x.1 y.1 := by
  have hq0 : 0 ≤ q := by linarith
  refine le_of_recursion_profile (p := fun x y : Λ => profile Cpr q J x.1 y.1)
    (fun x y => profile_pos hC hq0 hJ _ _) (fun x y => ?_) ha hυ hR hb hrec hsmall x y
  have h1 : ∀ u : Λ, profile Cpr q J x.1 u.1 * profile Cpr q J u.1 y.1 ≤
      |Cpp| * profile Cpr q J x.1 y.1 * (profile Cpr q J x.1 u.1 + profile Cpr q J y.1 u.1) := by
    intro u
    refine (hprod x.1 u.1 y.1).trans ?_
    rw [profile_comm Cpr q J u.1 y.1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ?_) ?_
    · exact (profile_pos hC hq0 hJ _ _).le
    · exact add_nonneg (profile_pos hC hq0 hJ _ _).le (profile_pos hC hq0 hJ _ _).le
  refine (sum_le_sum fun u _ => h1 u).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have hx := sum_profile_le hq hr Λ x.1
  have hy := sum_profile_le hq hr Λ y.1
  refine (mul_le_mul_of_nonneg_left (add_le_add hx hy)
    (mul_nonneg (abs_nonneg _) (profile_pos hC hq0 hJ _ _).le)).trans_eq ?_
  ring

/-- The number of terms `k ≥ (N+4)B³/6` makes the remainder negligible. -/
lemma tail_numbers {n J N B q β : ℝ} {k : ℕ} (hJ : 16 ≤ J) (hJn : J ≤ n) (hn : n ≤ J ^ (B ^ 3)) (hN : 0 ≤ N)
    (hB : 1 ≤ B) (hq0 : 0 ≤ q) (hq : q ≤ J ^ (-6 : ℝ)) (hβ0 : 0 ≤ β) (hβ : β ≤ J ^ (3 : ℝ))
    (hk : (N + 4) * B ^ 3 / 6 ≤ k) : 4 * n ^ (-(N + 1)) + q ^ k * (2 * β) ≤ n ^ (-N) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hn0 : 0 < n := hJ0.trans_le hJn
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB
  have hnN : 0 < n ^ (-N) := Real.rpow_pos_of_pos hn0 _
  have h1 : n ^ (-(N + 1)) = n ^ (-N) * n⁻¹ := by
    rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one]
  have h2 : n⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hJ.trans hJn)
  have h3 : q ^ k ≤ J ^ (-((N + 4) * B ^ 3)) := by
    refine (pow_le_pow_left₀ hq0 hq k).trans ?_
    rw [← Real.rpow_mul_natCast hJ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
    linarith
  have h4 : J ^ (-((N + 4) * B ^ 3)) * J ^ (3 : ℝ) ≤ n ^ (-N) * J⁻¹ := by
    have h5 : J ^ (-(N * B ^ 3)) ≤ n ^ (-N) := by
      have := Real.rpow_le_rpow_of_nonpos hn0 hn (neg_nonpos.2 hN)
      rwa [← Real.rpow_mul hJ0.le, mul_neg, mul_comm] at this
    have h6 : J ^ (-((N + 4) * B ^ 3)) * J ^ (3 : ℝ) ≤ J ^ (-(N * B ^ 3)) * J⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
      refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
      nlinarith
    exact h6.trans (mul_le_mul_of_nonneg_right h5 (inv_nonneg.2 hJ0.le))
  have h7 : J⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hJ
  have h8 : q ^ k * β ≤ n ^ (-N) * (1 / 16) :=
    (mul_le_mul h3 hβ hβ0 (Real.rpow_nonneg hJ0.le _)).trans (h4.trans (mul_le_mul_of_nonneg_left h7 hnN.le))
  have h9 := mul_le_mul_of_nonneg_left h2 hnN.le
  rw [h1]
  linarith

/-- **Both absolute block sums beyond the larger radius** are at most `n^{-N}` (proof of Lemma
14.19). -/
lemma tails_persist {Cpr q J B R V υ r₁ r₂ N : ℝ} {n n' k : ℕ} {Λ : Finset (Fin 3 → ℤ)}
    (hcube : IsCubeOfSide Λ n') (hn' : n' ≤ n) (hn : (n : ℝ) ≤ J ^ (B ^ 3)) (hB : 1 ≤ B) (hJ : 16 ≤ J) (hC : 0 ≤ Cpr)
    (hq : 8 ≤ q) (hr : 2 ≤ Cpr * q * J) (hR : 0 ≤ R) (hV : V = 54 * (Cpr * q) ^ (5 / 2 : ℝ)) (hN : 0 ≤ N)
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a : Λ → Λ → ℝ} (ha : ∀ x y, 0 ≤ a x y) (hυ : 0 ≤ υ)
    (hb : ∀ x y, ‖block G₀ x y‖ ≤ R * profile Cpr q J x.1 y.1)
    (hrec₁ : ∀ x y, a x y ≤ ‖block G₀ x y‖ + ∑ u, a x u * υ * ‖block G₀ u y‖)
    (hrec₂ : ∀ x y, a y x ≤ ‖block G₀ y x‖ + ∑ u, a u x * υ * ‖block G₀ y u‖)
    (hratio : υ * (R * V * J ^ (5 / 2 : ℝ)) ≤ J ^ (-6 : ℝ)) (hrow : R * V * J ^ (5 / 2 : ℝ) ≤ J ^ (3 : ℝ))
    (hr₁ : 0 ≤ r₁) (hr₂ : J ≤ r₂) (hkr : (k : ℝ) * r₁ ≤ r₂) (hk : (N + 4) * B ^ 3 / 6 ≤ k)
    (htail : BlockTailsAtMost r₁ ((n : ℝ) ^ (-(N + 1))) G₀) :
    (∀ x : Λ, ∑ y with r₂ < (supDist x.1 y.1 : ℝ), a x y ≤ (n : ℝ) ^ (-N)) ∧
      ∀ y : Λ, ∑ x with r₂ < (supDist x.1 y.1 : ℝ), a x y ≤ (n : ℝ) ^ (-N) := by
  have ht : 0 ≤ (n : ℝ) ^ (-N) := Real.rpow_nonneg n.cast_nonneg _
  by_cases hfar : ∃ x y : Λ, r₂ < (supDist x.1 y.1 : ℝ)
  swap
  · push Not at hfar
    constructor
    · intro x
      rw [filter_eq_empty_iff.2 fun y _ => not_lt.2 (hfar x y), sum_empty]
      exact ht
    · intro y
      rw [filter_eq_empty_iff.2 fun x _ => not_lt.2 (hfar x y), sum_empty]
      exact ht
  obtain ⟨x₁, y₁, hxy⟩ := hfar
  have hJ0 : 0 < J := by linarith
  have hJn : J ≤ (n : ℝ) := by
    have h1 := QD.Lib.CubeDist.supDist_le_of_cube hcube x₁ y₁
    have h2 : (n' : ℝ) ≤ n := by exact_mod_cast hn'
    linarith
  set β : ℝ := R * V * J ^ (5 / 2 : ℝ) with hβ
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hC (by linarith)) _)
  have hβ0 : 0 ≤ β := mul_nonneg (mul_nonneg hR hV0) (Real.rpow_nonneg hJ0.le _)
  have hq6 : J ^ (-6 : ℝ) ≤ 1 / 2 := by
    have h1 : J ^ (-6 : ℝ) ≤ J ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hsum : ∀ x : Λ, ∑ y : Λ, profile Cpr q J x.1 y.1 ≤ 54 * (Cpr * q * J) ^ (5 / 2 : ℝ) :=
    fun x => sum_profile_le hq hr Λ x.1
  have hβsum : ∀ x : Λ, R * ∑ y : Λ, profile Cpr q J x.1 y.1 ≤ β := by
    intro x
    refine (mul_le_mul_of_nonneg_left (hsum x) hR).trans_eq ?_
    rw [hβ, hV, Real.mul_rpow (mul_nonneg hC (by linarith)) hJ0.le]
    ring
  have hrow₁ : ∀ x : Λ, ∑ y, ‖block G₀ x y‖ ≤ β := by
    intro x
    refine (sum_le_sum fun y _ => hb x y).trans ?_
    rw [← mul_sum]
    exact hβsum x
  have hcol₁ : ∀ y : Λ, ∑ x, ‖block G₀ x y‖ ≤ β := by
    intro y
    refine (sum_le_sum fun x _ => hb x y).trans ?_
    rw [← mul_sum]
    refine le_trans (le_of_eq ?_) (hβsum y)
    exact congrArg _ (sum_congr rfl fun x _ => profile_comm _ _ _ _ _)
  have htri : ∀ x u y : Λ, (supDist x.1 y.1 : ℝ) ≤ (supDist x.1 u.1 : ℝ) + (supDist u.1 y.1 : ℝ) := by
    intro x u y
    exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 u.1 y.1
  have htrow : ∀ x : Λ, ∑ y with r₁ < (supDist x.1 y.1 : ℝ), ‖block G₀ x y‖ ≤ (n : ℝ) ^ (-(N + 1)) := by
    intro x
    refine le_trans ?_ htail.1
    exact le_ciSup (f := fun x : Λ => ∑ y ∈ univ.filter (fun y : Λ => r₁ < (supDist x.1 y.1 : ℝ)),
      matOpNorm (block G₀ x y)) (Set.finite_range _).bddAbove x
  have htcol : ∀ y : Λ, ∑ x with r₁ < (supDist y.1 x.1 : ℝ), ‖block G₀ x y‖ ≤ (n : ℝ) ^ (-(N + 1)) := by
    intro y
    refine le_trans ?_ htail.2
    have e : (univ.filter fun x : Λ => r₁ < (supDist y.1 x.1 : ℝ)) =
        univ.filter fun x : Λ => r₁ < (supDist x.1 y.1 : ℝ) := by
      refine filter_congr fun x _ => ?_
      rw [QD.Lib.SupDist.supDist_comm y.1 x.1]
    rw [e]
    exact le_ciSup (f := fun y : Λ => ∑ x ∈ univ.filter (fun x : Λ => r₁ < (supDist x.1 y.1 : ℝ)),
      matOpNorm (block G₀ x y)) (Set.finite_range _).bddAbove y
  have hnum := tail_numbers (q := υ * β) (β := β) (k := k) hJ hJn hn hN hB (mul_nonneg hυ hβ0) hratio hβ0 hrow hk
  have main : ∀ (a' b' : Λ → Λ → ℝ), (∀ x y, 0 ≤ a' x y) → (∀ x y, 0 ≤ b' x y) → (∀ x, ∑ y, b' x y ≤ β) →
      (∀ x, ∑ y with r₁ < (supDist x.1 y.1 : ℝ), b' x y ≤ (n : ℝ) ^ (-(N + 1))) →
      (∀ x y, a' x y ≤ b' x y + ∑ u, a' x u * υ * b' u y) →
      ∀ x : Λ, ∑ y with r₂ < (supDist x.1 y.1 : ℝ), a' x y ≤ (n : ℝ) ^ (-N) := by
    intro a' b' ha' hb' h1 h2 h3 x
    have h := tail_of_recursion (d := fun x y : Λ => (supDist x.1 y.1 : ℝ)) htri ha' hb' hυ hβ0
      (Real.rpow_nonneg n.cast_nonneg _) hr₁ h1 h2 h3 (hratio.trans hq6) k x
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => ha' x y) (h.trans hnum)
    exact mem_filter.2 ⟨mem_univ _, hkr.trans_lt (mem_filter.1 hy).2⟩
  refine ⟨main a (fun x y => ‖block G₀ x y‖) ha (fun _ _ => norm_nonneg _) hrow₁ htrow hrec₁, fun y => ?_⟩
  have h := main (fun x y => a y x) (fun x y => ‖block G₀ y x‖) (fun x y => ha y x) (fun _ _ => norm_nonneg _)
    hcol₁ htcol hrec₂ y
  refine le_trans (le_of_eq (sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl)) h
  rw [QD.Lib.SupDist.supDist_comm x.1 y.1]

end QD.M9Change
