module

public import QD.Defs.Setting.Inputs
public import QD.Lib.Shells
public import QD.Lib.SupDist

/-!
# Lemma 14.19: sums along the resolvent identity

The paper expands `G = ∑_a G(ΥG)^a`; here the same bounds are read off the identity
`G = G₀ + GΥG₀`: the block norms `a` of `G` satisfy `a_{xy} ≤ b_{xy} + ∑_u a_{xu} υ b_{uy}` with the block norms `b` of
`G₀`, which gives the profile bound, the row sums and, iterating `k` times, the tails beyond `k` radii.

The shell bound `∑_y p_J(x,y) ≤ CJ^{5/2}` of the paper is `sum_profile_le`.
-/

public section

open Finset

namespace QD.M9Change

/-- `∑_{j < N} (R + j)^{-2} ≤ (R - 1)^{-1} - (R + N - 1)^{-1}`. -/
lemma sum_inv_sq_shift_le {R : ℝ} (hR : 1 < R) (N : ℕ) :
    ∑ j ∈ range N, ((R + j) ^ 2)⁻¹ ≤ (R - 1)⁻¹ - (R + N - 1)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have h1 : 0 < R + (N : ℝ) - 1 := by linarith
    have h2 : 0 < R + (N : ℝ) := by linarith
    have step : ((R + N) ^ 2)⁻¹ ≤ (R + N - 1)⁻¹ - (R + N)⁻¹ := by
      rw [inv_sub_inv h1.ne' h2.ne', show R + (N : ℝ) - (R + N - 1) = 1 by ring, one_div]
      refine inv_anti₀ (mul_pos h1 h2) ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) h2.le
    rw [sum_range_succ]
    have e : R + ((N + 1 : ℕ) : ℝ) - 1 = R + N := by
      push_cast
      ring
    rw [e]
    linarith

lemma profile_term_le {R q : ℝ} (hR : 1 ≤ R) (hq : 8 ≤ q) (j : ℕ) :
    27 * (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 + (j : ℝ) / R) ^ (-(q / 2))) ≤
      27 * R ^ (7 / 2 : ℝ) * ((R + j) ^ 2)⁻¹ := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  set u : ℝ := 1 + (j : ℝ) / R with hu
  have hu1 : 1 ≤ u := le_add_of_nonneg_right (div_nonneg hj hR0.le)
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have h1j : (0 : ℝ) < 1 + j := by linarith
  have hRu : R + j = R * u := by
    rw [hu]
    field_simp
  have hle : 1 + (j : ℝ) ≤ R * u := by linarith
  have e1 : (1 + (j : ℝ)) ^ 2 * (1 + (j : ℝ)) ^ (-(1 / 2 : ℝ)) = (1 + (j : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h1j]
    norm_num
  have h2 : (1 + (j : ℝ)) ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) * u ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow hR0.le hu0.le]
    exact Real.rpow_le_rpow h1j.le hle (by norm_num)
  have h3 : u ^ (3 / 2 : ℝ) * u ^ (-(q / 2)) ≤ (u ^ 2)⁻¹ := by
    rw [← Real.rpow_add hu0, ← Real.rpow_natCast, ← Real.rpow_neg hu0.le]
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    push_cast
    linarith
  have e2 : R ^ (7 / 2 : ℝ) * ((R + j) ^ 2)⁻¹ = R ^ (3 / 2 : ℝ) * (u ^ 2)⁻¹ := by
    have h72 : R ^ (7 / 2 : ℝ) = R ^ (3 / 2 : ℝ) * R ^ 2 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR0]
      norm_num
    rw [hRu, mul_pow, mul_inv, h72]
    field_simp
  have key : (1 + (j : ℝ)) ^ (3 / 2 : ℝ) * u ^ (-(q / 2)) ≤ R ^ (3 / 2 : ℝ) * (u ^ 2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu0.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hR0.le _)
  calc 27 * (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ)) ^ (-(1 / 2 : ℝ)) * u ^ (-(q / 2)))
      = 27 * ((1 + (j : ℝ)) ^ (3 / 2 : ℝ) * u ^ (-(q / 2))) := by
        rw [← e1]
        ring
    _ ≤ 27 * (R ^ (3 / 2 : ℝ) * (u ^ 2)⁻¹) := mul_le_mul_of_nonneg_left key (by norm_num)
    _ = 27 * R ^ (7 / 2 : ℝ) * ((R + j) ^ 2)⁻¹ := by rw [mul_assoc, e2]

/-- **The shell bound** (proof of Lemma 14.19, `∑_y p_J(x,y) ≤ CJ^{5/2}`). -/
lemma sum_profile_le {Cpr q J : ℝ} (hq : 8 ≤ q) (hR : 2 ≤ Cpr * q * J) (Λ : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) :
    ∑ y : Λ, profile Cpr q J x y.1 ≤ 54 * (Cpr * q * J) ^ (5 / 2 : ℝ) := by
  set R : ℝ := Cpr * q * J with hRdef
  have hR0 : 0 < R := by linarith
  set F : ℕ → ℝ := fun j => (1 + (j : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 + (j : ℝ) / R) ^ (-(q / 2)) with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg j.cast_nonneg hR0.le)) _)
  have e : ∑ y : Λ, profile Cpr q J x y.1 = ∑ w ∈ Λ, F (supDist w x) := by
    rw [← sum_coe_sort Λ fun w => F (supDist w x)]
    refine sum_congr rfl fun y _ => ?_
    rw [QD.Lib.SupDist.supDist_comm y.1 x]
    rfl
  rw [e]
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ x F hF0
  refine hN.trans ?_
  have h1 : ∑ j ∈ range N, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤ 27 * R ^ (7 / 2 : ℝ) * ∑ j ∈ range N, ((R + j) ^ 2)⁻¹ := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => profile_term_le (by linarith) hq j
  have h2 : ∑ j ∈ range N, ((R + j) ^ 2)⁻¹ ≤ 2 / R := by
    refine (sum_inv_sq_shift_le (by linarith) N).trans ?_
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have h3 : 0 ≤ (R + N - 1)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : (R - 1)⁻¹ ≤ 2 / R := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hR0]
      linarith
    linarith
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (Real.rpow_nonneg hR0.le _))).trans_eq ?_)
  have h72 : R ^ (7 / 2 : ℝ) = R ^ (5 / 2 : ℝ) * R := by
    nth_rewrite 3 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]
    norm_num
  rw [h72]
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- **The profile bound persists** (proof of Lemma 14.19): from `a ≤ b + aυb`, `b ≤ c₀p` and the convolution bound
`∑ pp ≤ Pp`. -/
lemma le_of_recursion_profile {p a b : ι → ι → ℝ} {Pc υ c₀ : ℝ} (hp : ∀ x y, 0 < p x y)
    (hconv : ∀ x y, ∑ u, p x u * p u y ≤ Pc * p x y) (ha : ∀ x y, 0 ≤ a x y) (hυ : 0 ≤ υ) (hc₀ : 0 ≤ c₀)
    (hb : ∀ x y, b x y ≤ c₀ * p x y) (hrec : ∀ x y, a x y ≤ b x y + ∑ u, a x u * υ * b u y)
    (hsmall : υ * c₀ * Pc ≤ 1 / 2) (x y : ι) : a x y ≤ 2 * c₀ * p x y := by
  obtain ⟨w, -, hmax⟩ := exists_max_image (univ : Finset (ι × ι)) (fun w => a w.1 w.2 / p w.1 w.2)
    ⟨(x, y), mem_univ _⟩
  set θ : ℝ := a w.1 w.2 / p w.1 w.2 with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (ha _ _) (hp _ _).le
  have hle : ∀ u v, a u v ≤ θ * p u v := fun u v => by
    have := hmax (u, v) (mem_univ _)
    exact (div_le_iff₀ (hp u v)).1 this
  have hθa : a w.1 w.2 = θ * p w.1 w.2 := by
    rw [hθ, div_mul_cancel₀ _ (hp _ _).ne']
  have hsum : ∑ u, a w.1 u * υ * b u w.2 ≤ θ * (υ * c₀ * Pc) * p w.1 w.2 := by
    have h1 : ∑ u, a w.1 u * υ * b u w.2 ≤ θ * υ * c₀ * ∑ u, p w.1 u * p u w.2 := by
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      refine (mul_le_mul_of_nonneg_left (hb u w.2) (mul_nonneg (ha _ _) hυ)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle w.1 u) hυ)
        (mul_nonneg hc₀ (hp _ _).le)).trans_eq ?_
      ring
    refine h1.trans ((mul_le_mul_of_nonneg_left (hconv w.1 w.2)
      (mul_nonneg (mul_nonneg hθ0 hυ) hc₀)).trans_eq ?_)
    ring
  have hkey : θ * p w.1 w.2 ≤ (c₀ + θ / 2) * p w.1 w.2 := by
    have h1 := hrec w.1 w.2
    have h2 := hb w.1 w.2
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hθ0) (hp w.1 w.2).le
    rw [← hθa]
    linarith
  have hθc : θ ≤ 2 * c₀ := by
    have := le_of_mul_le_mul_right hkey (hp _ _)
    linarith
  exact (hle x y).trans (mul_le_mul_of_nonneg_right hθc (hp x y).le)

/-- The row sums persist. -/
lemma row_sum_of_recursion {a b : ι → ι → ℝ} {υ β : ℝ} (ha : ∀ x y, 0 ≤ a x y) (hυ : 0 ≤ υ)
    (hrow : ∀ x, ∑ y, b x y ≤ β) (hrec : ∀ x y, a x y ≤ b x y + ∑ u, a x u * υ * b u y) (hq : υ * β ≤ 1 / 2)
    (x : ι) : ∑ y, a x y ≤ 2 * β := by
  have h1 : ∑ y, a x y ≤ β + (∑ u, a x u) * (υ * β) := by
    refine (sum_le_sum fun y _ => hrec x y).trans ?_
    rw [sum_add_distrib, sum_comm]
    refine add_le_add (hrow x) ?_
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrow u) hυ) (ha _ _)
  have h2 := mul_le_mul_of_nonneg_left hq (sum_nonneg fun u (_ : u ∈ univ) => ha x u)
  linarith

/-- **The tails beyond `k` radii** (proof of Lemma 14.19, "this fixed multiple of the old radius fits inside the
new one"). -/
lemma tail_of_recursion {a b d : ι → ι → ℝ} {υ β ε r : ℝ} (htri : ∀ x u y, d x y ≤ d x u + d u y)
    (ha : ∀ x y, 0 ≤ a x y) (hb : ∀ x y, 0 ≤ b x y) (hυ : 0 ≤ υ) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hrow : ∀ x, ∑ y, b x y ≤ β) (htail : ∀ x, ∑ y with r < d x y, b x y ≤ ε)
    (hrec : ∀ x y, a x y ≤ b x y + ∑ u, a x u * υ * b u y) (hq : υ * β ≤ 1 / 2) (k : ℕ) (x : ι) :
    ∑ y with (k : ℝ) * r < d x y, a x y ≤ 4 * ε + (υ * β) ^ k * (2 * β) := by
  classical
  have hA := row_sum_of_recursion ha hυ hrow hrec hq
  have hq0 : 0 ≤ υ * β := mul_nonneg hυ hβ
  induction k generalizing x with
  | zero =>
    have h1 : ∑ y with ((0 : ℕ) : ℝ) * r < d x y, a x y ≤ ∑ y, a x y :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => ha x y
    have h2 := hA x
    rw [pow_zero, one_mul]
    linarith
  | succ k ih =>
    set F := univ.filter fun y => ((k + 1 : ℕ) : ℝ) * r < d x y with hF
    have hkr : ((k + 1 : ℕ) : ℝ) * r = (k : ℝ) * r + r := by
      push_cast
      ring
    have hk0 : 0 ≤ (k : ℝ) * r := mul_nonneg k.cast_nonneg hr
    have hsub : ∀ y ∈ F, r < d x y := fun y hy => by
      have := (mem_filter.1 hy).2
      linarith
    have hbF : ∑ y ∈ F, b x y ≤ ε := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hb x y) (htail x)
      exact mem_filter.2 ⟨mem_univ _, hsub y hy⟩
    have hinner : ∀ u, ∑ y ∈ F, b u y ≤ ε + if (k : ℝ) * r < d x u then β else 0 := by
      intro u
      split_ifs with h
      · have := (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun y _ _ => hb u y).trans (hrow u)
        linarith
      · rw [add_zero]
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hb u y) (htail u)
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have h1 := (mem_filter.1 hy).2
        have h2 := htri x u y
        linarith [not_lt.1 h]
    have h1 : ∑ y ∈ F, a x y ≤ ε + ∑ u, a x u * υ * (ε + if (k : ℝ) * r < d x u then β else 0) := by
      refine (sum_le_sum fun y _ => hrec x y).trans ?_
      rw [sum_add_distrib, sum_comm]
      refine add_le_add hbF (sum_le_sum fun u _ => ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hinner u) (mul_nonneg (ha _ _) hυ)
    have h2 : ∑ u, a x u * υ * (ε + if (k : ℝ) * r < d x u then β else 0) =
        (∑ u, a x u) * (υ * ε) + υ * β * ∑ u with (k : ℝ) * r < d x u, a x u := by
      rw [sum_mul, mul_sum, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    have h3 : (∑ u, a x u) * (υ * ε) ≤ 2 * β * (υ * ε) := mul_le_mul_of_nonneg_right (hA x) (mul_nonneg hυ hε)
    have h4 := mul_le_mul_of_nonneg_left (ih x) hq0
    have h5 : υ * β * ε ≤ 1 / 2 * ε := mul_le_mul_of_nonneg_right hq hε
    rw [pow_succ']
    nlinarith

end QD.M9Change
