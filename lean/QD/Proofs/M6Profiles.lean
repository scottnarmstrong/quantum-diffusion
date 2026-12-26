module

public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6FfChClaim
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.Shells
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sums and convolutions of profiles (Lemma 10.4)
-/

public section

open Finset

namespace QD.M6Profiles

/-- The radial weight `(1 + r)^(-α) (1 + r/R)^(-β)`. -/
private noncomputable def wt (α β R r : ℝ) : ℝ := (1 + r) ^ (-α) * (1 + r / R) ^ (-β)

private lemma wt_nonneg {α β R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) : 0 ≤ wt α β R r := by
  have : 0 ≤ r / R := div_nonneg hr hR.le
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

private lemma sum_inv_sq_le {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ r ∈ range N, ((R + r) ^ 2)⁻¹ ≤ 2 / R := by
  have key : ∀ r : ℕ, ((R + r) ^ 2)⁻¹
      ≤ (R + r - 1 / 2)⁻¹ - (R + ((r + 1 : ℕ) : ℝ) - 1 / 2)⁻¹ := by
    intro r
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h1 : 0 < R + r - 1 / 2 := by linarith
    have h2 : 0 < R + r + 1 / 2 := by linarith
    have e : (R + ((r + 1 : ℕ) : ℝ) - 1 / 2) = R + r + 1 / 2 := by
      push_cast
      ring
    rw [e, inv_sub_inv h1.ne' h2.ne']
    have e2 : R + r + 1 / 2 - (R + r - 1 / 2) = 1 := by ring
    rw [e2, one_div]
    refine inv_anti₀ (mul_pos h1 h2) ?_
    nlinarith only []
  refine (sum_le_sum fun r _ => key r).trans ?_
  rw [sum_range_sub' (fun r : ℕ => (R + r - 1 / 2)⁻¹)]
  have h0 : 0 < R + (N : ℝ) - 1 / 2 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h3 : (R + ((0 : ℕ) : ℝ) - 1 / 2)⁻¹ ≤ 2 / R := by
    rw [Nat.cast_zero, add_zero, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have := inv_pos.2 h0
  linarith

private lemma sum_radial_le {α β R : ℝ} (hα : α ≤ 2) (hβ : 4 - α ≤ β) (hR : 1 ≤ R) (N : ℕ) :
    ∑ r ∈ range N, (1 + (r : ℝ)) ^ 2 * wt α β R r ≤ 2 * R ^ (3 - α) := by
  have hR0 : 0 < R := by linarith
  have key : ∀ r : ℕ, (1 + (r : ℝ)) ^ 2 * wt α β R r
      ≤ R ^ (2 - α) * R ^ 2 * ((R + r) ^ 2)⁻¹ := by
    intro r
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h1 : (0 : ℝ) < 1 + r := by linarith
    have h2 : 1 ≤ 1 + r / R := le_add_of_nonneg_right (div_nonneg hr hR0.le)
    have h3 : 0 < 1 + r / R := by linarith
    have h4 : 1 + (r : ℝ) ≤ R * (1 + r / R) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hR0.ne']
      linarith
    have e1 : (1 + (r : ℝ)) ^ 2 * (1 + r) ^ (-α) = (1 + r) ^ (2 - α) := by
      rw [← Real.rpow_two, ← Real.rpow_add h1]
      ring_nf
    have e2 : R ^ 2 * ((R + r) ^ 2)⁻¹ = (1 + r / R) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg h3.le, Real.rpow_two]
      field_simp
    unfold wt
    rw [← mul_assoc, e1, mul_assoc (R ^ (2 - α)), e2]
    calc (1 + (r : ℝ)) ^ (2 - α) * (1 + r / R) ^ (-β)
        ≤ (R ^ (2 - α) * (1 + r / R) ^ (2 - α)) * (1 + r / R) ^ (-β) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h3.le _)
          rw [← Real.mul_rpow hR0.le h3.le]
          exact Real.rpow_le_rpow h1.le h4 (by linarith)
      _ = R ^ (2 - α) * (1 + r / R) ^ (2 - α - β) := by
          rw [mul_assoc, ← Real.rpow_add h3, ← sub_eq_add_neg]
      _ ≤ R ^ (2 - α) * (1 + r / R) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2 (by linarith))
            (Real.rpow_nonneg hR0.le _)
  refine (sum_le_sum fun r _ => key r).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le hR N) (by positivity)).trans_eq ?_
  have e : R ^ (3 - α) = R ^ (2 - α) * R := by
    rw [show 3 - α = 2 - α + 1 by ring, Real.rpow_add hR0, Real.rpow_one]
  rw [e]
  field_simp

/-- The sum of a radial weight over a finite set of sites. -/
private lemma sum_wt_le {α β R : ℝ} (hα : α ≤ 2) (hβ : 4 - α ≤ β) (hR : 1 ≤ R)
    (Λ : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) :
    ∑ u ∈ Λ, wt α β R (supDist x u) ≤ 54 * R ^ (3 - α) := by
  obtain ⟨N, hN⟩ := Lib.Shells.sum_radial_le Λ x (fun j => wt α β R j)
    fun j => wt_nonneg (by linarith) (Nat.cast_nonneg j)
  simp only [fun w => Lib.SupDist.supDist_comm w x] at hN
  refine hN.trans ?_
  simp only [mul_assoc]
  rw [← mul_sum]
  have := sum_radial_le hα hβ hR N
  linarith

/-- The squared profile as a function of the distance, with `L = C_pr q h`. -/
private noncomputable def F (L q d : ℝ) : ℝ := (1 + d)⁻¹ * (1 + d / L) ^ (-q)

/-- The profile as a function of the distance. -/
private noncomputable def P (L q d : ℝ) : ℝ :=
  (1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / L) ^ (-(q / 2))

private lemma sqProfile_eq (Cpr q h : ℝ) (x y : Fin 3 → ℤ) :
    M6.sqProfile Cpr q h x y = F (Cpr * q * h) q (supDist x y) := rfl

private lemma profile_eq (Cpr q h : ℝ) (x y : Fin 3 → ℤ) :
    profile Cpr q h x y = P (Cpr * q * h) q (supDist x y) := rfl

variable {L q d : ℝ}

private lemma base_pos (hL : 0 < L) (hd : 0 ≤ d) : 0 < 1 + d / L := by
  have : 0 ≤ d / L := div_nonneg hd hL.le
  linarith

private lemma F_nonneg (hL : 0 < L) (hd : 0 ≤ d) : 0 ≤ F L q d :=
  mul_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg (base_pos hL hd).le _)

private lemma P_nonneg (hL : 0 < L) (hd : 0 ≤ d) : 0 ≤ P L q d :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (base_pos hL hd).le _)

private lemma F_le_inv (hL : 0 < L) (hq : 0 ≤ q) (hd : 0 ≤ d) : F L q d ≤ (1 + d)⁻¹ := by
  refine mul_le_of_le_one_right (inv_nonneg.2 (by linarith)) ?_
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
  have : 0 ≤ d / L := div_nonneg hd hL.le
  linarith

private lemma F_sq (hL : 0 < L) (hd : 0 ≤ d) : P L q d ^ 2 = F L q d := by
  have hb := base_pos hL hd
  have h1 : (0 : ℝ) ≤ 1 + d := by linarith
  unfold P F
  rw [mul_pow, ← Real.rpow_mul_natCast h1, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_neg_one]
  congr 2 <;> push_cast <;> ring

/-- Bernoulli: `(1 + d/(K q h))^(-q) ≤ (1 + d/(8 K h))^(-8)` for `q ≥ 8`. -/
private lemma decay {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (hq : 8 ≤ q) (hd : 0 ≤ d) :
    (1 + d / (K * q * h)) ^ (-q) ≤ (1 + d / (8 * K * h)) ^ (-(8 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hb : 0 < 1 + d / (K * q * h) := base_pos (by positivity) hd
  have hb8 : 0 < 1 + d / (8 * K * h) := base_pos (by positivity) hd
  have h1 : 1 + d / (8 * K * h) ≤ (1 + d / (K * q * h)) ^ (q / 8) := by
    have := one_add_mul_self_le_rpow_one_add (s := d / (K * q * h))
      (by linarith [show 0 ≤ d / (K * q * h) from div_nonneg hd (by positivity)])
      (p := q / 8) (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have e : q / 8 * (d / (K * q * h)) = d / (8 * K * h) := by field_simp
    rwa [e] at this
  have h2 := Real.rpow_le_rpow_of_nonpos hb8 h1 (show (-(8 : ℝ)) ≤ 0 by norm_num)
  rw [← Real.rpow_mul hb.le] at h2
  have e : q / 8 * -(8 : ℝ) = -q := by ring
  rwa [e] at h2

private lemma F_le_wt {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (hq : 8 ≤ q) (hd : 0 ≤ d) :
    F (K * q * h) q d ≤ wt 1 8 (8 * K * h) d := by
  unfold F wt
  rw [Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (decay hK hh hq hd) (inv_nonneg.2 (by linarith))

private lemma F_sq_le_wt {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (hq : 8 ≤ q) (hd : 0 ≤ d) :
    F (K * q * h) q d ^ 2 ≤ wt 2 16 (8 * K * h) d := by
  have h1 : (0 : ℝ) ≤ 1 + d := by linarith
  have hb8 : 0 ≤ 1 + d / (8 * K * h) := (base_pos (by positivity) hd).le
  have e : wt 1 8 (8 * K * h) d ^ 2 = wt 2 16 (8 * K * h) d := by
    unfold wt
    rw [mul_pow, ← Real.rpow_mul_natCast h1, ← Real.rpow_mul_natCast hb8]
    congr 2 <;> norm_num
  rw [← e]
  exact pow_le_pow_left₀ (F_nonneg (by positivity) hd) (F_le_wt hK hh hq hd) 2

private lemma F_rpow_le_wt {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (hq : 8 ≤ q) (hd : 0 ≤ d) :
    F (K * q * h) q d ^ (3 / 2 : ℝ) ≤ wt (3 / 2) 12 (8 * K * h) d := by
  have h1 : (0 : ℝ) ≤ 1 + d := by linarith
  have hb8 : 0 ≤ 1 + d / (8 * K * h) := (base_pos (by positivity) hd).le
  have e : wt 1 8 (8 * K * h) d ^ (3 / 2 : ℝ) = wt (3 / 2) 12 (8 * K * h) d := by
    unfold wt
    rw [Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg hb8 _), ← Real.rpow_mul h1,
      ← Real.rpow_mul hb8]
    congr 2 <;> norm_num
  rw [← e]
  exact Real.rpow_le_rpow (F_nonneg (by positivity) hd) (F_le_wt hK hh hq hd) (by norm_num)

private lemma P_le_wt {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (hq : 8 ≤ q) (hd : 0 ≤ d) :
    P (K * q * h) q d ≤ wt (1 / 2) 4 (8 * K * h) d := by
  have hb : 0 ≤ 1 + d / (K * q * h) := (base_pos (by have : 0 < q := by linarith
                                                     positivity) hd).le
  have hb8 : 0 ≤ 1 + d / (8 * K * h) := (base_pos (by positivity) hd).le
  unfold P wt
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hb _) (decay hK hh hq hd)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← Real.rpow_mul hb, ← Real.rpow_mul hb8] at h2
  have e1 : -q * (1 / 2) = -(q / 2) := by ring
  have e2 : -(8 : ℝ) * (1 / 2) = -4 := by norm_num
  rwa [e1, e2] at h2

/-- A leg of length at least half of `l` has profile at most `2^(q+1)` times the profile at `l`. -/
private lemma F_half (hL : 0 < L) (hq : 0 ≤ q) {l a : ℝ} (hl : 0 ≤ l) (ha : l ≤ 2 * a) :
    F L q a ≤ 2 ^ (q + 1) * F L q l := by
  have ha0 : 0 ≤ a := by linarith
  have hbl := base_pos hL hl
  have hba := base_pos hL ha0
  have h1 : (1 + a)⁻¹ ≤ 2 * (1 + l)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h2 : (1 + l / L) / 2 ≤ 1 + a / L := by
    have : l / L ≤ 2 * a / L := by gcongr
    rw [mul_div_assoc] at this
    linarith
  have h3 : (1 + a / L) ^ (-q) ≤ 2 ^ q * (1 + l / L) ^ (-q) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)).trans_eq ?_
    rw [Real.div_rpow hbl.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
  unfold F
  refine (mul_le_mul h1 h3 (Real.rpow_nonneg hba.le _)
    (mul_nonneg two_pos.le (inv_nonneg.2 (by linarith)))).trans_eq ?_
  rw [Real.rpow_add_one two_ne_zero]
  ring

private lemma P_half (hL : 0 < L) (hq : 0 ≤ q) {l a : ℝ} (hl : 0 ≤ l) (ha : l ≤ 2 * a) :
    P L q a ≤ 2 ^ (q + 1) * P L q l := by
  have ha0 : 0 ≤ a := by linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (by positivity) (P_nonneg hL hl)) ?_
  rw [mul_pow, F_sq hL ha0, F_sq hL hl]
  refine (F_half hL hq hl ha).trans (mul_le_mul_of_nonneg_right ?_ (F_nonneg hL hl))
  have h1 : (1 : ℝ) ≤ 2 ^ (q + 1) := Real.one_le_rpow one_le_two (by linarith)
  nlinarith only [h1]

/-- The product inequality for two legs of lengths `r₁`, `r₂` in the far range. -/
private lemma prod_ineq {L l r₁ r₂ : ℝ} (hL : 0 < L) (hl : L ≤ l) (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (h : l ≤ r₁ + r₂) :
    (1 + l / L) * (1 + r₁ / (4 * L)) ≤ (1 + r₁ / L) * (1 + r₂ / L) := by
  obtain ⟨a, rfl⟩ : ∃ a, r₁ = a * L := ⟨r₁ / L, (div_mul_cancel₀ _ hL.ne').symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r₂ = b * L := ⟨r₂ / L, (div_mul_cancel₀ _ hL.ne').symm⟩
  obtain ⟨c, rfl⟩ : ∃ c, l = c * L := ⟨l / L, (div_mul_cancel₀ _ hL.ne').symm⟩
  have e4 : a * L / (4 * L) = a / 4 := by field_simp
  rw [mul_div_cancel_right₀ _ hL.ne', mul_div_cancel_right₀ _ hL.ne',
    mul_div_cancel_right₀ _ hL.ne', e4]
  have hc : 1 ≤ c := le_of_mul_le_mul_right (by linarith) hL
  have ha : 0 ≤ a := le_of_mul_le_mul_right (by linarith) hL
  have hab : a ≤ b := le_of_mul_le_mul_right h12 hL
  have habc : c ≤ a + b := le_of_mul_le_mul_right (by linarith) hL
  rcases le_total (2 * a) c with hh | hh
  · have : (1 + a) * (1 + (c - a)) ≤ (1 + a) * (1 + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith only [this, mul_nonneg ha (sub_nonneg.2 hh), mul_nonneg ha (sub_nonneg.2 hc)]
  · have : (1 + a) * (1 + max a (c / 2)) ≤ (1 + a) * (1 + b) :=
      mul_le_mul_of_nonneg_left (by
        have : max a (c / 2) ≤ b := max_le hab (by linarith)
        linarith) (by linarith)
    rw [max_eq_left (by linarith)] at this
    nlinarith only [this, hh, hc, ha,
      mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hh)]

private lemma F_far {L q l r₁ r₂ : ℝ} (hL : 0 < L) (hq : 0 ≤ q) (hl : L ≤ l) (h1 : 0 ≤ r₁)
    (h12 : r₁ ≤ r₂) (h : l ≤ r₁ + r₂) :
    F L q r₁ * F L q r₂ ≤ 2 * F L q l * F (4 * L) q r₁ := by
  have hl0 : 0 ≤ l := by linarith
  have h2 : 0 ≤ r₂ := by linarith
  have b1 := base_pos hL h1
  have b2 := base_pos hL h2
  have bl := base_pos hL hl0
  have b4 := base_pos (show 0 < 4 * L by linarith) h1
  have hinv : (1 + r₂)⁻¹ ≤ 2 * (1 + l)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hpow : (1 + r₁ / L) ^ (-q) * (1 + r₂ / L) ^ (-q)
      ≤ (1 + l / L) ^ (-q) * (1 + r₁ / (4 * L)) ^ (-q) := by
    rw [← Real.mul_rpow b1.le b2.le, ← Real.mul_rpow bl.le b4.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos bl b4) (prod_ineq hL hl h1 h12 h) (by linarith)
  unfold F
  calc (1 + r₁)⁻¹ * (1 + r₁ / L) ^ (-q) * ((1 + r₂)⁻¹ * (1 + r₂ / L) ^ (-q))
      = ((1 + r₁)⁻¹ * (1 + r₂)⁻¹) * ((1 + r₁ / L) ^ (-q) * (1 + r₂ / L) ^ (-q)) := by ring
    _ ≤ ((1 + r₁)⁻¹ * (2 * (1 + l)⁻¹))
        * ((1 + l / L) ^ (-q) * (1 + r₁ / (4 * L)) ^ (-q)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 (by linarith))) hpow
          (mul_nonneg (Real.rpow_nonneg b1.le _) (Real.rpow_nonneg b2.le _))
          (mul_nonneg (inv_nonneg.2 (by linarith))
            (mul_nonneg two_pos.le (inv_nonneg.2 (by linarith))))
    _ = _ := by ring

private lemma leg_cases (x y u : Fin 3 → ℤ) :
    (supDist x y : ℝ) ≤ supDist x u + supDist y u := by
  have h := Lib.Walk.supDist_triangle x u y
  rw [Lib.SupDist.supDist_comm u y] at h
  exact_mod_cast h

/-- `f(ℓ) ≥ e⁻¹ (1+ℓ)⁻¹` for `ℓ ≤ h`. -/
private lemma F_lower {K h l : ℝ} (hK : 1 ≤ K) (hh : 0 < h) (hq : 0 < q) (hl : 0 ≤ l)
    (hlh : l ≤ h) : (Real.exp 1)⁻¹ * (1 + l)⁻¹ ≤ F (K * q * h) q l := by
  have hL : 0 < K * q * h := by
    have : 0 < K := by linarith
    positivity
  have hb := base_pos hL hl
  have h1 : (1 + l / (K * q * h)) ^ q ≤ Real.exp 1 := by
    have h2 : l / (K * q * h) * q ≤ 1 := by
      have e : l / (K * q * h) * q = l / (K * h) := by
        have : K ≠ 0 := by positivity
        field_simp
      rw [e, div_le_one (by positivity)]
      exact hlh.trans (le_mul_of_one_le_left hh.le hK)
    calc (1 + l / (K * q * h)) ^ q ≤ (Real.exp (l / (K * q * h))) ^ q :=
          Real.rpow_le_rpow hb.le (by linarith [Real.add_one_le_exp (l / (K * q * h))]) hq.le
      _ = Real.exp (l / (K * q * h) * q) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 h2
  unfold F
  rw [mul_comm, Real.rpow_neg hb.le]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hb _) h1)
    (inv_nonneg.2 (by linarith))

private lemma ball_sum {α β γ : ℝ} (hα : α ≤ 2) (hβ : 4 - α ≤ β) {l : ℝ} (hl : 0 ≤ l)
    (Λ : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) (g : ℝ → ℝ) (hγ : β ≤ γ) (hβ0 : 0 ≤ β)
    (hg : ∀ r : ℝ, 0 ≤ r → g r ≤ (1 + r) ^ (-α)) :
    ∑ u ∈ Λ with 2 * (supDist x u : ℝ) < l, g (supDist x u)
      ≤ 2 ^ γ * (54 * (1 + l) ^ (3 - α)) := by
  have hR : (1 : ℝ) ≤ 1 + l := by linarith
  have key : ∀ u ∈ Λ.filter (fun u => 2 * (supDist x u : ℝ) < l),
      g (supDist x u) ≤ 2 ^ γ * wt α β (1 + l) (supDist x u) := by
    intro u hu
    have hu' := (mem_filter.1 hu).2
    have hr : (0 : ℝ) ≤ supDist x u := Nat.cast_nonneg _
    have hb := base_pos (show 0 < 1 + l by linarith) hr
    have h2 : 1 + (supDist x u : ℝ) / (1 + l) ≤ 2 := by
      have : (supDist x u : ℝ) / (1 + l) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    have h3 : 1 ≤ 2 ^ γ * (1 + (supDist x u : ℝ) / (1 + l)) ^ (-β) := by
      have h4 : (2 : ℝ) ^ (-β) ≤ (1 + (supDist x u : ℝ) / (1 + l)) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hb h2 (neg_nonpos.2 hβ0)
      have h5 : (1 : ℝ) ≤ 2 ^ γ * 2 ^ (-β) := by
        rw [← Real.rpow_add two_pos]
        exact Real.one_le_rpow one_le_two (by linarith)
      exact h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    refine (hg _ hr).trans ?_
    unfold wt
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) h3
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (sum_wt_le hα hβ hR Λ x)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
    wt_nonneg (by linarith) (Nat.cast_nonneg _)

private lemma growth {Cpr q η s : ℝ} (hC : 1 ≤ Cpr) (hq : 40 ≤ q) (x y : Fin 3 → ℤ)
    (hs : 0 < 1 - s + η) (hfar : M6.IsFarTime Cpr q η x y s) :
    ∃ d : ℝ, HasDerivAt (fun s' => Real.log (M6.sqProfile Cpr q (heightLength (1 - s') η) x y)) d s
      ∧ q * heightLength (1 - s) η ^ 2 / 4 ≤ d := by
  have hC0 : 0 < Cpr := by linarith
  have hq0 : 0 < q := by linarith
  set D : ℝ := (supDist x y : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set w : ℝ → ℝ := fun t => (1 - t + η) ^ (1 / 2 : ℝ) with hw
  have hw0 : 0 < w s := Real.rpow_pos_of_pos hs _
  have hw2 : w s ^ 2 = 1 - s + η := by
    simp only [hw]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hs.le]
  have hh : ∀ t, 0 < 1 - t + η → heightLength (1 - t) η = (w t)⁻¹ := fun t ht => by
    unfold heightLength
    rw [Real.rpow_neg ht.le]
  have hev : (fun s' => Real.log (M6.sqProfile Cpr q (heightLength (1 - s') η) x y))
      =ᶠ[nhds s] fun t => Real.log ((1 + D)⁻¹) + -q * Real.log (1 + D * w t / (Cpr * q)) := by
    have : ∀ᶠ t in nhds s, 0 < 1 - t + η := by
      have hc : Continuous fun t : ℝ => 1 - t + η := by fun_prop
      exact continuous_const.tendsto _ |>.eventually_lt hc.continuousAt hs
    filter_upwards [this] with t ht
    have hwt : 0 < w t := Real.rpow_pos_of_pos ht _
    have e : D / (Cpr * q * (w t)⁻¹) = D * w t / (Cpr * q) := by field_simp
    have hb : 0 < 1 + D * w t / (Cpr * q) := by
      have : 0 ≤ D * w t / (Cpr * q) := div_nonneg (mul_nonneg hD0 hwt.le) (by positivity)
      linarith
    rw [sqProfile_eq, hh t ht, F, ← hD, e,
      Real.log_mul (inv_ne_zero (by linarith)) (Real.rpow_pos_of_pos hb _).ne',
      Real.log_rpow hb]
  have hb : 0 < 1 + D * w s / (Cpr * q) := by
    have : 0 ≤ D * w s / (Cpr * q) := div_nonneg (mul_nonneg hD0 hw0.le) (by positivity)
    linarith
  have hdw : HasDerivAt w (-1 * (1 / 2) * (1 - s + η) ^ ((1 / 2 : ℝ) - 1)) s := by
    have h0 : HasDerivAt (fun t : ℝ => 1 - t + η) (-1) s :=
      ((hasDerivAt_id s).const_sub 1).add_const η
    exact h0.rpow_const (Or.inl hs.ne')
  have hdw' : HasDerivAt w (-(1 / (2 * w s))) s := by
    refine hdw.congr_deriv ?_
    have : (1 - s + η) ^ ((1 / 2 : ℝ) - 1) = (w s)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hs.le]
    rw [this]
    ring
  have hder := ((((hdw'.const_mul D).div_const (Cpr * q)).const_add 1).log hb.ne').const_mul (-q)
    |>.const_add (Real.log ((1 + D)⁻¹))
  refine ⟨_, hder.congr_of_eventuallyEq hev, ?_⟩
  unfold M6.IsFarTime at hfar
  rw [hh s hs, ← hD] at hfar
  rw [hh s hs]
  have hfar' : Cpr * q ≤ D * w s := by
    have h1 : Cpr * q ^ 2 ≤ D * w s := by
      have := mul_le_mul_of_nonneg_right hfar hw0.le
      rwa [mul_assoc, inv_mul_cancel₀ hw0.ne', mul_one] at this
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hq]) hC0.le
  have hden : 0 < Cpr * q + D * w s := by
    have : 0 ≤ D * w s := mul_nonneg hD0 hw0.le
    have : 0 < Cpr * q := mul_pos hC0 hq0
    linarith
  have e : -q * (D * -(1 / (2 * w s)) / (Cpr * q) / (1 + D * w s / (Cpr * q)))
      = q * (w s)⁻¹ ^ 2 * (D * w s) / (2 * (Cpr * q + D * w s)) := by
    have : Cpr ≠ 0 := hC0.ne'
    field_simp
  rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
  have h2 : 0 ≤ q * (w s)⁻¹ ^ 2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hfar' h2]

theorem proof : QD.M6FfChClaim.Stmt → Stmt := by
  intro hff Cpr hCpr
  obtain ⟨C₁, hC₁, hff⟩ := hff Cpr hCpr
  have hC0 : 0 < Cpr := by linarith
  set A : ℝ := 54 * (8 * Cpr) ^ (5 / 2 : ℝ) + 54 * (8 * Cpr) ^ 2 + 54 * (8 * Cpr)
    with hA
  set B : ℝ := 216 * (8 * (4 * Cpr)) ^ 2 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  refine ⟨A + B, by positivity, fun q hq => ?_⟩
  have hq0 : 0 < q := by linarith
  have hq8 : (8 : ℝ) ≤ q := by linarith
  set c : ℝ := 2 ^ (q + 1) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow one_le_two (by linarith)
  have hc0 : 0 < c := by linarith
  set E : ℝ := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  set a : ℝ := 54 * (8 * Cpr) ^ (5 / 2 : ℝ) with ha
  set b : ℝ := 54 * (8 * Cpr) ^ 2 with hb
  set e : ℝ := 54 * (8 * Cpr) with he
  set g : ℝ := 54 * (8 * Cpr) ^ (3 / 2 : ℝ) with hg
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have he0 : 0 < e := by positivity
  have hg0 : 0 < g := by positivity
  set k : ℝ := 2 ^ (16 : ℝ) * 54 with hk
  have hk0 : 0 < k := by positivity
  -- the four constants of the convolution estimates
  set Q₁ : ℝ := C₁ + c * (2 * b) with hQ₁
  set Q₂ : ℝ := C₁ + c * (2 * a) with hQ₂
  set Q₃ : ℝ := c ^ 2 * b + c * e + (2 * e + 4 * k) * 3 * E with hQ₃
  set Q₄ : ℝ := c * g + c ^ 2 * a + (2 * g + 4 * k) * 6 * E with hQ₄
  have hQ₁0 : 0 < Q₁ := by positivity
  have hQ₂0 : 0 < Q₂ := by positivity
  have hQ₃0 : 0 < Q₃ := by positivity
  have hQ₄0 : 0 < Q₄ := by positivity
  refine ⟨Q₁ + Q₂ + Q₃ + Q₄, by positivity, ?_, fun η s x y _ hs hfar =>
    growth hCpr hq x y hs hfar⟩
  intro Λ h hh
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have h3h : 1 ≤ 2 * h := by
    have h1 := (div_le_iff₀ hs2).1 hh
    have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith only [h1, h2, hh0]
  have hR : 1 ≤ 8 * Cpr * h := by nlinarith only [h3h, hCpr, hh0]
  have hR4 : 1 ≤ 8 * (4 * Cpr) * h := by nlinarith only [h3h, hCpr, hh0]
  have hL : 0 < Cpr * q * h := by positivity
  set L : ℝ := Cpr * q * h with hLd
  -- the sums
  have sumF : ∀ x, ∑ y ∈ Λ, F L q (supDist x y) ≤ b * h ^ 2 := by
    intro x
    refine (sum_le_sum fun y _ => F_le_wt hC0 hh0 hq8 (Nat.cast_nonneg _)).trans ?_
    refine (sum_wt_le (by norm_num) (by norm_num) hR Λ x).trans_eq ?_
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, hb]
    ring
  have sumF2 : ∀ x, ∑ y ∈ Λ, F L q (supDist x y) ^ 2 ≤ e * h := by
    intro x
    refine (sum_le_sum fun y _ => F_sq_le_wt hC0 hh0 hq8 (Nat.cast_nonneg _)).trans ?_
    refine (sum_wt_le (by norm_num) (by norm_num) hR Λ x).trans_eq ?_
    rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one, he]
    ring
  have sumP : ∀ x, ∑ y ∈ Λ, P L q (supDist x y) ≤ a * h ^ (5 / 2 : ℝ) := by
    intro x
    refine (sum_le_sum fun y _ => P_le_wt hC0 hh0 hq8 (Nat.cast_nonneg _)).trans ?_
    refine (sum_wt_le (by norm_num) (by norm_num) hR Λ x).trans_eq ?_
    rw [show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num,
      Real.mul_rpow (by positivity) hh0.le, ha]
    ring
  have sumF32 : ∀ x, ∑ y ∈ Λ, F L q (supDist x y) ^ (3 / 2 : ℝ) ≤ g * h ^ (3 / 2 : ℝ) := by
    intro x
    refine (sum_le_sum fun y _ => F_rpow_le_wt hC0 hh0 hq8 (Nat.cast_nonneg _)).trans ?_
    refine (sum_wt_le (by norm_num) (by norm_num) hR Λ x).trans_eq ?_
    rw [show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num,
      Real.mul_rpow (by positivity) hh0.le, hg]
    ring
  simp only [sqProfile_eq, profile_eq, ← hLd]
  have hd : ∀ x y : Fin 3 → ℤ, (0 : ℝ) ≤ supDist x y := fun _ _ => Nat.cast_nonneg _
  have F0 : ∀ x y : Fin 3 → ℤ, 0 ≤ F L q (supDist x y) := fun x y => F_nonneg hL (hd x y)
  have P0 : ∀ x y : Fin 3 → ℤ, 0 ≤ P L q (supDist x y) := fun x y => P_nonneg hL (hd x y)
  have comm : ∀ u v : Fin 3 → ℤ, (supDist u v : ℝ) = supDist v u := fun u v => by
    rw [Lib.SupDist.supDist_comm]
  refine ⟨fun x => ⟨?_, ?_, ?_⟩, fun x y => ?_, fun x y hfar => ?_⟩
  · refine (sumF x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : b ≤ A := by
      rw [hA]
      linarith
    linarith
  · refine (sumF2 x).trans (mul_le_mul_of_nonneg_right ?_ hh0.le)
    have : e ≤ A := by
      rw [hA]
      linarith
    linarith
  · refine (sumP x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : a ≤ A := by
      rw [hA]
      linarith
    linarith
  · have hl := hd x y
    set l : ℝ := (supDist x y : ℝ) with hld
    have leg : ∀ u, l ≤ 2 * (supDist x u : ℝ) ∨ l ≤ 2 * (supDist y u : ℝ) := by
      intro u
      have := leg_cases x y u
      rw [← hld] at this
      rcases le_total (supDist x u : ℝ) (supDist y u : ℝ) with h1 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hFl : 0 ≤ F L q l := F_nonneg hL hl
    have hPl : 0 ≤ P L q l := P_nonneg hL hl
    have Ffc := hff q hq Λ h hh x y
    simp only [sqProfile_eq, profile_eq, ← hLd] at Ffc
    -- `f * f`
    have conv1 : ∑ u ∈ Λ, F L q (supDist x u) * F L q (supDist u y)
        ≤ Q₁ * min h (h ^ 2 * F L q l) := by
      have h1 : ∑ u ∈ Λ, F L q (supDist x u) * F L q (supDist u y)
          ≤ c * (2 * b) * (h ^ 2 * F L q l) := by
        have key : ∀ u ∈ Λ, F L q (supDist x u) * F L q (supDist u y)
            ≤ c * F L q l * (F L q (supDist x u) + F L q (supDist y u)) := by
          intro u _
          rw [comm u y]
          have k1 := F0 x u
          have k2 := F0 y u
          have k3 : 0 ≤ c * F L q l := mul_nonneg hc0.le hFl
          rcases leg u with h2 | h2
          · have := F_half hL hq0.le hl h2
            rw [← hc] at this
            exact (mul_le_mul_of_nonneg_right this k2).trans
              (mul_le_mul_of_nonneg_left (by linarith) k3)
          · have := F_half hL hq0.le hl h2
            rw [← hc] at this
            rw [mul_comm]
            exact (mul_le_mul_of_nonneg_right this k1).trans
              (mul_le_mul_of_nonneg_left (by linarith) k3)
        refine (sum_le_sum key).trans ?_
        rw [← mul_sum, sum_add_distrib]
        refine (mul_le_mul_of_nonneg_left (add_le_add (sumF x) (sumF y))
          (mul_nonneg hc0.le hFl)).trans_eq ?_
        ring
      rw [mul_min_of_nonneg _ _ hQ₁0.le]
      refine le_min (Ffc.1.trans (mul_le_mul_of_nonneg_right ?_ hh0.le))
        (h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hFl)))
      · have : 0 ≤ c * (2 * b) := by positivity
        linarith
      · linarith
    -- `p * p`
    have conv2 : ∑ u ∈ Λ, P L q (supDist x u) * P L q (supDist u y)
        ≤ Q₂ * min (h ^ 2) (h ^ (5 / 2 : ℝ) * P L q l) := by
      have h1 : ∑ u ∈ Λ, P L q (supDist x u) * P L q (supDist u y)
          ≤ c * (2 * a) * (h ^ (5 / 2 : ℝ) * P L q l) := by
        have key : ∀ u ∈ Λ, P L q (supDist x u) * P L q (supDist u y)
            ≤ c * P L q l * (P L q (supDist x u) + P L q (supDist y u)) := by
          intro u _
          rw [comm u y]
          have k1 := P0 x u
          have k2 := P0 y u
          have k3 : 0 ≤ c * P L q l := mul_nonneg hc0.le hPl
          rcases leg u with h2 | h2
          · have := P_half hL hq0.le hl h2
            rw [← hc] at this
            exact (mul_le_mul_of_nonneg_right this k2).trans
              (mul_le_mul_of_nonneg_left (by linarith) k3)
          · have := P_half hL hq0.le hl h2
            rw [← hc] at this
            rw [mul_comm]
            exact (mul_le_mul_of_nonneg_right this k1).trans
              (mul_le_mul_of_nonneg_left (by linarith) k3)
        refine (sum_le_sum key).trans ?_
        rw [← mul_sum, sum_add_distrib]
        refine (mul_le_mul_of_nonneg_left (add_le_add (sumP x) (sumP y))
          (mul_nonneg hc0.le hPl)).trans_eq ?_
        ring
      rw [mul_min_of_nonneg _ _ hQ₂0.le]
      refine le_min (Ffc.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
        (h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hPl)))
      · have : 0 ≤ c * (2 * a) := by positivity
        linarith
      · linarith
    -- `f² * f` and `f^{3/2} * p`
    have hinv : (1 + l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have conv34 : ∑ u ∈ Λ, F L q (supDist x u) ^ 2 * F L q (supDist u y) ≤ Q₃ * h * F L q l ∧
        ∑ u ∈ Λ, F L q (supDist x u) ^ (3 / 2 : ℝ) * P L q (supDist u y)
          ≤ Q₄ * h ^ (3 / 2 : ℝ) * P L q l := by
      rcases lt_or_ge h l with hlh | hlh
      · have hFh : F L q l ≤ h⁻¹ :=
          (F_le_inv hL hq0.le hl).trans (inv_anti₀ hh0 (by linarith))
        have hFh' : F L q l * h ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hFh hh0.le
          rwa [inv_mul_cancel₀ hh0.ne'] at this
        constructor
        · have key : ∀ u ∈ Λ, F L q (supDist x u) ^ 2 * F L q (supDist u y)
              ≤ (c * F L q l) ^ 2 * F L q (supDist y u)
                + c * F L q l * F L q (supDist x u) ^ 2 := by
            intro u _
            rw [comm u y]
            have k1 := F0 x u
            have k2 := F0 y u
            have k3 : 0 ≤ c * F L q l := mul_nonneg hc0.le hFl
            rcases leg u with h2 | h2
            · have := F_half hL hq0.le hl h2
              rw [← hc] at this
              exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k1 this 2) k2).trans
                (le_add_of_nonneg_right (mul_nonneg k3 (sq_nonneg _)))
            · have := F_half hL hq0.le hl h2
              rw [← hc] at this
              rw [mul_comm]
              exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans
                (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) k2))
          refine (sum_le_sum key).trans ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          refine (add_le_add (mul_le_mul_of_nonneg_left (sumF y) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (sumF2 x) (mul_nonneg hc0.le hFl))).trans ?_
          have h1 : (c * F L q l) ^ 2 * (b * h ^ 2) ≤ c ^ 2 * b * h * F L q l := by
            have e1 : (c * F L q l) ^ 2 * (b * h ^ 2)
                = c ^ 2 * b * h * F L q l * (F L q l * h) := by ring
            rw [e1]
            exact mul_le_of_le_one_right
              (mul_nonneg (mul_nonneg (by positivity) hh0.le) hFl) hFh'
          have h2 : c ^ 2 * b + c * e ≤ Q₃ := by
            have : 0 ≤ (2 * e + 4 * k) * 3 * E := by positivity
            linarith
          have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hh0.le hFl)
          linear_combination h1 + h4
        · have hFP : F L q l = P L q l ^ 2 := (F_sq hL hl).symm
          have hF32 : (c * F L q l) ^ (3 / 2 : ℝ) * h ≤ c ^ 2 * P L q l := by
            have e1 : F L q l ^ (3 / 2 : ℝ) = P L q l ^ 3 := by
              rw [hFP, ← Real.rpow_natCast_mul hPl, ← Real.rpow_natCast]
              norm_num
            have e2 : c ^ (3 / 2 : ℝ) ≤ c ^ 2 := by
              rw [← Real.rpow_two]
              exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
            rw [Real.mul_rpow hc0.le hFl, e1]
            have e3 : P L q l ^ 3 * h ≤ P L q l := by
              have : P L q l ^ 3 * h = P L q l * (F L q l * h) := by
                rw [hFP]
                ring
              rw [this]
              exact mul_le_of_le_one_right hPl hFh'
            rw [mul_assoc]
            exact mul_le_mul e2 e3 (mul_nonneg (pow_nonneg hPl 3) hh0.le) (sq_nonneg c)
          have key : ∀ u ∈ Λ, F L q (supDist x u) ^ (3 / 2 : ℝ) * P L q (supDist u y)
              ≤ (c * F L q l) ^ (3 / 2 : ℝ) * P L q (supDist y u)
                + c * P L q l * F L q (supDist x u) ^ (3 / 2 : ℝ) := by
            intro u _
            rw [comm u y]
            have k1 := Real.rpow_nonneg (F0 x u) (3 / 2)
            have k2 := P0 y u
            have k3 : 0 ≤ c * P L q l := mul_nonneg hc0.le hPl
            have k4 : 0 ≤ (c * F L q l) ^ (3 / 2 : ℝ) :=
              Real.rpow_nonneg (mul_nonneg hc0.le hFl) _
            rcases leg u with h2 | h2
            · have := F_half hL hq0.le hl h2
              rw [← hc] at this
              exact (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (F0 x u) this (by norm_num)) k2).trans
                (le_add_of_nonneg_right (mul_nonneg k3 k1))
            · have := P_half hL hq0.le hl h2
              rw [← hc] at this
              rw [mul_comm]
              exact (mul_le_mul_of_nonneg_right this k1).trans
                (le_add_of_nonneg_left (mul_nonneg k4 k2))
          refine (sum_le_sum key).trans ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          refine (add_le_add (mul_le_mul_of_nonneg_left (sumP y)
              (Real.rpow_nonneg (mul_nonneg hc0.le hFl) _))
            (mul_le_mul_of_nonneg_left (sumF32 x) (mul_nonneg hc0.le hPl))).trans ?_
          have h52 : h ^ (5 / 2 : ℝ) = h * h ^ (3 / 2 : ℝ) := by
            rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hh0, Real.rpow_one]
          have h32 : 0 ≤ h ^ (3 / 2 : ℝ) := Real.rpow_nonneg hh0.le _
          have h1 : (c * F L q l) ^ (3 / 2 : ℝ) * (a * h ^ (5 / 2 : ℝ))
              ≤ c ^ 2 * a * h ^ (3 / 2 : ℝ) * P L q l := by
            have := mul_le_mul_of_nonneg_right hF32 (mul_nonneg ha0.le h32)
            rw [h52]
            linear_combination this
          have h2 : c * g + c ^ 2 * a ≤ Q₄ := by
            have : 0 ≤ (2 * g + 4 * k) * 6 * E := by positivity
            linarith
          have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg h32 hPl)
          linear_combination h1 + h4
      · have h3 : 1 + l ≤ 3 * h := by linarith
        have hl1 : 0 < 1 + l := by linarith
        have hFlow : (1 + l)⁻¹ ≤ E * F L q l := by
          have := F_lower hCpr hh0 hq0 hl hlh
          rw [← hLd, ← hE, inv_mul_le_iff₀ hE0] at this
          exact this
        have split : ∀ (φ ψ : (Fin 3 → ℤ) → ℝ) (M₁ M₂ S₁ S₂ : ℝ), (∀ u, 0 ≤ φ u) →
            (∀ u, 0 ≤ ψ u) → 0 ≤ M₁ → 0 ≤ M₂ →
            (∀ u, l ≤ 2 * (supDist y u : ℝ) → ψ u ≤ M₁) →
            (∀ u, l ≤ 2 * (supDist x u : ℝ) → φ u ≤ M₂) →
            ∑ u ∈ Λ, φ u ≤ S₁ → ∑ u ∈ Λ with 2 * (supDist y u : ℝ) < l, ψ u ≤ S₂ →
            ∑ u ∈ Λ, φ u * ψ u ≤ M₁ * S₁ + M₂ * S₂ := by
          intro φ ψ M₁ M₂ S₁ S₂ hφ hψ hM₁ hM₂ b1 b2 s1 s2
          rw [← sum_filter_add_sum_filter_not Λ (fun u => 2 * (supDist y u : ℝ) < l), add_comm]
          refine add_le_add ?_ ?_
          · refine le_trans ?_ (mul_le_mul_of_nonneg_left s1 hM₁)
            rw [mul_sum]
            refine (sum_le_sum fun u hu => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
                mul_nonneg hM₁ (hφ u))
            rw [mul_comm M₁]
            exact mul_le_mul_of_nonneg_left (b1 u (not_lt.1 (mem_filter.1 hu).2)) (hφ u)
          · refine le_trans ?_ (mul_le_mul_of_nonneg_left s2 hM₂)
            rw [mul_sum]
            refine sum_le_sum fun u hu => ?_
            have hu' := (mem_filter.1 hu).2
            refine mul_le_mul_of_nonneg_right (b2 u ?_) (hψ u)
            rcases leg u with h2 | h2
            · exact h2
            · linarith
        have half : ∀ r : ℝ, l ≤ 2 * r → (1 + r)⁻¹ ≤ 2 * (1 + l)⁻¹ := by
          intro r hr
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hl1]
          linarith
        constructor
        · have hball : ∑ u ∈ Λ with 2 * (supDist y u : ℝ) < l, F L q (supDist y u)
              ≤ k * (1 + l) ^ 2 := by
            refine (ball_sum (α := 1) (β := 3) (γ := 16) (by norm_num) (by norm_num) hl Λ y
              (F L q) (by norm_num) (by norm_num) fun r hr => ?_).trans_eq ?_
            · rw [Real.rpow_neg_one]
              exact F_le_inv hL hq0.le hr
            · rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hk, mul_assoc]
          have h1 := split (fun u => F L q (supDist x u) ^ 2) (fun u => F L q (supDist y u))
            (2 * (1 + l)⁻¹) ((2 * (1 + l)⁻¹) ^ 2) _ _ (fun u => sq_nonneg _) (fun u => F0 y u)
            (by positivity) (sq_nonneg _)
            (fun u hu => (F_le_inv hL hq0.le (hd y u)).trans (half _ hu))
            (fun u hu => pow_le_pow_left₀ (F0 x u)
              ((F_le_inv hL hq0.le (hd x u)).trans (half _ hu)) 2)
            (sumF2 x) hball
          simp only [comm _ y]
          refine h1.trans ?_
          have e1 : (2 * (1 + l)⁻¹) ^ 2 * (k * (1 + l) ^ 2) = 4 * k := by
            field_simp
            ring
          have e2 : 4 * k ≤ 4 * k * (3 * h) * (1 + l)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hl1]
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
          have e3 : (2 * e + 4 * k) * 3 ≤ (2 * e + 4 * k) * 3 := le_rfl
          have h5 : 2 * (1 + l)⁻¹ * (e * h) + (2 * (1 + l)⁻¹) ^ 2 * (k * (1 + l) ^ 2)
              ≤ (2 * e + 4 * k * 3) * h * (1 + l)⁻¹ := by
            rw [e1]
            linear_combination e2
          have h6 : (2 * e + 4 * k * 3) * h * (1 + l)⁻¹ ≤ (2 * e + 4 * k) * 3 * E * h * F L q l := by
            have c1 : 2 * e + 4 * k * 3 ≤ (2 * e + 4 * k) * 3 := by linarith
            refine (mul_le_mul (mul_le_mul_of_nonneg_right c1 hh0.le) hFlow
              (inv_nonneg.2 hl1.le) (mul_nonneg (by positivity) hh0.le)).trans_eq ?_
            ring
          refine (h5.trans h6).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hh0.le) hFl)
          have : 0 ≤ c ^ 2 * b + c * e := by positivity
          linarith
        · have hball : ∑ u ∈ Λ with 2 * (supDist y u : ℝ) < l, P L q (supDist y u)
              ≤ k * (1 + l) ^ (5 / 2 : ℝ) := by
            refine (ball_sum (α := 1 / 2) (β := 4) (γ := 16) (by norm_num) (by norm_num) hl Λ y
              (P L q) (by norm_num) (by norm_num) fun r hr => ?_).trans_eq ?_
            · refine mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) ?_
              refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
              have : 0 ≤ r / L := div_nonneg hr hL.le
              linarith
            · rw [show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num, hk, mul_assoc]
          set t : ℝ := 2 * (1 + l)⁻¹ with ht
          have ht0 : 0 < t := by positivity
          have h1 := split (fun u => F L q (supDist x u) ^ (3 / 2 : ℝ))
            (fun u => P L q (supDist y u)) (t ^ (1 / 2 : ℝ)) (t ^ (3 / 2 : ℝ)) _ _
            (fun u => Real.rpow_nonneg (F0 x u) _) (fun u => P0 y u)
            (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg ht0.le _)
            (fun u hu => by
              refine le_of_pow_le_pow_left₀ two_ne_zero (Real.rpow_nonneg ht0.le _) ?_
              rw [F_sq hL (hd y u), ← Real.rpow_mul_natCast ht0.le]
              norm_num
              exact (F_le_inv hL hq0.le (hd y u)).trans (half _ hu))
            (fun u hu => Real.rpow_le_rpow (F0 x u)
              ((F_le_inv hL hq0.le (hd x u)).trans (half _ hu)) (by norm_num))
            (sumF32 x) hball
          simp only [comm _ y]
          refine h1.trans ?_
          set w : ℝ := (1 + l) ^ (-(1 / 2 : ℝ)) with hw
          have hw0 : 0 < w := Real.rpow_pos_of_pos hl1 _
          have hPlow : w ≤ E * P L q l := by
            refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hE0.le hPl) ?_
            have e1 : w ^ 2 = (1 + l)⁻¹ := by
              rw [hw, ← Real.rpow_mul_natCast hl1.le, ← Real.rpow_neg_one]
              norm_num
            have e2 : E ≤ E ^ 2 := by
              have : 1 ≤ E := Real.one_le_exp zero_le_one
              nlinarith only [this]
            rw [e1, mul_pow, F_sq hL hl]
            exact hFlow.trans (mul_le_mul_of_nonneg_right e2 hFl)
          have t12 : t ^ (1 / 2 : ℝ) ≤ 2 * w := by
            have e1 : t ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * w := by
              rw [ht, hw, Real.mul_rpow two_pos.le (inv_nonneg.2 hl1.le), Real.inv_rpow hl1.le,
                ← Real.rpow_neg hl1.le]
            rw [e1]
            refine mul_le_mul_of_nonneg_right ?_ hw0.le
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two
              (show (1 / 2 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one 2)
          have t32 : t ^ (3 / 2 : ℝ) * (1 + l) ^ (5 / 2 : ℝ) ≤ 4 * ((1 + l) ^ (3 / 2 : ℝ) * w) := by
            have e1 : t ^ (3 / 2 : ℝ) * (1 + l) ^ (5 / 2 : ℝ)
                = 2 ^ (3 / 2 : ℝ) * ((1 + l) ^ (3 / 2 : ℝ) * w) := by
              rw [ht, hw, Real.mul_rpow two_pos.le (inv_nonneg.2 hl1.le), Real.inv_rpow hl1.le,
                ← Real.rpow_neg hl1.le, mul_assoc, ← Real.rpow_add hl1, ← Real.rpow_add hl1]
              norm_num
            rw [e1]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hl1.le _) hw0.le)
            refine (Real.rpow_le_rpow_of_exponent_le one_le_two
              (show (3 / 2 : ℝ) ≤ 2 by norm_num)).trans_eq ?_
            rw [Real.rpow_two]
            norm_num
          have hpow : (1 + l) ^ (3 / 2 : ℝ) ≤ 6 * h ^ (3 / 2 : ℝ) := by
            refine (Real.rpow_le_rpow hl1.le h3 (by norm_num)).trans ?_
            rw [Real.mul_rpow (by norm_num) hh0.le]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh0.le _)
            refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
            rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
              show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          have h32 : 0 ≤ h ^ (3 / 2 : ℝ) := Real.rpow_nonneg hh0.le _
          have m1 : t ^ (1 / 2 : ℝ) * (g * h ^ (3 / 2 : ℝ)) ≤ 2 * w * (g * h ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right t12 (mul_nonneg hg0.le h32)
          have m2 : t ^ (3 / 2 : ℝ) * (k * (1 + l) ^ (5 / 2 : ℝ))
              ≤ 4 * k * (6 * h ^ (3 / 2 : ℝ)) * w := by
            have m3 := mul_le_mul_of_nonneg_left t32 hk0.le
            have m4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hw0.le)
              (show 0 ≤ 4 * k by positivity)
            linear_combination m3 + m4
          have h5 : t ^ (1 / 2 : ℝ) * (g * h ^ (3 / 2 : ℝ))
              + t ^ (3 / 2 : ℝ) * (k * (1 + l) ^ (5 / 2 : ℝ))
              ≤ (2 * g + 4 * k) * 6 * h ^ (3 / 2 : ℝ) * w := by
            have : 0 ≤ g * h ^ (3 / 2 : ℝ) * w := mul_nonneg (mul_nonneg hg0.le h32) hw0.le
            linear_combination m1 + m2 + 10 * this
          have h6 : (2 * g + 4 * k) * 6 * h ^ (3 / 2 : ℝ) * w
              ≤ (2 * g + 4 * k) * 6 * E * h ^ (3 / 2 : ℝ) * P L q l := by
            refine (mul_le_mul_of_nonneg_left hPlow
              (mul_nonneg (by positivity) h32)).trans_eq ?_
            ring
          refine (h5.trans h6).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h32) hPl)
          have : 0 ≤ c * g + c ^ 2 * a := by positivity
          linarith
    have m1 : 0 ≤ min h (h ^ 2 * F L q l) := le_min hh0.le (mul_nonneg (by positivity) hFl)
    have m2 : 0 ≤ min (h ^ 2) (h ^ (5 / 2 : ℝ) * P L q l) :=
      le_min (by positivity) (mul_nonneg (by positivity) hPl)
    refine ⟨conv1.trans (mul_le_mul_of_nonneg_right (by linarith) m1),
      conv2.trans (mul_le_mul_of_nonneg_right (by linarith) m2),
      conv34.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hh0.le) hFl),
      conv34.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hPl)⟩
  · have hl := hd x y
    set l : ℝ := (supDist x y : ℝ) with hld
    have hLl : L ≤ l := by
      refine le_trans ?_ hfar
      rw [hLd]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0.le) hh0.le
      nlinarith only [hq]
    have hFl : 0 ≤ F L q l := F_nonneg hL hl
    have h4L : 4 * L = 4 * Cpr * q * h := by
      rw [hLd]
      ring
    have sum4 : ∀ x, ∑ u ∈ Λ, F (4 * L) q (supDist x u) ≤ 54 * (8 * (4 * Cpr)) ^ 2 * h ^ 2 := by
      intro x
      rw [h4L]
      refine (sum_le_sum fun y _ => F_le_wt (by positivity) hh0 hq8 (Nat.cast_nonneg _)).trans ?_
      refine (sum_wt_le (by norm_num) (by norm_num) hR4 Λ x).trans_eq ?_
      rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      ring
    have key : ∀ u ∈ Λ, F L q (supDist x u) * F L q (supDist u y)
        ≤ 2 * F L q l * (F (4 * L) q (supDist x u) + F (4 * L) q (supDist y u)) := by
      intro u _
      rw [comm u y]
      have tri := leg_cases x y u
      rw [← hld] at tri
      have k1 : 0 ≤ F (4 * L) q (supDist x u) := F_nonneg (by linarith) (hd x u)
      have k2 : 0 ≤ F (4 * L) q (supDist y u) := F_nonneg (by linarith) (hd y u)
      have k3 : 0 ≤ 2 * F L q l := mul_nonneg two_pos.le hFl
      rcases le_total (supDist x u : ℝ) (supDist y u : ℝ) with h1 | h1
      · exact (F_far hL hq0.le hLl (hd x u) h1 tri).trans
          (mul_le_mul_of_nonneg_left (by linarith) k3)
      · rw [mul_comm]
        exact (F_far hL hq0.le hLl (hd y u) h1 (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by linarith) k3)
    refine (sum_le_sum key).trans ?_
    rw [← mul_sum, sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add (sum4 x) (sum4 y))
      (mul_nonneg two_pos.le hFl)).trans ?_
    have e1 : 2 * F L q l * (54 * (8 * (4 * Cpr)) ^ 2 * h ^ 2 + 54 * (8 * (4 * Cpr)) ^ 2 * h ^ 2)
        = B * h ^ 2 * F L q l := by
      rw [hB]
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)) hFl

end QD.M6Profiles
