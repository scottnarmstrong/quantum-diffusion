module

public import QD.Proofs.FContinuation.Constants
public import QD.Defs.M7.Continuation

/-!
# Proposition 11.5, part (c): the numbers

  and ("All normalized errors are at most `h₀^{-0.2}` since `-0.24 + 0.005 + 202·10^{-6} <
-0.2`"). With `K = C R^{1000} ῡ`, `ῡ = R² (max(C_d, J^{10⁻⁸}))^{1/2} h₀^{-1/2}`, `R = J^{ν₀}` and `n' = h₀^{1 + 10⁻⁶}`, the
variance bound `(2C (n'/h₀)^{200} √K h₀ + 1)²` of the displaced noise is at most `h₀^{1.55}` and the drift bound
`4C (n'/h₀)^{200} K h₀² + 1` is at most `h₀^{1.6}`, for `h₀ ≥ J/2` and `J` large (`c_numbers`). The tails of
Lemma 11.3 (`ε₁ = h₀^{-10⁵}` beyond `n'/100`, `ε₂ = (n + M)^{-300}` beyond `n''/100`, `n'' = h₀⁷`) are small
(`tails_small`).
-/

@[expose] public section

namespace QD.FContinuation

lemma add_one_le_rpow {B e f : ℝ} (he : 0 ≤ e) (hef : e < f) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x : ℝ, H ≤ x → B * x ^ e + 1 ≤ x ^ f := by
  obtain ⟨H, hH, hK⟩ := exists_le_rpow (B + 1) (sub_pos.2 hef)
  refine ⟨H, hH, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hH.trans hx
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x ^ e := Real.one_le_rpow hx1 he
  have h2 := hK x hx
  have e' : x ^ f = x ^ (f - e) * x ^ e := by rw [← Real.rpow_add hx0]; ring_nf
  rw [e']
  nlinarith

lemma radiusNear_div_pow {h₀ : ℝ} (hx0 : 0 < h₀) : (M7.radiusNear h₀ / h₀) ^ 200 = h₀ ^ (0.0002 : ℝ) := by
  unfold M7.radiusNear
  rw [Real.rpow_add hx0, Real.rpow_one, mul_div_cancel_left₀ _ hx0.ne', ← Real.rpow_natCast,
    ← Real.rpow_mul hx0.le]
  norm_num

/-- **The numbers of part (c).** -/
lemma c_numbers {C Cc Cd : ℝ} (hC : 0 ≤ C) (hCc : 0 ≤ Cc) (hCd : 0 ≤ Cd) :
    ∃ J₀ : ℝ, 2 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ h₀ : ℝ, J / 2 ≤ h₀ →
      ∀ K : ℝ, 0 ≤ K →
      K ≤ Cc * (J ^ ν₀) ^ 1000 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * h₀ ^ (-(1 / 2 : ℝ))) →
      (2 * C * (M7.radiusNear h₀ / h₀) ^ 200 * √K * h₀ + 1) ^ 2 ≤ h₀ ^ (1.55 : ℝ) ∧
      4 * C * (M7.radiusNear h₀ / h₀) ^ 200 * K * h₀ ^ 2 + 1 ≤ h₀ ^ (1.6 : ℝ) ∧
      24 ≤ h₀ ∧ 4 ≤ h₀ ^ (0.2 : ℝ) ∧ J ^ (0.00005 : ℝ) ≤ h₀ ^ (0.05 : ℝ) / 32 := by
  set A : ℝ := 2 * Cc * √(Cd + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨H₁, hH₁, hb₁⟩ := add_one_le_rpow (B := 2 * C * √A) (e := 0.7503) (f := 0.775)
    (by norm_num) (by norm_num)
  obtain ⟨H₂, hH₂, hb₂⟩ := add_one_le_rpow (B := 4 * C * A) (e := 1.5004) (f := 1.6)
    (by norm_num) (by norm_num)
  obtain ⟨H₃, hH₃, hb₃⟩ := exists_le_rpow 64 (δ := 0.04995) (by norm_num)
  obtain ⟨H₄, hH₄, hb₄⟩ := exists_le_rpow 4 (δ := 0.2) (by norm_num)
  set H : ℝ := max (max H₁ H₂) (max (max H₃ H₄) 24) with hH
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hH2 : H₂ ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hH3 : H₃ ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hH4 : H₄ ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hH24 : 24 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * H, by linarith, fun J hJ ν₀ hν₀ hν₁ h₀ hh₀ K hK0 hK => ?_⟩
  have hHh : H ≤ h₀ := by linarith
  have hx1 : 1 ≤ h₀ := by linarith
  have hx0 : 0 < h₀ := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ2 : J ≤ 2 * h₀ := by linarith
  rw [ten_rpow_neg_sixteen] at hν₁
  -- `J^e ≤ 2 h₀^e` for `e ≤ 1`
  have hJh : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → J ^ e ≤ 2 * h₀ ^ e := by
    intro e he0 he1
    calc J ^ e ≤ (2 * h₀) ^ e := Real.rpow_le_rpow hJ0.le hJ2 he0
      _ = 2 ^ e * h₀ ^ e := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * h₀ ^ e := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
          calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2
  -- the bound of `K`
  have hR : (J ^ ν₀) ^ 1000 * (J ^ ν₀) ^ 2 ≤ J ^ (1 / 10 ^ 12 : ℝ) := by
    rw [← pow_add]
    exact rpow_pow_le hJ1 _ (by push_cast; nlinarith)
  have hb : M3.baseLengthExp = 1 / 10 ^ 8 := rfl
  have hsq : √(max Cd (J ^ M3.baseLengthExp)) ≤ √(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ) := by
    calc √(max Cd (J ^ M3.baseLengthExp)) ≤ √((Cd + 1) * J ^ M3.baseLengthExp) :=
          Real.sqrt_le_sqrt (max_le_mul hCd hJ1 (by rw [hb]; norm_num))
      _ = √(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ) := by
          rw [Real.sqrt_mul (by linarith), sqrt_rpow hJ0.le, hb]
          norm_num
  have hK' : K ≤ A * h₀ ^ (-0.4998 : ℝ) := by
    have hJe : J ^ (1 / 10 ^ 12 : ℝ) * J ^ (5 / 10 ^ 9 : ℝ) ≤ 2 * h₀ ^ (1 / 10 ^ 12 + 5 / 10 ^ 9 : ℝ) := by
      rw [← Real.rpow_add hJ0]
      exact hJh _ (by norm_num) (by norm_num)
    have hexp : h₀ ^ (1 / 10 ^ 12 + 5 / 10 ^ 9 : ℝ) * h₀ ^ (-(1 / 2 : ℝ)) ≤ h₀ ^ (-0.4998 : ℝ) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hs0 : 0 ≤ √(max Cd (J ^ M3.baseLengthExp)) := Real.sqrt_nonneg _
    have hh0 : 0 ≤ h₀ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
    calc K ≤ Cc * ((J ^ ν₀) ^ 1000 * (J ^ ν₀) ^ 2) * √(max Cd (J ^ M3.baseLengthExp)) * h₀ ^ (-(1 / 2 : ℝ)) := by
          rw [show Cc * ((J ^ ν₀) ^ 1000 * (J ^ ν₀) ^ 2) * √(max Cd (J ^ M3.baseLengthExp)) * h₀ ^ (-(1 / 2 : ℝ)) =
            Cc * (J ^ ν₀) ^ 1000 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * h₀ ^ (-(1 / 2 : ℝ))) by ring]
          exact hK
      _ ≤ Cc * J ^ (1 / 10 ^ 12 : ℝ) * (√(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ)) * h₀ ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = Cc * √(Cd + 1) * (J ^ (1 / 10 ^ 12 : ℝ) * J ^ (5 / 10 ^ 9 : ℝ)) * h₀ ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Cc * √(Cd + 1) * (2 * h₀ ^ (1 / 10 ^ 12 + 5 / 10 ^ 9 : ℝ)) * h₀ ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = A * (h₀ ^ (1 / 10 ^ 12 + 5 / 10 ^ 9 : ℝ) * h₀ ^ (-(1 / 2 : ℝ))) := by rw [hA]; ring
      _ ≤ A * h₀ ^ (-0.4998 : ℝ) := mul_le_mul_of_nonneg_left hexp hA0
  have hsK : √K ≤ √A * h₀ ^ (-0.2499 : ℝ) := by
    calc √K ≤ √(A * h₀ ^ (-0.4998 : ℝ)) := Real.sqrt_le_sqrt hK'
      _ = √A * h₀ ^ (-0.2499 : ℝ) := by
          rw [Real.sqrt_mul hA0, sqrt_rpow hx0.le]
          norm_num
  have hr := radiusNear_div_pow hx0
  have hp0 : 0 ≤ h₀ ^ (0.0002 : ℝ) := Real.rpow_nonneg hx0.le _
  refine ⟨?_, ?_, by linarith, hb₄ h₀ (hH4.trans hHh), ?_⟩
  · have h1 : 2 * C * (M7.radiusNear h₀ / h₀) ^ 200 * √K * h₀ + 1 ≤ h₀ ^ (0.775 : ℝ) := by
      rw [hr]
      have e : 2 * C * h₀ ^ (0.0002 : ℝ) * (√A * h₀ ^ (-0.2499 : ℝ)) * h₀ = 2 * C * √A * h₀ ^ (0.7503 : ℝ) := by
        have : h₀ ^ (0.7503 : ℝ) = h₀ ^ (0.0002 : ℝ) * h₀ ^ (-0.2499 : ℝ) * h₀ ^ (1 : ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          norm_num
        rw [this, Real.rpow_one]
        ring
      have h2 : 2 * C * h₀ ^ (0.0002 : ℝ) * √K * h₀ ≤ 2 * C * h₀ ^ (0.0002 : ℝ) * (√A * h₀ ^ (-0.2499 : ℝ)) * h₀ := by
        gcongr
      linarith [hb₁ h₀ (hH1.trans hHh)]
    have h3 : 0 ≤ 2 * C * (M7.radiusNear h₀ / h₀) ^ 200 * √K * h₀ + 1 := by
      rw [hr]
      have : 0 ≤ 2 * C * h₀ ^ (0.0002 : ℝ) * √K * h₀ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hp0) (Real.sqrt_nonneg _)) hx0.le
      linarith
    calc _ ≤ (h₀ ^ (0.775 : ℝ)) ^ 2 := pow_le_pow_left₀ h3 h1 2
      _ = h₀ ^ (1.55 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          norm_num
  · rw [hr]
    have e : 4 * C * h₀ ^ (0.0002 : ℝ) * (A * h₀ ^ (-0.4998 : ℝ)) * h₀ ^ 2 = 4 * C * A * h₀ ^ (1.5004 : ℝ) := by
      have : h₀ ^ (1.5004 : ℝ) = h₀ ^ (0.0002 : ℝ) * h₀ ^ (-0.4998 : ℝ) * h₀ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      rw [this, Real.rpow_two]
      ring
    have h2 : 4 * C * h₀ ^ (0.0002 : ℝ) * K * h₀ ^ 2 ≤ 4 * C * h₀ ^ (0.0002 : ℝ) * (A * h₀ ^ (-0.4998 : ℝ)) * h₀ ^ 2 := by
      gcongr
    linarith [hb₂ h₀ (hH2.trans hHh)]
  · have h1 := hb₃ h₀ (hH3.trans hHh)
    have h2 : J ^ (0.00005 : ℝ) ≤ 2 * h₀ ^ (0.00005 : ℝ) := hJh _ (by norm_num) (by norm_num)
    have e : h₀ ^ (0.05 : ℝ) = h₀ ^ (0.04995 : ℝ) * h₀ ^ (0.00005 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have h3 : 0 ≤ h₀ ^ (0.00005 : ℝ) := Real.rpow_nonneg hx0.le _
    rw [e]
    nlinarith

lemma term_le {P Q i a k : ℝ} (hP : P * (a * k) ≤ Q) (hQ : Q * i ≤ 1 / 24) (hi : 0 ≤ i) :
    12 * P * (a * i * k) ≤ 1 / 2 := by
  have e : 12 * P * (a * i * k) = 12 * (P * (a * k) * i) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hP hi]

lemma prod3_le {P a k P' a' k' : ℝ} (hP : 0 ≤ P) (ha : 0 ≤ a) (hk : 0 ≤ k) (h1 : P ≤ P') (h2 : a ≤ a') (h3 : k ≤ k') :
    P * (a * k) ≤ P' * (a' * k') :=
  mul_le_mul h1 (mul_le_mul h2 h3 hk (ha.trans h2)) (mul_nonneg ha hk) (hP.trans h1)

lemma pow_mul_inv_le {x : ℝ} (hx : 24 ≤ x) {a c : ℕ} (hac : a < c) : x ^ a * (x ^ c)⁻¹ ≤ 1 / 24 := by
  have hx0 : 0 < x := by linarith
  have e : x ^ c = x ^ a * x ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac.le]
  have h3 : x ≤ x ^ (c - a) := by
    calc x = x ^ (1 : ℕ) := (pow_one x).symm
      _ ≤ x ^ (c - a) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hx0 a).ne', one_mul,
    inv_le_comm₀ (pow_pos hx0 _) (by norm_num)]
  linarith

lemma tail_one {h₀ : ℝ} {M : ℕ} (hh : 24 ≤ h₀) (hM : (M : ℝ) ≤ h₀) :
    12 * (M : ℝ) ^ 2 * ((2 * (h₀ ^ 7 / 100) / h₀) ^ 200 * (h₀ ^ (100000 : ℕ))⁻¹ *
      (2 * (⌊h₀ ^ 7 / 100⌋₊ : ℝ) + 1) ^ 6) ≤ 1 / 2 := by
  have hx0 : 0 < h₀ := by linarith
  have hx1 : 1 ≤ h₀ := by linarith
  have h7 : 0 ≤ h₀ ^ 7 := pow_nonneg hx0.le 7
  have ha : 2 * (h₀ ^ 7 / 100) / h₀ ≤ h₀ ^ 6 := by
    rw [div_le_iff₀ hx0, show h₀ ^ 6 * h₀ = h₀ ^ 7 by ring]
    linarith
  have ha0 : 0 ≤ 2 * (h₀ ^ 7 / 100) / h₀ := div_nonneg (by linarith) hx0.le
  have hk : (2 * (⌊h₀ ^ 7 / 100⌋₊ : ℝ) + 1) ≤ h₀ ^ 7 := by
    have h1 : (⌊h₀ ^ 7 / 100⌋₊ : ℝ) ≤ h₀ ^ 7 / 100 := Nat.floor_le (by linarith)
    have h2 : h₀ ≤ h₀ ^ 7 := by
      calc h₀ = h₀ ^ (1 : ℕ) := (pow_one h₀).symm
        _ ≤ h₀ ^ 7 := pow_le_pow_right₀ hx1 (by norm_num)
    linarith
  have hk0 : (0 : ℝ) ≤ 2 * (⌊h₀ ^ 7 / 100⌋₊ : ℝ) + 1 := by
    have := (Nat.cast_nonneg ⌊h₀ ^ 7 / 100⌋₊ : (0 : ℝ) ≤ _)
    linarith
  have hprod := prod3_le (pow_nonneg (Nat.cast_nonneg M) 2) (pow_nonneg ha0 200) (pow_nonneg hk0 6)
    (pow_le_pow_left₀ (Nat.cast_nonneg M) hM 2) (pow_le_pow_left₀ ha0 ha 200) (pow_le_pow_left₀ hk0 hk 6)
  have e1 : h₀ ^ 2 * ((h₀ ^ 6) ^ 200 * (h₀ ^ 7) ^ 6) = h₀ ^ (1244 : ℕ) := by ring
  exact term_le (hprod.trans e1.le) (pow_mul_inv_le hh (by norm_num)) (inv_nonneg.2 (pow_pos hx0 _).le)

lemma tail_two {h₀ : ℝ} {n M : ℕ} (hh : 24 ≤ h₀) (hn : h₀ ≤ n) :
    12 * (M : ℝ) ^ 2 * (((n : ℝ) / h₀) ^ 200 * (((n : ℝ) + M) ^ (300 : ℕ))⁻¹ * ((n : ℝ) ^ 3) ^ 2) ≤ 1 / 2 := by
  have hx0 : 0 < h₀ := by linarith
  have hx1 : 1 ≤ h₀ := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hm24 : 24 ≤ (n : ℝ) + M := by linarith
  have hnm : (n : ℝ) ≤ n + M := by linarith
  have hMm : (M : ℝ) ≤ n + M := by linarith
  have b1 : ((n : ℝ) / h₀) ^ 200 ≤ ((n : ℝ) + M) ^ 200 :=
    pow_le_pow_left₀ (div_nonneg hn0 hx0.le) ((div_le_self hn0 hx1).trans hnm) 200
  have b2 : ((n : ℝ) ^ 3) ^ 2 ≤ ((n : ℝ) + M) ^ 6 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ hn0 hnm 6
  have hprod := prod3_le (pow_nonneg hM0 2) (pow_nonneg (div_nonneg hn0 hx0.le) 200)
    (pow_nonneg (pow_nonneg hn0 3) 2) (pow_le_pow_left₀ hM0 hMm 2) b1 b2
  have e1 : ((n : ℝ) + M) ^ 2 * (((n : ℝ) + M) ^ 200 * ((n : ℝ) + M) ^ 6) = ((n : ℝ) + M) ^ (208 : ℕ) := by
    rw [← pow_add, ← pow_add]
  exact term_le (hprod.trans e1.le) (pow_mul_inv_le hm24 (by norm_num))
    (inv_nonneg.2 (pow_pos (lt_of_lt_of_le (by norm_num) hm24) _).le)

/-- **The tails of Lemma 11.3 are small.** -/
lemma tails_small {h₀ : ℝ} {n M c : ℕ} (hh : 24 ≤ h₀) (hM : (M : ℝ) ≤ h₀) (hn : h₀ ≤ n) (hc : (c : ℝ) = (n : ℝ) ^ 3) :
    12 * (M : ℝ) ^ 2 * ((2 * (M7.radiusFar h₀ / 100) / h₀) ^ 200 * h₀ ^ (-(10 : ℝ) ^ (5 : ℕ)) *
        (2 * ⌊M7.radiusFar h₀ / 100⌋₊ + 1) ^ 6 +
      ((n : ℝ) / h₀) ^ 200 * ((n : ℝ) + M) ^ (-((300 : ℕ) : ℝ)) * (c : ℝ) ^ 2) ≤ 1 := by
  have hx0 : 0 < h₀ := by linarith
  have hrF : M7.radiusFar h₀ = h₀ ^ 7 := by
    unfold M7.radiusFar
    exact_mod_cast Real.rpow_natCast h₀ 7
  have hε : h₀ ^ (-(10 : ℝ) ^ (5 : ℕ)) = (h₀ ^ (100000 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have hεN : ((n : ℝ) + M) ^ (-((300 : ℕ) : ℝ)) = (((n : ℝ) + M) ^ (300 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hrF, hc, hε, hεN, mul_add]
  exact (add_le_add (tail_one (M := M) hh hM) (tail_two (M := M) hh hn)).trans (by norm_num)

end QD.FContinuation
