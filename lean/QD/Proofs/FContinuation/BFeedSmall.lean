module

public import QD.Proofs.FContinuation.BFeedErr

/-!
# Proposition 11.5, part (b): the error of the per-point bound is at most `h_a^{-0.2}/4`

proof of Proposition 11.5. With the blocks and radii of `radii_facts`, `Y = 8h⁷`, `X = 8(n + M)⁷` and the
thresholds `u_i = √(2wv_i)`, the Step 2 bound is at most `972 C₂ h^{2·10⁻⁶} β + E h⁻¹` (`st_final`: the middle tails carry
`h^{161} h^{-10⁵}`, the far tails `(n + M)^{112}(n + M)^{-2000}`; "The last two terms ... are thus at most `Ch_0^{-10}`"); then the
error `feedErr` is at most `A h^{-0.24}` (`err_small`).
-/

@[expose] public section

namespace QD.FContinuation

/-- The constant of the tails in `st_final`. -/
noncomputable def tailConst (C₂ Cg : ℝ) : ℝ :=
  608 * 46 * C₂ * 8 ^ 23 + (108 * C₂ + 4 * (2 * (Cg + 1))) * 46 * 8 ^ 16

/-- **The Step 2 bound with the chosen blocks and thresholds.** -/
lemma st_final {C₂ Cg h w N β s : ℝ} {n M L R₁ R₂ : ℕ} (hC₂ : 0 ≤ C₂) (hCg : 0 ≤ Cg) (hh1 : 1 ≤ h) (hhn : h ≤ n)
    (hRL : R₁ < L) (hR12 : R₁ ≤ R₂) (hq₁ : (((L : ℝ) + 2 * R₁) / h) ^ 2 ≤ 36 * h ^ (2e-6 : ℝ))
    (hLY : (L : ℝ) ≤ 8 * h ^ 7) (hR₂Y : (R₂ : ℝ) ≤ 8 * h ^ 7) (hLRY : (L : ℝ) + 2 * R₂ ≤ 8 * h ^ 7)
    (hM : (M : ℝ) ≤ 2 * h) (hw0 : 0 ≤ w) (hw : w ≤ 2 * h) (hN0 : 0 ≤ N) (hN : N ≤ (n : ℝ) ^ 3) (hβ : 0 ≤ β)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    step2Bound C₂ h L R₁ R₂ (2 * ((Cg + 1) * (n : ℝ) ^ 2)) N β
        (2 * (√(2 * w * (4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * (((L : ℝ) + 2 * R₂) ^ 3) ^ 2 *
          (h ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2 + (h ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2)) +
          4 * (L : ℝ) ^ 3 * h ^ (-(10 : ℝ) ^ (5 : ℕ)) * s))
        (2 * (√(2 * w * (4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * N ^ 2 *
          (((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ))) ^ 2 + (((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ))) ^ 2)) +
          4 * (L : ℝ) ^ 3 * ((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ)) * s)) ≤
      972 * C₂ * h ^ (2e-6 : ℝ) * β + tailConst C₂ Cg * h⁻¹ := by
  have h0 : 0 < h := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hnnM : (n : ℝ) ≤ (n : ℝ) + M := le_add_of_nonneg_right hM0
  have hnM : h ≤ (n : ℝ) + M := hhn.trans hnnM
  have hx1 : 1 ≤ (n : ℝ) + M := hh1.trans hnM
  have hn1 : (1 : ℝ) ≤ n := hh1.trans hhn
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = 8 * h ^ 7 := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = 8 * ((n : ℝ) + M) ^ 7 := ⟨_, rfl⟩
  rw [← hYd] at hLY hR₂Y hLRY
  have h7 : 1 ≤ h ^ 7 := one_le_pow₀ hh1
  have hY1 : 1 ≤ Y := by rw [hYd]; linarith
  have hhY : 2 * h ≤ Y := by
    have : h ≤ h ^ 7 := le_self_pow₀ hh1 (by norm_num)
    rw [hYd]; linarith
  have hYX : Y ≤ X := by
    have := pow_le_pow_left₀ h0.le hnM 7
    rw [hYd, hXd]; linarith
  have hX1 : 1 ≤ X := hY1.trans hYX
  have hnX : (n : ℝ) ^ 3 ≤ X := by
    have h1 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + M) ^ 3 := pow_le_pow_left₀ (by linarith) hnnM 3
    have h2 : ((n : ℝ) + M) ^ 3 ≤ ((n : ℝ) + M) ^ 7 := pow_le_pow_right₀ hx1 (by norm_num)
    rw [hXd]; linarith
  have hn2X : (n : ℝ) ^ 2 ≤ X := (pow_le_pow_right₀ hn1 (by norm_num : 2 ≤ 3)).trans hnX
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hε₁ : 0 ≤ h ^ (-(10 : ℝ) ^ (5 : ℕ)) := Real.rpow_nonneg h0.le _
  have hε₂ : 0 ≤ ((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hV0 : (0 : ℝ) ≤ ((L : ℝ) + 2 * R₂) ^ 3 := by positivity
  have hVY : ((L : ℝ) + 2 * R₂) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by positivity) hLRY 3
  have hNX3 : N ≤ X ^ 3 := (hN.trans hnX).trans (le_self_pow₀ hX1 (by norm_num))
  have d₁ := delta_le hY1 hL0 hLY hM0 (hM.trans hhY) hV0 hVY hw0 (hw.trans hhY) hε₁ hs1
  have d₂ := delta_le hX1 hL0 (hLY.trans hYX) hM0 ((hM.trans hhY).trans hYX) hN0 hNX3 hw0
    ((hw.trans hhY).trans hYX) hε₂ hs1
  have hδ₁0 : 0 ≤ 2 * (√(2 * w * (4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * (((L : ℝ) + 2 * R₂) ^ 3) ^ 2 *
      (h ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2 + (h ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2)) +
      4 * (L : ℝ) ^ 3 * h ^ (-(10 : ℝ) ^ (5 : ℕ)) * s) := by positivity
  have hδ₂0 : 0 ≤ 2 * (√(2 * w * (4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * N ^ 2 *
      (((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ))) ^ 2 + (((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ))) ^ 2)) +
      4 * (L : ℝ) ^ 3 * ((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ)) * s) := by positivity
  have hKX : 2 * ((Cg + 1) * (n : ℝ) ^ 2) ≤ 2 * (Cg + 1) * X := by
    have := mul_le_mul_of_nonneg_left hn2X (show 0 ≤ 2 * (Cg + 1) by positivity)
    linarith
  refine (st_le hC₂ hh1 hRL hR12 hq₁ hY1 hLRY hR₂Y hYX hN0 (hN.trans hnX) (by positivity) hKX hβ hδ₁0 hδ₂0).trans ?_
  -- the middle tails
  have m₁ : 608 * C₂ * Y ^ 11 * (2 * (√(2 * w * (4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * (((L : ℝ) + 2 * R₂) ^ 3) ^ 2 *
      (h ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2 + (h ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2)) +
      4 * (L : ℝ) ^ 3 * h ^ (-(10 : ℝ) ^ (5 : ℕ)) * s)) ≤ 608 * 46 * C₂ * 8 ^ 23 * h⁻¹ := by
    calc _ ≤ 608 * C₂ * Y ^ 11 * (46 * Y ^ 12 * h ^ (-(10 : ℝ) ^ (5 : ℕ))) := by gcongr
      _ = 608 * 46 * C₂ * 8 ^ 23 * h ^ 161 * h ^ (-(10 : ℝ) ^ (5 : ℕ)) := by rw [hYd]; ring
      _ ≤ _ := pow_mul_rpow_neg_le hh1 (by positivity) (by norm_num)
  -- the far tails
  have m₂ : (108 * C₂ + 4 * (2 * (Cg + 1))) * X ^ 4 * (2 * (√(2 * w * (4 * (L : ℝ) ^ 3 * (2 * (M : ℝ) ^ 2) * N ^ 2 *
      (((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ))) ^ 2 + (((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ))) ^ 2)) +
      4 * (L : ℝ) ^ 3 * ((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ)) * s)) ≤
      (108 * C₂ + 4 * (2 * (Cg + 1))) * 46 * 8 ^ 16 * h⁻¹ := by
    have hc : 0 ≤ (108 * C₂ + 4 * (2 * (Cg + 1))) := by positivity
    calc _ ≤ (108 * C₂ + 4 * (2 * (Cg + 1))) * X ^ 4 * (46 * X ^ 12 * ((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ))) := by
          gcongr
      _ = (108 * C₂ + 4 * (2 * (Cg + 1))) * 46 * 8 ^ 16 * ((n : ℝ) + M) ^ 112 *
          ((n : ℝ) + M) ^ (-((2000 : ℕ) : ℝ)) := by rw [hXd]; generalize (n : ℝ) + M = u; ring
      _ ≤ (108 * C₂ + 4 * (2 * (Cg + 1))) * 46 * 8 ^ 16 * ((n : ℝ) + M)⁻¹ :=
          pow_mul_rpow_neg_le hx1 (by positivity) (by norm_num)
      _ ≤ _ := by gcongr
  rw [tailConst]
  linarith

/-- The constant of `err_small`. -/
noncomputable def errConst (C₁ C C₂ Cd cf KF Cg : ℝ) : ℝ :=
  2 * ((3 + 3 * KF ^ 3 + 2 / cf) * (2 * C₁ * √Cd + 1) + 3888 * C₂ * C * √Cd) + 2 * tailConst C₂ Cg

/-- **The error of the per-point bound is at most `A h^{-0.24}`.** -/
lemma err_small {C₁ C C₂ Cd cf KF Cg h a b τ η ad vw bnd₁ bndC d St : ℝ} (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hCd : 1 ≤ Cd) (hcf : 0 < cf) (hKF : 0 ≤ KF) (hCg : 0 ≤ Cg) (hh1 : 1 ≤ h) (ha1 : 1 ≤ a) (hb0 : 0 ≤ b)
    (hZ : a ^ 14 * h ^ (2e-6 : ℝ) * b ≤ 2 * h ^ (-0.24 : ℝ)) (hη : 0 ≤ η) (hτη : (τ + η) * h ^ 2 ≤ 1)
    (hτad : (τ + ad) * h ^ 2 ≤ a ^ 10) (hvw : cf / 2 ≤ vw) (hb₁0 : 0 ≤ bnd₁) (hb₁ : bnd₁ ≤ 2 * C₁ * √Cd * a ^ 4 * b)
    (hbC : bndC ≤ 2 * C * √Cd * a ^ 4 * b) (hd0 : 0 ≤ d) (hd : d ≤ a * b)
    (hSt : St ≤ 972 * C₂ * h ^ (2e-6 : ℝ) * bndC + tailConst C₂ Cg * h⁻¹) :
    feedErr τ η ad vw (h ^ 2 * bnd₁) d St St KF ≤ errConst C₁ C C₂ Cd cf KF Cg * h ^ (-0.24 : ℝ) := by
  have h0 : 0 < h := by linarith
  have hs1 : 1 ≤ √Cd := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCd
  have hp1 : 1 ≤ h ^ (2e-6 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
  set Z : ℝ := a ^ 14 * h ^ (2e-6 : ℝ) * b with hZd
  have ha4 : a ^ 4 * b ≤ Z := by
    have : a ^ 4 ≤ a ^ 14 := pow_le_pow_right₀ ha1 (by norm_num)
    have : a ^ 4 ≤ a ^ 14 * h ^ (2e-6 : ℝ) := this.trans (le_mul_of_one_le_right (by positivity) hp1)
    rw [hZd]; exact mul_le_mul_of_nonneg_right this hb0
  have ha14 : a ^ 10 * (a ^ 4 * b) ≤ Z := by
    rw [hZd, ← mul_assoc, ← pow_add]
    calc a ^ (10 + 4) * b = a ^ 14 * 1 * b := by norm_num
      _ ≤ _ := by gcongr
  have hab : a * b ≤ Z := (mul_le_mul_of_nonneg_right (le_self_pow₀ ha1 (by norm_num)) hb0).trans ha4
  have hZ0 : 0 ≤ Z := by positivity
  set B : ℝ := (2 * C₁ * √Cd + 1) * Z with hBd
  have hb₁Z : bnd₁ ≤ 2 * C₁ * √Cd * Z := by
    calc bnd₁ ≤ 2 * C₁ * √Cd * (a ^ 4 * b) := by rw [← mul_assoc]; exact hb₁
      _ ≤ _ := by gcongr
  have hBe : B = 2 * C₁ * √Cd * Z + Z := by rw [hBd]; ring
  have hBZ : 2 * C₁ * √Cd * Z ≤ B := by rw [hBe]; linarith
  have hτ0 : τ * h ^ 2 ≤ 1 := by nlinarith [sq_nonneg h]
  have t1 : (τ + η) * (h ^ 2 * bnd₁) ≤ B := by
    calc (τ + η) * (h ^ 2 * bnd₁) = ((τ + η) * h ^ 2) * bnd₁ := by ring
      _ ≤ 1 * bnd₁ := mul_le_mul_of_nonneg_right hτη hb₁0
      _ ≤ B := by linarith
  have t7 : τ * (h ^ 2 * bnd₁) ≤ B := by
    calc τ * (h ^ 2 * bnd₁) = (τ * h ^ 2) * bnd₁ := by ring
      _ ≤ 1 * bnd₁ := mul_le_mul_of_nonneg_right hτ0 hb₁0
      _ ≤ B := by linarith
  have t3 : (τ + ad) * (h ^ 2 * bnd₁) ≤ B := by
    calc (τ + ad) * (h ^ 2 * bnd₁) = ((τ + ad) * h ^ 2) * bnd₁ := by ring
      _ ≤ a ^ 10 * (2 * C₁ * √Cd * a ^ 4 * b) := mul_le_mul hτad hb₁ hb₁0 (by positivity)
      _ = 2 * C₁ * √Cd * (a ^ 10 * (a ^ 4 * b)) := by ring
      _ ≤ 2 * C₁ * √Cd * Z := by gcongr
      _ ≤ B := hBZ
  have tdB : d ≤ B := hd.trans (hab.trans (by rw [hBe]; linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC₁) (Real.sqrt_nonneg Cd)) hZ0]))
  have hS : St ≤ 3888 / 2 * C₂ * C * √Cd * Z + tailConst C₂ Cg * h⁻¹ := by
    refine hSt.trans (add_le_add ?_ le_rfl)
    calc 972 * C₂ * h ^ (2e-6 : ℝ) * bndC ≤ 972 * C₂ * h ^ (2e-6 : ℝ) * (2 * C * √Cd * a ^ 4 * b) := by gcongr
      _ = 1944 * C₂ * C * √Cd * (a ^ 4 * h ^ (2e-6 : ℝ) * b) := by ring
      _ ≤ 1944 * C₂ * C * √Cd * Z := by
          rw [hZd]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hb0) (by positivity)
      _ = _ := by ring
  have hE := feedErr_le_of hKF hcf hd0 t1 t3 t7 tdB hvw hS
  have hinv : h⁻¹ ≤ h ^ (-0.24 : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  have hT : 0 ≤ tailConst C₂ Cg := by rw [tailConst]; positivity
  have hK : 0 ≤ 3 + 3 * KF ^ 3 + 2 / cf := by positivity
  have hZh : Z ≤ 2 * h ^ (-0.24 : ℝ) := hZ
  have hc1 : 0 ≤ (3 + 3 * KF ^ 3 + 2 / cf) * (2 * C₁ * √Cd + 1) := by positivity
  have hc2 : 0 ≤ 3888 * (C₂ * C * √Cd) := by positivity
  have hc3 : 0 ≤ 2 * tailConst C₂ Cg := by positivity
  calc _ ≤ (3 + 3 * KF ^ 3 + 2 / cf) * B + 2 * (3888 / 2 * C₂ * C * √Cd * Z + tailConst C₂ Cg * h⁻¹) := hE
    _ = (3 + 3 * KF ^ 3 + 2 / cf) * (2 * C₁ * √Cd + 1) * Z + 3888 * (C₂ * C * √Cd) * Z +
        2 * tailConst C₂ Cg * h⁻¹ := by rw [hBd]; ring
    _ ≤ (3 + 3 * KF ^ 3 + 2 / cf) * (2 * C₁ * √Cd + 1) * (2 * h ^ (-0.24 : ℝ)) +
        3888 * (C₂ * C * √Cd) * (2 * h ^ (-0.24 : ℝ)) + 2 * tailConst C₂ Cg * h ^ (-0.24 : ℝ) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hZh hc1) (mul_le_mul_of_nonneg_left hZh hc2))
          (mul_le_mul_of_nonneg_left hinv hc3)
    _ = _ := by rw [errConst]; ring

end QD.FContinuation
