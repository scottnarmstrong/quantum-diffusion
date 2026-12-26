module

public import QD.Proofs.FContinuation.BFeedNum

/-!
# Proposition 11.5, part (b): the blocks and radii of Step 2, and the bound of Step 2 with them

proof of Proposition 11.5 ("Partition `Λ` into boxes with sides comparable to `n'`"). With `R₁ = ⌈n'/100⌉`,
`R₂ = max R₁ ⌈n''/100⌉` (`n' = h^{1+10⁻⁶}`, `n'' = h⁷`) and the side `L = ⌈h⌉ + R₁`, for `h ≥ 1`: `R₁ < L` (so the first overlap
is `27`), `h ≤ L + 2R₁`, `((L + 2R₁)/h)² ≤ 36h^{2·10⁻⁶}` and `L, R₂, L + 2R₂ ≤ 8h⁷` (`radii_facts`). Then `step2Bound` is at most
`972 C₂ h^{2·10⁻⁶} β + 608 C₂ Y¹¹ δ₁ + (108 C₂ + 4G) X⁴ δ₂` for `L + 2R₂ ≤ Y`, `|Λ| ≤ X`, `K_g ≤ GX` (`st_le`), and the
tails are `δ ≤ 46 Y¹² ε` (`delta_le`).
-/

@[expose] public section

namespace QD.FContinuation

/-- **The blocks and radii of Step 2.** -/
lemma radii_facts {h : ℝ} (hh : 1 ≤ h) :
    let R₁ : ℕ := ⌈M7.radiusNear h / 100⌉₊
    let R₂ : ℕ := max R₁ ⌈M7.radiusFar h / 100⌉₊
    let L : ℕ := ⌈h⌉₊ + R₁
    0 < L ∧ R₁ < L ∧ R₁ ≤ R₂ ∧ M7.radiusNear h / 100 ≤ R₁ ∧ M7.radiusFar h / 100 ≤ R₂ ∧ h ≤ (L : ℝ) + 2 * R₁ ∧
      (((L : ℝ) + 2 * R₁) / h) ^ 2 ≤ 36 * h ^ (2e-6 : ℝ) ∧ (L : ℝ) ≤ 8 * h ^ 7 ∧ (R₂ : ℝ) ≤ 8 * h ^ 7 ∧
      (L : ℝ) + 2 * R₂ ≤ 8 * h ^ 7 := by
  intro R₁ R₂ L
  have h0 : 0 < h := by linarith
  have hc1 : 1 ≤ ⌈h⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcl : (⌈h⌉₊ : ℝ) < h + 1 := Nat.ceil_lt_add_one h0.le
  have hcg : h ≤ (⌈h⌉₊ : ℝ) := Nat.le_ceil h
  set p : ℝ := h ^ ((1 : ℝ) + (10 : ℝ) ^ (-6 : ℤ)) with hp
  have hpn : M7.radiusNear h = p := rfl
  have hp1 : h ≤ p := by
    conv_lhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hp2 : p ≤ h ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hf : M7.radiusFar h = h ^ 7 := by rw [M7.radiusFar, ← Real.rpow_natCast]; norm_num
  have hR₁ : (R₁ : ℝ) < p / 100 + 1 := by rw [← hpn]; exact Nat.ceil_lt_add_one (by rw [hpn]; positivity)
  have hR₁' : M7.radiusNear h / 100 ≤ R₁ := Nat.le_ceil _
  have hRf : (⌈M7.radiusFar h / 100⌉₊ : ℝ) < h ^ 7 / 100 + 1 := by
    rw [← hf]; exact Nat.ceil_lt_add_one (by rw [hf]; positivity)
  have h27 : h ^ 2 ≤ h ^ 7 := pow_le_pow_right₀ hh (by norm_num)
  have h17 : 1 ≤ h ^ 7 := one_le_pow₀ hh
  have hR₂ : (R₂ : ℝ) ≤ 2 * h ^ 7 := by
    rcases le_total R₁ ⌈M7.radiusFar h / 100⌉₊ with hle | hle
    · rw [show R₂ = ⌈M7.radiusFar h / 100⌉₊ from max_eq_right hle]; linarith
    · rw [show R₂ = R₁ from max_eq_left hle]; linarith
  have hL : (L : ℝ) = ⌈h⌉₊ + R₁ := by push_cast [L]; rfl
  have hR₁0 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have hpe : p ^ 2 = h ^ 2 * h ^ (2e-6 : ℝ) := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_natCast, ← Real.rpow_add h0]
    norm_num
  refine ⟨by omega, by omega, le_max_left _ _, hR₁', ?_, by rw [hL]; linarith, ?_, by rw [hL]; nlinarith,
    by linarith, by rw [hL]; nlinarith⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right R₁ _)
  · have h1 : (L : ℝ) + 2 * R₁ ≤ 6 * p := by rw [hL]; nlinarith
    have h2 : ((L : ℝ) + 2 * R₁) / h ≤ 6 * p / h := div_le_div_of_nonneg_right h1 h0.le
    have h3 : 0 ≤ ((L : ℝ) + 2 * R₁) / h := by positivity
    calc (((L : ℝ) + 2 * R₁) / h) ^ 2 ≤ (6 * p / h) ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ = 36 * (p ^ 2 / h ^ 2) := by ring
      _ = 36 * h ^ (2e-6 : ℝ) := by rw [hpe]; field_simp

/-- The first overlap is `27` when `R₁ < L`. -/
lemma overlap_one {L R₁ : ℕ} (h : R₁ < L) : (((2 * (R₁ / L + 1) + 1) ^ 3 : ℕ) : ℝ) = 27 := by
  rw [Nat.div_eq_of_lt h]; norm_num

/-- The second overlap is at most `125 Y³` when `R₂ ≤ Y`, `1 ≤ Y`. -/
lemma overlap_two {L R₂ : ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hR : (R₂ : ℝ) ≤ Y) :
    (((2 * (R₂ / L + 1) + 1) ^ 3 : ℕ) : ℝ) ≤ 125 * Y ^ 3 := by
  have h1 : ((2 * (R₂ / L + 1) + 1 : ℕ) : ℝ) ≤ 5 * Y := by
    have : R₂ / L ≤ R₂ := Nat.div_le_self _ _
    have : ((R₂ / L : ℕ) : ℝ) ≤ R₂ := by exact_mod_cast this
    push_cast
    linarith
  calc (((2 * (R₂ / L + 1) + 1) ^ 3 : ℕ) : ℝ) = ((2 * (R₂ / L + 1) + 1 : ℕ) : ℝ) ^ 3 := by push_cast; ring
    _ ≤ (5 * Y) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    _ = 125 * Y ^ 3 := by ring

/-- **The bound of Step 2 with the blocks of `radii_facts`.** -/
lemma st_le {C₂ h Kg N β δ₁ δ₂ Y X G : ℝ} {L R₁ R₂ : ℕ} (hC₂ : 0 ≤ C₂) (hh : 1 ≤ h) (hRL : R₁ < L) (hR : R₁ ≤ R₂)
    (hq₁ : (((L : ℝ) + 2 * R₁) / h) ^ 2 ≤ 36 * h ^ (2e-6 : ℝ)) (hY : 1 ≤ Y) (hLY : (L : ℝ) + 2 * R₂ ≤ Y)
    (hR₂Y : (R₂ : ℝ) ≤ Y) (hX : Y ≤ X) (hN : 0 ≤ N) (hNX : N ≤ X) (hKg : 0 ≤ Kg) (hKgX : Kg ≤ G * X)
    (hβ : 0 ≤ β) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    step2Bound C₂ h L R₁ R₂ Kg N β δ₁ δ₂ ≤
      972 * C₂ * h ^ (2e-6 : ℝ) * β + 608 * C₂ * Y ^ 11 * δ₁ + (108 * C₂ + 4 * G) * X ^ 4 * δ₂ := by
  have h0 : 0 < h := by linarith
  have hR' : (R₁ : ℝ) ≤ R₂ := by exact_mod_cast hR
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hq₂ : ((L : ℝ) + 2 * R₂) / h ≤ Y := (div_le_self (by positivity) hh).trans hLY
  have hq₁Y : ((L : ℝ) + 2 * R₁) / h ≤ Y := (div_le_self (by positivity) hh).trans (by linarith)
  have hq0 : 0 ≤ ((L : ℝ) + 2 * R₁) / h := by positivity
  have hq0' : 0 ≤ ((L : ℝ) + 2 * R₂) / h := by positivity
  have hV : (((L : ℝ) + 2 * R₂) ^ 3) ^ 2 ≤ Y ^ 6 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) hLY 6
  have hm₂ := overlap_two (L := L) hY hR₂Y
  rw [step2Bound, overlap_one hRL]
  have hq₁sq : (((L : ℝ) + 2 * R₁) / h) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hq0 hq₁Y 2
  have hq₁X : (((L : ℝ) + 2 * R₁) / h) ^ 2 ≤ X ^ 2 := hq₁sq.trans (pow_le_pow_left₀ (by linarith) hX 2)
  have hq₂sq : (((L : ℝ) + 2 * R₂) / h) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hq0' hq₂ 2
  have hN2 : N ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hN hNX 2
  have hY0 : 0 ≤ Y := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hY8 : Y ^ 8 ≤ Y ^ 11 := pow_le_pow_right₀ hY (by norm_num)
  have t1 : C₂ * 27 * (((L : ℝ) + 2 * R₁) / h) ^ 2 * β ≤ 972 * C₂ * h ^ (2e-6 : ℝ) * β := by
    have := mul_le_mul_of_nonneg_left hq₁ (show 0 ≤ C₂ * 27 by positivity)
    nlinarith
  have t2 : C₂ * 27 * (((L : ℝ) + 2 * R₁) / h) ^ 2 * (4 * ((((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * δ₁)) ≤
      108 * C₂ * Y ^ 11 * δ₁ := by
    calc _ ≤ C₂ * 27 * Y ^ 2 * (4 * (Y ^ 6 * δ₁)) := by gcongr
      _ = 108 * C₂ * Y ^ 8 * δ₁ := by ring
      _ ≤ _ := by gcongr
  have t3 : C₂ * 27 * (((L : ℝ) + 2 * R₁) / h) ^ 2 * (4 * (N ^ 2 * δ₂)) ≤ 108 * C₂ * X ^ 4 * δ₂ := by
    calc _ ≤ C₂ * 27 * X ^ 2 * (4 * (X ^ 2 * δ₂)) := by gcongr
      _ = _ := by ring
  have t4 : C₂ * (((2 * (R₂ / L + 1) + 1) ^ 3 : ℕ) : ℝ) * (((L : ℝ) + 2 * R₂) / h) ^ 2 *
      (4 * ((((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * δ₁)) ≤ 500 * C₂ * Y ^ 11 * δ₁ := by
    calc _ ≤ C₂ * (125 * Y ^ 3) * Y ^ 2 * (4 * (Y ^ 6 * δ₁)) := by gcongr
      _ = _ := by ring
  have t5 : Kg * (N * (4 * (N ^ 2 * δ₂))) ≤ 4 * G * X ^ 4 * δ₂ := by
    have hGX : 0 ≤ G * X := hKg.trans hKgX
    calc _ ≤ (G * X) * (X * (4 * (X ^ 2 * δ₂))) := by gcongr
      _ = _ := by ring
  linarith

/-- **The tail of a region**: `δ = 2(u + 4L³ε s)` with `u = √(2wv)`, `v = 4L³(2M²)V²ε² + ε²` is at most `46 Y¹² ε`. -/
lemma delta_le {L M V w ε s Y : ℝ} (hY : 1 ≤ Y) (hL : 0 ≤ L) (hLY : L ≤ Y) (hM : 0 ≤ M) (hMY : M ≤ Y) (hV : 0 ≤ V)
    (hVY : V ≤ Y ^ 3) (hw : 0 ≤ w) (hwY : w ≤ Y) (hε : 0 ≤ ε) (hs : s ≤ 1) :
    2 * (√(2 * w * (4 * L ^ 3 * (2 * M ^ 2) * V ^ 2 * ε ^ 2 + ε ^ 2)) + 4 * L ^ 3 * ε * s) ≤ 46 * Y ^ 12 * ε := by
  have hP : 0 ≤ 4 * L ^ 3 * (2 * M ^ 2) * V ^ 2 := by positivity
  have hu := thr_le hw hP hε
  have hY0 : 0 ≤ Y := by linarith
  have hPY : 4 * L ^ 3 * (2 * M ^ 2) * V ^ 2 + 1 ≤ 9 * Y ^ 11 := by
    have h1 : L ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hL hLY 3
    have h2 : M ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hM hMY 2
    have h3 : V ^ 2 ≤ (Y ^ 3) ^ 2 := pow_le_pow_left₀ hV hVY 2
    have h4 : 1 ≤ Y ^ 11 := one_le_pow₀ hY
    calc 4 * L ^ 3 * (2 * M ^ 2) * V ^ 2 + 1 ≤ 4 * Y ^ 3 * (2 * Y ^ 2) * (Y ^ 3) ^ 2 + 1 := by gcongr
      _ = 8 * Y ^ 11 + 1 := by ring
      _ ≤ _ := by linarith
  have hthr : 1 + 2 * w * (4 * L ^ 3 * (2 * M ^ 2) * V ^ 2 + 1) ≤ 19 * Y ^ 12 := by
    have h4 : 1 ≤ Y ^ 12 := one_le_pow₀ hY
    have : 2 * w * (4 * L ^ 3 * (2 * M ^ 2) * V ^ 2 + 1) ≤ 2 * Y * (9 * Y ^ 11) := by gcongr
    nlinarith
  have hLs : 4 * L ^ 3 * ε * s ≤ 4 * Y ^ 12 * ε := by
    have h1 : L ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hL hLY 3
    have h2 : Y ^ 3 ≤ Y ^ 12 := pow_le_pow_right₀ hY (by norm_num)
    have : 0 ≤ 4 * L ^ 3 * ε := by positivity
    rcases le_total 0 s with hs0 | hs0
    · nlinarith
    · nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Y ^ 12) hε]
  have hu' : √(2 * w * (4 * L ^ 3 * (2 * M ^ 2) * V ^ 2 * ε ^ 2 + ε ^ 2)) ≤ 19 * Y ^ 12 * ε :=
    hu.trans (mul_le_mul_of_nonneg_right hthr hε)
  linarith

end QD.FContinuation
