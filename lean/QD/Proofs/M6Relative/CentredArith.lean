module

public import QD.Proofs.M6Relative.CentredPathRun

/-!
# Lemma 10.7 for `C°_{τ'}`: the run bound is `O(M^{-0.516})` (proof of Lemma 10.7)

"With cells of side `ℓ ≈ h₀M^{0.002}` … the error is `uM^{-1}·M^{0.004} = M^{-0.516}`." The bound `circRunBound` of `circ_horizon`
with `u = M^{0.48}`, `ℓ = ⌈h₀M^{0.002}⌉₊`, `D₁ ≤ ℓ` (so `m₁ ≤ 125`, `n₁ ≤ 3ℓ`), `Y = ℓ + 2D₂ ≤ K₂M^{E₂}`, the precisions
`p₁ = 4 + 14E₂` and `p₂ = 17 + 3b`: `circRunBound ≤ B·M^{-0.516}` (`circ_runBound_le`), with `B` depending on `C_r`, the uncut
constants at `c₀ ≤ Im m`, `K₀` and `K₂` only.
-/

@[expose] public section

namespace QD.M6Relative

/-- The constant of the uncut variance: `circVar c K₀ h M = (circVK c K₀ · h/M)²`. -/
noncomputable def circVK (c K₀ : ℝ) : ℝ := 4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64) * (2 * K₀))

/-- The constant of the uncut drift: `circDrift c K₀ h M = circDK c K₀ · (h/M)²`. -/
noncomputable def circDK (c K₀ : ℝ) : ℝ :=
  4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64 + 384 * (2 * K₀)) * (2 * K₀)) + 3 * (301 + c⁻¹) * ((c⁻¹ + 64) * (2 * K₀)) ^ 2

lemma circVar_eq (c K₀ h : ℝ) (M : ℕ) : circVar c K₀ h M = (circVK c K₀ * (h / M)) ^ 2 := rfl

lemma circDrift_eq (c K₀ h : ℝ) (M : ℕ) : circDrift c K₀ h M = circDK c K₀ * (h / M) ^ 2 := rfl

lemma circVK_le {c c₀ K₀ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hK : 0 ≤ K₀) : circVK c K₀ ≤ circVK c₀ K₀ := by
  have h1 : c⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hc
  have h0 : 0 ≤ c⁻¹ := inv_nonneg.2 (hc₀.le.trans hc)
  unfold circVK
  gcongr

lemma circDK_le {c c₀ K₀ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hK : 0 ≤ K₀) : circDK c K₀ ≤ circDK c₀ K₀ := by
  have h1 : c⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hc
  have h0 : 0 ≤ c⁻¹ := inv_nonneg.2 (hc₀.le.trans hc)
  unfold circDK
  gcongr

/-- The side of the cells `ℓ = ⌈h₀M^{0.002}⌉₊`: `0 < ℓ`, `h₀ ≤ ℓ ≤ 3h₀M^{0.002}`. -/
lemma cellSide_facts {h₀ M : ℝ} (hh : 1 / 2 ≤ h₀) (hM : 1 ≤ M) :
    0 < ⌈h₀ * M ^ (0.002 : ℝ)⌉₊ ∧ h₀ ≤ ⌈h₀ * M ^ (0.002 : ℝ)⌉₊ ∧
      (⌈h₀ * M ^ (0.002 : ℝ)⌉₊ : ℝ) ≤ 3 * h₀ * M ^ (0.002 : ℝ) := by
  have h1 : 1 ≤ M ^ (0.002 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have h2 : h₀ ≤ h₀ * M ^ (0.002 : ℝ) := le_mul_of_one_le_right (by linarith) h1
  have h3 := Nat.le_ceil (h₀ * M ^ (0.002 : ℝ))
  have h4 := Nat.ceil_lt_add_one (show 0 ≤ h₀ * M ^ (0.002 : ℝ) by linarith)
  refine ⟨Nat.ceil_pos.2 (by linarith), h2.trans h3, ?_⟩
  linarith

/-- The cut increments: `u√(δa) + d·dt ≤ 18M²ℓ³X` for the cut coefficients at precision `X`. -/
lemma circ_incr_cut_le {u δs dt M ℓ X : ℝ} (hM : 1 ≤ M) (hu : u ≤ M) (hδ : δs ≤ 1) (hdt : dt ≤ 1) (hℓ : 1 ≤ ℓ) (hX : 0 ≤ X) :
    incr u δs (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * X) ^ 2) (4 * ℓ ^ 3 * (2 * X)) dt ≤ 18 * M ^ 2 * ℓ ^ 3 * X := by
  unfold incr
  have hℓ3 : ℓ ^ 3 ≤ ℓ ^ 6 := pow_le_pow_right₀ hℓ (by norm_num)
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hmx : M ^ 2 * X ^ 2 * ℓ ^ 3 ≤ M ^ 2 * X ^ 2 * ℓ ^ 6 := mul_le_mul_of_nonneg_left hℓ3 (by positivity)
  have h0 : 0 ≤ 5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * X) ^ 2 := by positivity
  have ha : δs * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * X) ^ 2) ≤ (10 * M * ℓ ^ 3 * X) ^ 2 := by
    have h1 : δs * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * X) ^ 2) ≤ 1 * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * X) ^ 2) :=
      mul_le_mul_of_nonneg_right hδ h0
    nlinarith
  have hs : √(δs * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * X) ^ 2)) ≤ 10 * M * ℓ ^ 3 * X := by
    have := Real.sqrt_le_sqrt ha
    rwa [Real.sqrt_sq (by positivity)] at this
  have hℓ0 : 0 ≤ ℓ ^ 3 * X := by positivity
  have e1 : u * √(δs * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * X) ^ 2)) ≤ M * (10 * M * ℓ ^ 3 * X) :=
    mul_le_mul hu hs (Real.sqrt_nonneg _) (by linarith)
  have e2 : 4 * ℓ ^ 3 * (2 * X) * dt ≤ 4 * ℓ ^ 3 * (2 * X) * 1 := mul_le_mul_of_nonneg_left hdt (by positivity)
  have e3 : ℓ ^ 3 * X ≤ M ^ 2 * (ℓ ^ 3 * X) := le_mul_of_one_le_left hℓ0 hM2
  nlinarith

/-- The uncut increment: `u√(δ·circVar) + circDrift·dt ≤ (2V + 4D)M^{-0.52}` for `δh₀² ≤ 1`, `dt ≤ δ`, `u = M^{0.48}`. -/
lemma circ_incr_uncut_le {M : ℕ} {δs dt h₀ c K₀ : ℝ} (hM : 1 ≤ (M : ℝ)) (hh : 0 < h₀) (hδ : δs * h₀ ^ 2 ≤ 1)
    (hdt : dt ≤ δs) (hV : 0 ≤ circVK c K₀) (hD : 0 ≤ circDK c K₀) :
    incr ((M : ℝ) ^ (0.48 : ℝ)) δs (circVar c K₀ (2 * h₀) M) (circDrift c K₀ (2 * h₀) M) dt ≤
      (2 * circVK c K₀ + 4 * circDK c K₀) * (M : ℝ) ^ (-0.52 : ℝ) := by
  unfold incr
  rw [circVar_eq, circDrift_eq]
  have hM0 : (0 : ℝ) < M := by linarith
  set V := circVK c K₀
  set D := circDK c K₀
  have ha : δs * (V * (2 * h₀ / M)) ^ 2 ≤ (2 * V / M) ^ 2 := by
    have e : δs * (V * (2 * h₀ / M)) ^ 2 = (δs * h₀ ^ 2) * (2 * V / M) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_left (by positivity) hδ
  have hs : √(δs * (V * (2 * h₀ / M)) ^ 2) ≤ 2 * V / M := by
    have := Real.sqrt_le_sqrt ha
    rwa [Real.sqrt_sq (by positivity)] at this
  have hpow : (M : ℝ) ^ (0.48 : ℝ) / M = (M : ℝ) ^ (-0.52 : ℝ) := by
    rw [← Real.rpow_sub_one hM0.ne']
    norm_num
  have e1 : (M : ℝ) ^ (0.48 : ℝ) * √(δs * (V * (2 * h₀ / M)) ^ 2) ≤ 2 * V * (M : ℝ) ^ (-0.52 : ℝ) := by
    calc (M : ℝ) ^ (0.48 : ℝ) * √(δs * (V * (2 * h₀ / M)) ^ 2) ≤ (M : ℝ) ^ (0.48 : ℝ) * (2 * V / M) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * V * ((M : ℝ) ^ (0.48 : ℝ) / M) := by ring
      _ = _ := by rw [hpow]
  have hM2 : ((M : ℝ) ^ 2)⁻¹ ≤ (M : ℝ) ^ (-0.52 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hM0.le]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have e2 : D * (2 * h₀ / M) ^ 2 * dt ≤ 4 * D * ((M : ℝ) ^ 2)⁻¹ := by
    have e : D * (2 * h₀ / M) ^ 2 * dt = 4 * D * ((M : ℝ) ^ 2)⁻¹ * (dt * h₀ ^ 2) := by
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right hdt (by positivity)).trans hδ
  have e3 : 4 * D * ((M : ℝ) ^ 2)⁻¹ ≤ 4 * D * (M : ℝ) ^ (-0.52 : ℝ) := mul_le_mul_of_nonneg_left hM2 (by positivity)
  have e4 : (2 * V + 4 * D) * (M : ℝ) ^ (-0.52 : ℝ) = 2 * V * (M : ℝ) ^ (-0.52 : ℝ) + 4 * D * (M : ℝ) ^ (-0.52 : ℝ) := by
    ring
  rw [e4]
  linarith

/-- **The three parts of `circRunBound`**: the uncut part, the middle cut (`e₁`) and the outer cut (`e₂`). -/
lemma runBound_le_parts {Cr m₁ n₁ m₂ n₂ N₂ h₀ τ nn cβ cΛ ε₀ e₁ e₂ M W Y Kε : ℝ}
    (hCr : 0 ≤ Cr) (hM : 1 ≤ M) (hMW : M ≤ W) (hY : 1 ≤ Y) (hh₀ : 1 / 2 ≤ h₀)
    (hm₁0 : 0 ≤ m₁) (hm₁ : m₁ ≤ 125) (hn₁0 : 0 ≤ n₁) (hn₁ : n₁ ≤ 9 * h₀ * M ^ (0.002 : ℝ))
    (hm₂ : m₂ ≤ 27 * Y ^ 3) (hn₂0 : 0 ≤ n₂) (hn₂ : n₂ ≤ Y) (hN₂0 : 0 ≤ N₂) (hN₂ : N₂ ≤ Y ^ 3)
    (hτ : τ ≤ 1) (hnn0 : 0 ≤ nn) (hnn : nn ≤ W) (hcβ0 : 0 ≤ cβ) (hcβ : cβ ≤ W ^ 3) (hcΛ0 : 0 ≤ cΛ)
    (hcΛ : cΛ ≤ W ^ 3) (hε₀0 : 0 ≤ ε₀) (hε₀ : ε₀ ≤ Kε * M ^ (-0.52 : ℝ)) (he₁0 : 0 ≤ e₁)
    (he₂0 : 0 ≤ e₂) :
    circRunBound Cr m₁ n₁ m₂ n₂ N₂ h₀ τ nn cβ cΛ ε₀ e₁ e₂ ≤
      Cr * (10125 * Kε) * M ^ (-0.516 : ℝ) + Cr * 10233 * (M * Y ^ 11 * e₁) + Cr * 10127 * (W ^ 11 * e₂) := by
  have hh0 : 0 < h₀ := by linarith
  have hW : 1 ≤ W := hM.trans hMW
  have hp : (M ^ (0.002 : ℝ)) ^ 2 = M ^ (0.004 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hp' : M ^ (0.004 : ℝ) ≤ M := by
    conv_rhs => rw [← Real.rpow_one M]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hp0 : 0 ≤ M ^ (0.004 : ℝ) := by positivity
  have hR : (n₁ / h₀) ^ 2 ≤ 81 * M ^ (0.004 : ℝ) := by
    have h1 : n₁ / h₀ ≤ 9 * M ^ (0.002 : ℝ) := by
      rw [div_le_iff₀ hh0]
      linarith
    have h2 := pow_le_pow_left₀ (div_nonneg hn₁0 hh0.le) h1 2
    rw [mul_pow, hp, show (9 : ℝ) ^ 2 = 81 by norm_num] at h2
    exact h2
  have hR2 : (n₂ / h₀) ^ 2 ≤ 4 * Y ^ 2 := by
    have h1 : n₂ / h₀ ≤ 2 * Y := by
      rw [div_le_iff₀ hh0]
      nlinarith
    have h2 := pow_le_pow_left₀ (div_nonneg hn₂0 hh0.le) h1 2
    linarith
  set A₁ := m₁ * (n₁ / h₀) ^ 2 with hA₁
  set A₂ := m₂ * (n₂ / h₀) ^ 2 with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₁ : A₁ ≤ 10125 * M ^ (0.004 : ℝ) := by
    have := mul_le_mul hm₁ hR (by positivity) (by norm_num)
    linarith
  have hA₂ : A₂ ≤ 108 * Y ^ 5 := by
    have := mul_le_mul hm₂ hR2 (by positivity) (by positivity)
    linarith
  have e : circRunBound Cr m₁ n₁ m₂ n₂ N₂ h₀ τ nn cβ cΛ ε₀ e₁ e₂ =
      Cr * (A₁ * ε₀) + Cr * ((A₁ + A₂) * (N₂ ^ 2 * e₁)) + Cr * ((A₁ + (1 + τ * nn ^ 2)) * (cβ * cΛ ^ 2 * e₂)) := by
    unfold circRunBound
    ring
  rw [e]
  have hY5 : Y ^ 5 ≤ Y ^ 11 := pow_le_pow_right₀ hY (by norm_num)
  have hY6 : Y ^ 6 ≤ Y ^ 11 := pow_le_pow_right₀ hY (by norm_num)
  have hW9 : W ^ 9 ≤ W ^ 11 := pow_le_pow_right₀ hW (by norm_num)
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ hW
  have hMW2 : M ≤ W ^ 2 := hMW.trans (le_self_pow₀ hW (by norm_num))
  -- the uncut part
  have t1 : A₁ * ε₀ ≤ 10125 * Kε * M ^ (-0.516 : ℝ) := by
    have h1 := mul_le_mul hA₁ hε₀ hε₀0 (by positivity)
    have h2 : M ^ (0.004 : ℝ) * M ^ (-0.52 : ℝ) = M ^ (-0.516 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    calc A₁ * ε₀ ≤ 10125 * M ^ (0.004 : ℝ) * (Kε * M ^ (-0.52 : ℝ)) := h1
      _ = 10125 * Kε * (M ^ (0.004 : ℝ) * M ^ (-0.52 : ℝ)) := by ring
      _ = _ := by rw [h2]
  -- the middle cut
  have t2 : (A₁ + A₂) * (N₂ ^ 2 * e₁) ≤ 10233 * (M * Y ^ 11 * e₁) := by
    have hN : N₂ ^ 2 ≤ Y ^ 6 := by
      have := pow_le_pow_left₀ hN₂0 hN₂ 2
      rw [← pow_mul] at this
      exact this
    have h1 : A₁ + A₂ ≤ 10125 * M + 108 * Y ^ 5 := by linarith
    have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_right hN he₁0) (by positivity) (by positivity)
    refine h2.trans ?_
    have h3 : (10125 * M + 108 * Y ^ 5) * Y ^ 6 ≤ 10233 * (M * Y ^ 11) := by
      have h4 : M * Y ^ 6 ≤ M * Y ^ 11 := mul_le_mul_of_nonneg_left hY6 (by linarith)
      have h5 : Y ^ 11 ≤ M * Y ^ 11 := le_mul_of_one_le_left (by positivity) hM
      linarith
    have := mul_le_mul_of_nonneg_right h3 he₁0
    linarith
  -- the outer cut
  have t3 : (A₁ + (1 + τ * nn ^ 2)) * (cβ * cΛ ^ 2 * e₂) ≤ 10127 * (W ^ 11 * e₂) := by
    have hnn2 : τ * nn ^ 2 ≤ W ^ 2 := by
      have := pow_le_pow_left₀ hnn0 hnn 2
      have h3 : τ * nn ^ 2 ≤ 1 * nn ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg nn)
      linarith
    have h1 : A₁ + (1 + τ * nn ^ 2) ≤ 10127 * W ^ 2 := by linarith
    have hc : cβ * cΛ ^ 2 ≤ W ^ 9 := by
      have h2 := pow_le_pow_left₀ hcΛ0 hcΛ 2
      have h3 := mul_le_mul hcβ h2 (by positivity) (by positivity)
      rw [← pow_mul, ← pow_add] at h3
      exact h3
    have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_right hc he₂0) (by positivity) (by positivity)
    refine h2.trans ?_
    have e5 : 10127 * W ^ 2 * (W ^ 9 * e₂) = 10127 * (W ^ 11 * e₂) := by ring
    rw [e5]
  have := mul_le_mul_of_nonneg_left t1 hCr
  have := mul_le_mul_of_nonneg_left t2 hCr
  have := mul_le_mul_of_nonneg_left t3 hCr
  linarith

/-- Exponents add: `X^a X^b X^c X^d ≤ X^e` for `X ≥ 1`, `a + b + c + d ≤ e`. -/
lemma rpow_four_le {X a b c d e : ℝ} (hX : 1 ≤ X) (h : a + b + c + d ≤ e) :
    X ^ a * X ^ b * X ^ c * X ^ d ≤ X ^ e := by
  have hX0 : 0 < X := by linarith
  rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
  exact Real.rpow_le_rpow_of_exponent_le hX h

/-- The constant of the run bound. -/
noncomputable def circB (Cr c₀ K₀ K₂ : ℝ) : ℝ :=
  Cr * (10125 * (2 * circVK c₀ K₀ + 4 * circDK c₀ K₀)) + Cr * 10233 * (18 * K₂ ^ 14) + Cr * 10127 * 486

/-- The middle cut: `M Y¹¹ e₁ ≤ 18K₂¹⁴M^{-0.516}` for `Y ≤ K₂M^{E₂}`, `p₁ ≥ 4 + 14E₂`. -/
lemma middle_cut_le {M Y ℓ K₂ E₂ p₁ e₁ : ℝ} (hM : 1 ≤ M) (hℓ : ℓ ≤ Y) (hℓ1 : 1 ≤ ℓ) (hY : Y ≤ K₂ * M ^ E₂)
    (hp₁ : 4 + 14 * E₂ ≤ p₁) (he₁ : e₁ ≤ 18 * M ^ 2 * ℓ ^ 3 * M ^ (-p₁)) :
    M * Y ^ 11 * e₁ ≤ 18 * K₂ ^ 14 * M ^ (-0.516 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hY1 : 1 ≤ Y := hℓ1.trans hℓ
  have hK0 : 0 ≤ K₂ * M ^ E₂ := by linarith
  have h1 : M * Y ^ 11 * e₁ ≤ M * Y ^ 11 * (18 * M ^ 2 * ℓ ^ 3 * M ^ (-p₁)) :=
    mul_le_mul_of_nonneg_left he₁ (by positivity)
  have h2 : M * Y ^ 11 * (18 * M ^ 2 * ℓ ^ 3 * M ^ (-p₁)) ≤ 18 * (M ^ 3 * Y ^ 14 * M ^ (-p₁)) := by
    have h3 : ℓ ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by linarith) hℓ 3
    have h4 : M * Y ^ 11 * (18 * M ^ 2 * ℓ ^ 3 * M ^ (-p₁)) = 18 * (M ^ 3 * Y ^ 11 * M ^ (-p₁)) * ℓ ^ 3 := by ring
    have h5 : 18 * (M ^ 3 * Y ^ 14 * M ^ (-p₁)) = 18 * (M ^ 3 * Y ^ 11 * M ^ (-p₁)) * Y ^ 3 := by ring
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : Y ^ 14 ≤ K₂ ^ 14 * M ^ (E₂ * 14) := by
    have := pow_le_pow_left₀ (by linarith) hY 14
    rwa [mul_pow, ← Real.rpow_mul_natCast hM0.le, Nat.cast_ofNat] at this
  have h7 : M ^ 3 * Y ^ 14 * M ^ (-p₁) ≤ K₂ ^ 14 * (M ^ (3 : ℝ) * M ^ (E₂ * 14) * M ^ (-p₁) * M ^ (0 : ℝ)) := by
    rw [Real.rpow_zero, mul_one, show M ^ (3 : ℝ) = M ^ 3 by norm_cast]
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ M ^ 3 by positivity)
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ M ^ (-p₁) by positivity)
    linarith
  have h8 : M ^ (3 : ℝ) * M ^ (E₂ * 14) * M ^ (-p₁) * M ^ (0 : ℝ) ≤ M ^ (-0.516 : ℝ) :=
    rpow_four_le hM (by linarith)
  have h9 : 0 ≤ K₂ ^ 14 := by
    have : 0 ≤ K₂ := by
      by_contra hk
      have : K₂ * M ^ E₂ < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    positivity
  have := mul_le_mul_of_nonneg_left h8 h9
  linarith

/-- The outer cut: `W¹¹ e₂ ≤ 486M^{-0.516}` for `ℓ ≤ 3M^{b+1}`, `p₂ ≥ 17 + 3b`, `M ≤ W`. -/
lemma outer_cut_le {M W ℓ b p₂ e₂ : ℝ} (hM : 1 ≤ M) (hMW : M ≤ W) (hb : 0 ≤ b) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 3 * M ^ (b + 1)) (hp₂ : 17 + 3 * b ≤ p₂) (he₂ : e₂ ≤ 18 * M ^ 2 * ℓ ^ 3 * W ^ (-p₂)) :
    W ^ 11 * e₂ ≤ 486 * M ^ (-0.516 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hW : 1 ≤ W := hM.trans hMW
  have hW0 : 0 < W := by linarith
  have h1 : ℓ ^ 3 ≤ 27 * W ^ ((b + 1) * 3) := by
    have h2 := pow_le_pow_left₀ hℓ0 hℓ 3
    rw [mul_pow, ← Real.rpow_mul_natCast hM0.le, Nat.cast_ofNat] at h2
    have h3 : M ^ ((b + 1) * 3) ≤ W ^ ((b + 1) * 3) := Real.rpow_le_rpow hM0.le hMW (by positivity)
    linarith
  have hM2 : M ^ 2 ≤ W ^ (2 : ℝ) := by
    rw [show W ^ (2 : ℝ) = W ^ 2 by norm_cast]
    exact pow_le_pow_left₀ hM0.le hMW 2
  have h4 : W ^ 11 * e₂ ≤ 486 * (W ^ (11 : ℝ) * W ^ (2 : ℝ) * W ^ ((b + 1) * 3) * W ^ (-p₂)) := by
    rw [show W ^ (11 : ℝ) = W ^ 11 by norm_cast]
    have h5 : M ^ 2 * ℓ ^ 3 ≤ W ^ (2 : ℝ) * (27 * W ^ ((b + 1) * 3)) :=
      mul_le_mul hM2 h1 (by positivity) (by positivity)
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ W ^ (-p₂) by positivity)
    have h7 := mul_le_mul_of_nonneg_left he₂ (show 0 ≤ W ^ 11 by positivity)
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 18 * W ^ 11 by positivity)
    nlinarith
  have h9 : W ^ (11 : ℝ) * W ^ (2 : ℝ) * W ^ ((b + 1) * 3) * W ^ (-p₂) ≤ W ^ (-1 : ℝ) := rpow_four_le hW (by linarith)
  have h10 : W ^ (-1 : ℝ) ≤ M ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    exact inv_anti₀ hM0 hMW
  have h11 : M ^ (-1 : ℝ) ≤ M ^ (-0.516 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  linarith

/-- **The run bound of `circ_horizon` is `O(M^{-0.516})`.** -/
theorem circ_runBound_le {Cr c c₀ K₀ K₂ E₂ b p₁ p₂ h₀ τ δs dt cβ cΛ : ℝ} {M n ℓ D₁ D₂ : ℕ} (hCr : 0 ≤ Cr)
    (hM : 1 ≤ (M : ℝ)) (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hK₀ : 0 ≤ K₀) (hb : 0 ≤ b)
    (hh₀ : 1 / 2 ≤ h₀) (hh₀b : h₀ ≤ (M : ℝ) ^ b) (hℓ0 : 0 < ℓ) (hℓ : (ℓ : ℝ) ≤ 3 * h₀ * (M : ℝ) ^ (0.002 : ℝ))
    (hD₁ : D₁ ≤ ℓ) (hY : (ℓ : ℝ) + 2 * D₂ ≤ K₂ * (M : ℝ) ^ E₂) (hp₁ : 4 + 14 * E₂ ≤ p₁) (hp₂ : 17 + 3 * b ≤ p₂)
    (hτ : τ ≤ 1) (hδ1 : δs ≤ 1) (hδ : δs * h₀ ^ 2 ≤ 1) (hdt0 : 0 ≤ dt) (hdt : dt ≤ δs)
    (hcβ0 : 0 ≤ cβ) (hcβ : cβ ≤ ((n : ℝ) + M) ^ 3) (hcΛ0 : 0 ≤ cΛ) (hcΛ : cΛ ≤ ((n : ℝ) + M) ^ 3) :
    circRunBound Cr (((2 * (D₁ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ((ℓ : ℝ) + 2 * D₁)
        (((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ((ℓ : ℝ) + 2 * D₂) (((ℓ : ℝ) + 2 * D₂) ^ 3) h₀ τ n cβ cΛ
        (incr ((M : ℝ) ^ (0.48 : ℝ)) δs (circVar c K₀ (2 * h₀) M) (circDrift c K₀ (2 * h₀) M) dt)
        (incr ((M : ℝ) ^ (0.48 : ℝ)) δs (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * (M : ℝ) ^ (-p₁)) ^ 2)
          (4 * ℓ ^ 3 * (2 * (M : ℝ) ^ (-p₁))) dt)
        (incr ((M : ℝ) ^ (0.48 : ℝ)) δs (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * ((n : ℝ) + M) ^ (-p₂)) ^ 2)
          (4 * ℓ ^ 3 * (2 * ((n : ℝ) + M) ^ (-p₂))) dt) ≤
      circB Cr c₀ K₀ K₂ * (M : ℝ) ^ (-0.516 : ℝ) := by
  have hM0 : (0 : ℝ) < M := by linarith
  have hc0 : 0 < c := hc₀.trans_le hc
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ0
  have hD₁r : (D₁ : ℝ) ≤ ℓ := by exact_mod_cast hD₁
  have hMW : (M : ℝ) ≤ (n : ℝ) + M := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hu : (M : ℝ) ^ (0.48 : ℝ) ≤ M := by
    conv_rhs => rw [← Real.rpow_one (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hm₁ : (((2 * (D₁ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ≤ 125 := by
    have h1 : D₁ / ℓ ≤ 1 := Nat.div_le_of_le_mul (by omega)
    have h2 : (2 * (D₁ / ℓ + 1) + 1) ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact_mod_cast h2
  have hm₂ : (((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ≤ 27 * ((ℓ : ℝ) + 2 * D₂) ^ 3 := by
    have h1 : D₂ / ℓ ≤ D₂ := Nat.div_le_self _ _
    have h2 : (2 * (D₂ / ℓ + 1) + 1) ^ 3 ≤ (3 * (ℓ + 2 * D₂)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) ≤ (((3 * (ℓ + 2 * D₂)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h2
    have e : (((3 * (ℓ + 2 * D₂)) ^ 3 : ℕ) : ℝ) = 27 * ((ℓ : ℝ) + 2 * D₂) ^ 3 := by push_cast; ring
    linarith
  have hVK : 0 ≤ circVK c K₀ := by unfold circVK; positivity
  have hDK : 0 ≤ circDK c K₀ := by unfold circDK; positivity
  have hε := circ_incr_uncut_le (M := M) (c := c) (K₀ := K₀) hM (by linarith) hδ hdt hVK hDK
  have hKε : 2 * circVK c K₀ + 4 * circDK c K₀ ≤ 2 * circVK c₀ K₀ + 4 * circDK c₀ K₀ := by
    have := circVK_le hc₀ hc hK₀
    have := circDK_le hc₀ hc hK₀
    linarith
  have hε' : incr ((M : ℝ) ^ (0.48 : ℝ)) δs (circVar c K₀ (2 * h₀) M) (circDrift c K₀ (2 * h₀) M) dt ≤
      (2 * circVK c₀ K₀ + 4 * circDK c₀ K₀) * (M : ℝ) ^ (-0.52 : ℝ) :=
    hε.trans (mul_le_mul_of_nonneg_right hKε (by positivity))
  have hε0 : 0 ≤ incr ((M : ℝ) ^ (0.48 : ℝ)) δs (circVar c K₀ (2 * h₀) M) (circDrift c K₀ (2 * h₀) M) dt := by
    unfold incr circVar circDrift; positivity
  have he₁ := circ_incr_cut_le (u := (M : ℝ) ^ (0.48 : ℝ)) (δs := δs) (dt := dt) (ℓ := (ℓ : ℝ)) hM hu hδ1 (hdt.trans hδ1)
    hℓ1 (show 0 ≤ (M : ℝ) ^ (-p₁) by positivity)
  have he₂ := circ_incr_cut_le (u := (M : ℝ) ^ (0.48 : ℝ)) (δs := δs) (dt := dt) (ℓ := (ℓ : ℝ)) hM hu hδ1 (hdt.trans hδ1)
    hℓ1 (show 0 ≤ ((n : ℝ) + M) ^ (-p₂) by positivity)
  have hY1 : (1 : ℝ) ≤ (ℓ : ℝ) + 2 * D₂ := by have := Nat.cast_nonneg (α := ℝ) D₂; linarith
  refine le_trans (runBound_le_parts (W := (n : ℝ) + M) (Y := (ℓ : ℝ) + 2 * D₂) (h₀ := h₀) (τ := τ) (nn := (n : ℝ))
    (Kε := 2 * circVK c₀ K₀ + 4 * circDK c₀ K₀) hCr hM hMW hY1 hh₀ (Nat.cast_nonneg _) hm₁ (by positivity)
    (by have := Nat.cast_nonneg (α := ℝ) D₁; linarith) hm₂ (by positivity) le_rfl (by positivity) le_rfl hτ
    (Nat.cast_nonneg n) (le_add_of_nonneg_right hM0.le) hcβ0 hcβ hcΛ0 hcΛ hε0 hε' (by unfold incr; positivity)
    (by unfold incr; positivity)) ?_
  have hmid := middle_cut_le hM (by have := Nat.cast_nonneg (α := ℝ) D₂; linarith) hℓ1 hY hp₁ he₁
  have hℓb : (ℓ : ℝ) ≤ 3 * (M : ℝ) ^ (b + 1) := by
    have h1 : h₀ * (M : ℝ) ^ (0.002 : ℝ) ≤ (M : ℝ) ^ b * (M : ℝ) ^ (1 : ℝ) :=
      mul_le_mul hh₀b (Real.rpow_le_rpow_of_exponent_le hM (by norm_num)) (by positivity) (by positivity)
    rw [← Real.rpow_add hM0] at h1
    linarith
  have hout := outer_cut_le hM hMW hb (Nat.cast_nonneg ℓ) hℓb hp₂ he₂
  have h1 := mul_le_mul_of_nonneg_left hmid (show 0 ≤ Cr * 10233 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hout (show 0 ≤ Cr * 10127 by positivity)
  unfold circB
  have e : (Cr * (10125 * (2 * circVK c₀ K₀ + 4 * circDK c₀ K₀)) + Cr * 10233 * (18 * K₂ ^ 14) + Cr * 10127 * 486) *
      (M : ℝ) ^ (-0.516 : ℝ) = Cr * (10125 * (2 * circVK c₀ K₀ + 4 * circDK c₀ K₀)) * (M : ℝ) ^ (-0.516 : ℝ) +
      Cr * 10233 * (18 * K₂ ^ 14 * (M : ℝ) ^ (-0.516 : ℝ)) + Cr * 10127 * (486 * (M : ℝ) ^ (-0.516 : ℝ)) := by ring
  rw [e]
  exact add_le_add (add_le_add le_rfl h1) h2

end QD.M6Relative
