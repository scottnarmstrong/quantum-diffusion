module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 14.8, Step 2: the choice of the block bound

"At imaginary part `ℓ^{-2}`, changing to the next cube changes the inverse on `Q` by at most `Θ^{-100}`, outside probability
`e^{-4Θ}`. Indeed, Gaussian nets bound all blocks on the two cubes by `C(1 + √Θ)` with this probability of failure."

`compare_event` bounds the change by `8a t² N³ exp(-c_E d/(1 + 2at))` (`a = 27K`, `t = (Im z)^{-1}`, `N` the number of sites
of the larger cube, `d` the distance to the joining faces) outside probability `C(n_s³ + n_b³) exp(CM - cMK²)`. With
`K = √(A(Θ)/c) + 1`, `A(Θ) = C + (4 + 300/C_cnt)Θ + |log 54C|` (`netK`), the exception is at most `e^{-4Θ}` when the sides are
at most `3e^{100Θ/C_cnt} = 3J^{100}` (`netK_exception`), and the change is at most `Θ^{-100}` once `Θ` is large, for
`t ≥ Θ⁴`, `N ≤ 27e^{300Θ/C_cnt}` and `d ≥ t^{50}/4` (`netK_bound`).
-/

@[expose] public section

namespace QD.M9Transport

/-- The block bound `K` of the Gaussian nets at the scale `Θ`. -/
noncomputable def netK (C c Ccnt Θ : ℝ) : ℝ :=
  √((C + (4 + 300 / Ccnt) * Θ + |Real.log (54 * C)|) / c) + 1

lemma one_le_netK (C c Ccnt Θ : ℝ) : 1 ≤ netK C c Ccnt Θ := by
  unfold netK
  linarith [Real.sqrt_nonneg ((C + (4 + 300 / Ccnt) * Θ + |Real.log (54 * C)|) / c)]

/-- **The exception of Step 2** is at most `e^{-4Θ}`. -/
theorem netK_exception {C c Ccnt Θ : ℝ} (hC : 0 < C) (hc : 0 < c) (hCcnt : 0 < Ccnt) (hΘ : 0 ≤ Θ) {M : ℕ}
    (hM : 1 ≤ M) {ns nb : ℕ} (hns : (ns : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt))
    (hnb : (nb : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt)) :
    C * (ns : ℝ) ^ 3 * Real.exp (C * M - c * M * netK C c Ccnt Θ ^ 2) +
        C * (nb : ℝ) ^ 3 * Real.exp (C * M - c * M * netK C c Ccnt Θ ^ 2) ≤ Real.exp (-4 * Θ) := by
  set A := C + (4 + 300 / Ccnt) * Θ + |Real.log (54 * C)| with hA
  have h300 : 0 ≤ (4 + 300 / Ccnt) * Θ := by positivity
  have hCA : C ≤ A := by rw [hA]; linarith [abs_nonneg (Real.log (54 * C))]
  have hA0 : 0 ≤ A := by linarith
  have hK : A ≤ c * netK C c Ccnt Θ ^ 2 := by
    have hs := Real.sq_sqrt (div_nonneg hA0 hc.le)
    have h1 : √(A / c) ^ 2 ≤ netK C c Ccnt Θ ^ 2 := by
      unfold netK
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rw [hs, div_le_iff₀ hc] at h1
    linarith
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hexp : C * M - c * M * netK C c Ccnt Θ ^ 2 ≤ C - A := by
    have h0 : C - c * netK C c Ccnt Θ ^ 2 ≤ 0 := by linarith
    have h1 := mul_le_mul_of_nonpos_right hM' h0
    nlinarith
  have hcube : ∀ k : ℕ, (k : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt) → (k : ℝ) ^ 3 ≤ 27 * Real.exp (300 * Θ / Ccnt) := by
    intro k hk
    have e : Real.exp (300 * Θ / Ccnt) = Real.exp (100 * Θ / Ccnt) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    calc (k : ℝ) ^ 3 ≤ (3 * Real.exp (100 * Θ / Ccnt)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 3
      _ = 27 * Real.exp (100 * Θ / Ccnt) ^ 3 := by ring
  have hlog : 54 * C * Real.exp (-|Real.log (54 * C)|) ≤ 1 := by
    have h1 : Real.exp (-|Real.log (54 * C)|) ≤ Real.exp (-Real.log (54 * C)) :=
      Real.exp_le_exp.2 (neg_le_neg (le_abs_self _))
    have h2 : Real.exp (-Real.log (54 * C)) = (54 * C)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    rw [h2] at h1
    calc 54 * C * Real.exp (-|Real.log (54 * C)|) ≤ 54 * C * (54 * C)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hE : Real.exp (C * M - c * M * netK C c Ccnt Θ ^ 2) ≤ Real.exp (C - A) := Real.exp_le_exp.2 hexp
  have e2 : 54 * C * Real.exp (300 * Θ / Ccnt) * Real.exp (C - A) =
      54 * C * Real.exp (-|Real.log (54 * C)|) * Real.exp (-4 * Θ) := by
    rw [mul_assoc (54 * C), ← Real.exp_add, mul_assoc (54 * C), ← Real.exp_add, hA]
    congr 2
    field_simp
    ring
  have hns3 := hcube ns hns
  have hnb3 := hcube nb hnb
  have hEpos := Real.exp_pos (C * M - c * M * netK C c Ccnt Θ ^ 2)
  calc C * (ns : ℝ) ^ 3 * Real.exp (C * M - c * M * netK C c Ccnt Θ ^ 2) +
        C * (nb : ℝ) ^ 3 * Real.exp (C * M - c * M * netK C c Ccnt Θ ^ 2)
      ≤ C * (27 * Real.exp (300 * Θ / Ccnt)) * Real.exp (C - A) +
        C * (27 * Real.exp (300 * Θ / Ccnt)) * Real.exp (C - A) := by
        gcongr
    _ = 54 * C * Real.exp (300 * Θ / Ccnt) * Real.exp (C - A) := by ring
    _ ≤ 1 * Real.exp (-4 * Θ) := by rw [e2]; exact mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le
    _ = Real.exp (-4 * Θ) := one_mul _

/-- `K ≤ α + βΘ`. -/
lemma netK_le_lin {C c Ccnt : ℝ} (hc : 0 < c) (hCcnt : 0 < Ccnt) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ Θ : ℝ, 0 ≤ Θ → netK C c Ccnt Θ ≤ α + β * Θ := by
  refine ⟨(|C| + |Real.log (54 * C)|) / c + 2, (4 + 300 / Ccnt) / c, by positivity, by positivity, fun Θ hΘ => ?_⟩
  unfold netK
  set y' := (|C| + (4 + 300 / Ccnt) * Θ + |Real.log (54 * C)|) / c with hy'
  have hy'0 : 0 ≤ y' := by positivity
  have h1 : (C + (4 + 300 / Ccnt) * Θ + |Real.log (54 * C)|) / c ≤ y' :=
    div_le_div_of_nonneg_right (by linarith [le_abs_self C]) hc.le
  have h2 : √y' ≤ y' + 1 := by nlinarith [Real.sq_sqrt hy'0, Real.sqrt_nonneg y']
  have h3 : y' = (|C| + |Real.log (54 * C)|) / c + (4 + 300 / Ccnt) / c * Θ := by
    rw [hy']; field_simp; ring
  linarith [Real.sqrt_le_sqrt h1]

/-- **The change of Step 2** is at most `Θ⁻¹` once `Θ` is large, for `t = (Im z)^{-1} ≥ Θ⁴`, `N ≤ 27e^{300Θ/C_cnt}`
sites and distance `d ≥ t^{50}/4`. -/
theorem netK_bound {C c Ccnt cE : ℝ} (hc : 0 < c) (hCcnt : 0 < Ccnt) (hcE : 0 < cE) :
    ∃ Θ₀ : ℝ, 1 ≤ Θ₀ ∧ ∀ Θ : ℝ, Θ₀ ≤ Θ → ∀ t : ℝ, Θ ^ 4 ≤ t → ∀ N d : ℝ, 0 ≤ N →
      N ≤ 27 * Real.exp (300 * Θ / Ccnt) → t ^ 50 / 4 ≤ d →
      8 * (27 * netK C c Ccnt Θ) * t ^ 2 * N ^ 3 * Real.exp (-(cE * d) / (1 + 2 * (27 * netK C c Ccnt Θ) * t)) ≤
        Θ⁻¹ := by
  obtain ⟨α, β, hα, hβ, hK⟩ := netK_le_lin (C := C) hc hCcnt
  set γ : ℝ := (8 * (27 * (α + β)) + 17 + (900 / Ccnt + 1)) * (12 * (27 * (α + β))) with hγ
  refine ⟨max 1 (γ / cE), le_max_left _ _, fun Θ hΘ t ht N d hN0 hN hd => ?_⟩
  have hΘ1 : 1 ≤ Θ := le_of_max_le_left hΘ
  have hΘγ : γ / cE ≤ Θ := le_of_max_le_right hΘ
  set a := 27 * netK C c Ccnt Θ with ha
  have ha1 : 27 ≤ a := by have := one_le_netK C c Ccnt Θ; linarith
  have hale : a ≤ 27 * (α + β) * Θ := by
    have := hK Θ (by linarith)
    nlinarith
  have ht1 : 1 ≤ t := le_trans (one_le_pow₀ hΘ1) ht
  have ht0 : 0 < t := by linarith
  -- the exponent
  have hden : 0 < 1 + 2 * a * t := by positivity
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hexpo : cE * t ^ 49 / (12 * a) ≤ cE * d / (1 + 2 * a * t) := by
    rw [div_le_div_iff₀ (by positivity) hden]
    have h1 : 1 + 2 * a * t ≤ 3 * a * t := by nlinarith
    have h2 : cE * t ^ 49 * (1 + 2 * a * t) ≤ cE * t ^ 49 * (3 * a * t) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : cE * t ^ 49 * (3 * a * t) = cE * (t ^ 50 / 4) * (12 * a) := by ring
    have h4 : cE * (t ^ 50 / 4) * (12 * a) ≤ cE * d * (12 * a) := by gcongr
    linarith
  have h48 : Θ ^ 192 ≤ t ^ 48 := by
    calc Θ ^ 192 = (Θ ^ 4) ^ 48 := by ring
      _ ≤ t ^ 48 := pow_le_pow_left₀ (by positivity) ht 48
  have hpoly : (8 * a + 17 + (900 / Ccnt + 1) * Θ) * (12 * a) ≤ cE * Θ ^ 192 := by
    have h1 : 8 * a + 17 + (900 / Ccnt + 1) * Θ ≤ (8 * (27 * (α + β)) + 17 + (900 / Ccnt + 1)) * Θ := by
      have : 0 ≤ 900 / Ccnt := by positivity
      nlinarith
    have h2 : (8 * a + 17 + (900 / Ccnt + 1) * Θ) * (12 * a) ≤ γ * Θ ^ 2 := by
      rw [hγ]
      have h0 : 0 ≤ 8 * a + 17 + (900 / Ccnt + 1) * Θ := by positivity
      calc (8 * a + 17 + (900 / Ccnt + 1) * Θ) * (12 * a)
          ≤ ((8 * (27 * (α + β)) + 17 + (900 / Ccnt + 1)) * Θ) * (12 * (27 * (α + β) * Θ)) := by
            gcongr
        _ = _ := by ring
    have h3 : γ * Θ ^ 2 ≤ cE * Θ ^ 3 := by
      rw [div_le_iff₀ hcE] at hΘγ
      nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 2]
    have h4 : Θ ^ 3 ≤ Θ ^ 192 := pow_le_pow_right₀ hΘ1 (by norm_num)
    nlinarith
  have hkey : 8 * a + 2 * t + 900 * Θ / Ccnt + Θ + 15 ≤ cE * t ^ 49 / (12 * a) := by
    rw [le_div_iff₀ (by positivity)]
    have e : t ^ 49 = t * t ^ 48 := by ring
    have h1 : 8 * a + 2 * t + 900 * Θ / Ccnt + Θ + 15 ≤ t * (8 * a + 17 + (900 / Ccnt + 1) * Θ) := by
      have : 0 ≤ 8 * a + 15 + (900 / Ccnt + 1) * Θ := by positivity
      have e2 : 900 * Θ / Ccnt = 900 / Ccnt * Θ := by ring
      rw [e2]
      nlinarith
    calc (8 * a + 2 * t + 900 * Θ / Ccnt + Θ + 15) * (12 * a)
        ≤ t * (8 * a + 17 + (900 / Ccnt + 1) * Θ) * (12 * a) := by gcongr
      _ ≤ t * (cE * Θ ^ 192) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoly ht0.le
      _ ≤ t * (cE * t ^ 48) := by gcongr
      _ = cE * t ^ 49 := by ring
  -- assemble
  have hN3 : N ^ 3 ≤ 27 ^ 3 * Real.exp (900 * Θ / Ccnt) := by
    have e : Real.exp (900 * Θ / Ccnt) = Real.exp (300 * Θ / Ccnt) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ hN0 hN 3
  have ht2 : t ^ 2 ≤ Real.exp (2 * t) := by
    rw [show 2 * t = t + t by ring, Real.exp_add, sq]
    have := Real.add_one_le_exp t
    exact mul_le_mul (by linarith) (by linarith) ht0.le (Real.exp_pos _).le
  have ha8 : 8 * a ≤ Real.exp (8 * a) := by have := Real.add_one_le_exp (8 * a); linarith
  have hΘe : Θ ≤ Real.exp Θ := by have := Real.add_one_le_exp Θ; linarith
  have h27 : (27 : ℝ) ^ 3 ≤ Real.exp 15 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have h : Real.exp 15 = Real.exp 1 ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    calc (27 : ℝ) ^ 3 ≤ 2 ^ 15 := by norm_num
      _ ≤ Real.exp 1 ^ 15 := pow_le_pow_left₀ (by norm_num) h1 15
  set X := cE * d / (1 + 2 * a * t) with hX
  have hpre : 8 * a * t ^ 2 * N ^ 3 ≤ Real.exp (8 * a + 2 * t + 900 * Θ / Ccnt + 15) := by
    have e : Real.exp (8 * a + 2 * t + 900 * Θ / Ccnt + 15) =
        Real.exp (8 * a) * Real.exp (2 * t) * (Real.exp 15 * Real.exp (900 * Θ / Ccnt)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e]
    have h0 : 0 ≤ 8 * a := by positivity
    calc 8 * a * t ^ 2 * N ^ 3 ≤ Real.exp (8 * a) * Real.exp (2 * t) * (27 ^ 3 * Real.exp (900 * Θ / Ccnt)) := by
          gcongr
      _ ≤ _ := by gcongr
  have hfin : Real.exp (8 * a + 2 * t + 900 * Θ / Ccnt + 15) * Real.exp (-X) ≤ Real.exp (-Θ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hΘinv : Real.exp (-Θ) ≤ Θ⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hΘe
  have e : -(cE * d) / (1 + 2 * a * t) = -X := by rw [hX, neg_div]
  rw [e]
  calc 8 * a * t ^ 2 * N ^ 3 * Real.exp (-X)
      ≤ Real.exp (8 * a + 2 * t + 900 * Θ / Ccnt + 15) * Real.exp (-X) :=
        mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
    _ ≤ Θ⁻¹ := hfin.trans hΘinv

end QD.M9Transport
