module

public import QD.Proofs.M6Relative.GenericScale

/-!
# Lemma 10.7 (generic): the arithmetic of the bound of `horizon_run`

"By (10.29), (10.22) and `s' - s_a ≤ h₀⁻²` … `‖Y_{Λ'}‖ ≤ C_qM^{-0.52}` … Thus the precision `M^{-30k-3}` gives a
total relative norm at most `CM^{-2}` … Taking precision `(n+M)^{-20}` gives the same two bounds … Applying (6.29)
with `n₁ ≤ Ch₀M^{0.002}` gives the desired bound `C_qM^{-0.516}`."

* `runBound_le`: `runBound ≤ C(αε₀ + ε₁ + ε₂)` from `m₁(n₁/h₀)² ≤ α`, `e₀ ≤ ε₀` and the two cut parts `≤ ε₁`, `≤ ε₂`.
* `incr_uncut_le`: with `u = M^{0.48}`, `h_max = 2h₀`, `(s' - s₀)h₀² ≤ 1`, the uncut increment
  `u√((s' - s₀)(k₁h_max/M)²) + k₂(h_max/M)²(t - s₀) ≤ (2k₁ + 4k₂)M^{-0.52}` (`a = realVar`/`circVar`, `d = realDrift`/`circDrift`).
* `incr_cut_le`: with `u ≤ M`, `ℓ ≥ 1` and times in `[0, 1]`, a cut increment
  `u√(δ·5M²(4ℓ³)(2w)²) + 4ℓ³(2w)t ≤ 17M²ℓ³w` (`w = Wt^{-p}`).
* `beta_le`: with `m₁ ≤ 125`, `(n₁/h₀)² ≤ 36M^{0.004}`, `m₂ ≤ 27Z³`, `(n₂/h₀)² ≤ Z²`, `N₂ ≤ Z³`, `|β| ≤ |Λ| ≤ X³`, `n ≤ X`,
  `e₁ ≤ 17Z⁵w₁`, `e₂ ≤ 17Yw₂`, `Z^{16}w₁ ≤ M^{-0.516}`, `X^{11}Yw₂ ≤ M^{-0.516}` (`M ≤ Z`, `M ≤ X`):
  `runBound ≤ C(4500M^{0.004}ε₀ + 153493M^{-0.516})`.
-/

@[expose] public section

namespace QD.M6Relative

/-- The bound of `horizon_run` from the bounds of its three parts. -/
lemma runBound_le {C τ n cβ cΛ m₁ m₂ n₁ n₂ h₀ N₂ e₀ e₁ e₂ α ε₀ ε₁ ε₂ : ℝ} (hC : 0 ≤ C) (hm₁ : 0 ≤ m₁)
    (he₀ : 0 ≤ e₀) (hA : m₁ * (n₁ / h₀) ^ 2 ≤ α) (hε₀ : e₀ ≤ ε₀)
    (hε₁ : (m₁ * (n₁ / h₀) ^ 2 + m₂ * (n₂ / h₀) ^ 2) * (N₂ ^ 2 * e₁) ≤ ε₁)
    (hε₂ : (m₁ * (n₁ / h₀) ^ 2 + (1 + τ * n ^ 2)) * (cβ * cΛ ^ 2 * e₂) ≤ ε₂) :
    runBound C τ n cβ cΛ m₁ m₂ n₁ n₂ h₀ N₂ e₀ e₁ e₂ ≤ C * (α * ε₀ + ε₁ + ε₂) := by
  have hA0 : 0 ≤ m₁ * (n₁ / h₀) ^ 2 := mul_nonneg hm₁ (sq_nonneg _)
  have h1 : m₁ * (n₁ / h₀) ^ 2 * e₀ ≤ α * ε₀ :=
    mul_le_mul hA hε₀ he₀ (hA0.trans hA)
  have e : runBound C τ n cβ cΛ m₁ m₂ n₁ n₂ h₀ N₂ e₀ e₁ e₂ = C * (m₁ * (n₁ / h₀) ^ 2 * e₀ +
      (m₁ * (n₁ / h₀) ^ 2 + m₂ * (n₂ / h₀) ^ 2) * (N₂ ^ 2 * e₁) +
      (m₁ * (n₁ / h₀) ^ 2 + (1 + τ * n ^ 2)) * (cβ * cΛ ^ 2 * e₂)) := by
    unfold runBound
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 hε₁) hε₂) hC

/-- The uncut increment on one horizon. -/
lemma incr_uncut_le {u M k₁ k₂ h₀ hmax δ t : ℝ} (hM : 1 ≤ M) (hu : u = M ^ (0.48 : ℝ)) (hk₁ : 0 ≤ k₁)
    (hk₂ : 0 ≤ k₂) (hh₀ : 1 ≤ h₀) (hhm : hmax = 2 * h₀) (hδ0 : 0 ≤ δ) (hδ : δ * h₀ ^ 2 ≤ 1)
    (htδ : t ≤ δ) :
    u * √(δ * (k₁ * (hmax / M)) ^ 2) + k₂ * (hmax / M) ^ 2 * t ≤ (2 * k₁ + 4 * k₂) * M ^ (-0.52 : ℝ) := by
  subst hu hhm
  have hM0 : 0 < M := by linarith
  have hh0 : 0 < h₀ := by linarith
  have hsδ : √δ ≤ h₀⁻¹ := by
    have h1 : δ ≤ (h₀⁻¹) ^ 2 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      exact hδ
    calc √δ ≤ √((h₀⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = h₀⁻¹ := Real.sqrt_sq (by positivity)
  have hsq : √(δ * (k₁ * (2 * h₀ / M)) ^ 2) = √δ * (k₁ * (2 * h₀ / M)) := by
    rw [Real.sqrt_mul hδ0, Real.sqrt_sq (by positivity)]
  have h1 : √(δ * (k₁ * (2 * h₀ / M)) ^ 2) ≤ 2 * k₁ / M := by
    rw [hsq]
    calc √δ * (k₁ * (2 * h₀ / M)) ≤ h₀⁻¹ * (k₁ * (2 * h₀ / M)) :=
          mul_le_mul_of_nonneg_right hsδ (by positivity)
      _ = 2 * k₁ / M := by field_simp
  have hpow : M ^ (0.48 : ℝ) / M = M ^ (-0.52 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hM0]
    norm_num
  have h2 : M ^ (0.48 : ℝ) * √(δ * (k₁ * (2 * h₀ / M)) ^ 2) ≤ 2 * k₁ * M ^ (-0.52 : ℝ) := by
    calc M ^ (0.48 : ℝ) * √(δ * (k₁ * (2 * h₀ / M)) ^ 2) ≤ M ^ (0.48 : ℝ) * (2 * k₁ / M) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * k₁ * (M ^ (0.48 : ℝ) / M) := by ring
      _ = 2 * k₁ * M ^ (-0.52 : ℝ) := by rw [hpow]
  have hM2 : (M ^ 2)⁻¹ ≤ M ^ (-0.52 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have h3 : k₂ * (2 * h₀ / M) ^ 2 * t ≤ 4 * k₂ * M ^ (-0.52 : ℝ) := by
    have h4 : (2 * h₀ / M) ^ 2 * t ≤ 4 * (M ^ 2)⁻¹ := by
      have h5 : (2 * h₀ / M) ^ 2 * t ≤ (2 * h₀ / M) ^ 2 * δ := mul_le_mul_of_nonneg_left htδ (by positivity)
      have e : (2 * h₀ / M) ^ 2 * δ = 4 * (δ * h₀ ^ 2) * (M ^ 2)⁻¹ := by
        field_simp
        ring
      have h6 := mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ 4 * (M ^ 2)⁻¹)
      rw [e] at h5
      linarith
    calc k₂ * (2 * h₀ / M) ^ 2 * t = k₂ * ((2 * h₀ / M) ^ 2 * t) := by ring
      _ ≤ k₂ * (4 * (M ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h4 hk₂
      _ ≤ k₂ * (4 * M ^ (-0.52 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hk₂
      _ = 4 * k₂ * M ^ (-0.52 : ℝ) := by ring
  linarith

/-- A cut increment on one horizon. -/
lemma incr_cut_le {u M ℓ w δ t : ℝ} (hM1 : 1 ≤ M) (hu0 : 0 ≤ u) (huM : u ≤ M) (hℓ : 1 ≤ ℓ) (hw : 0 ≤ w) (hδ1 : δ ≤ 1)
    (ht1 : t ≤ 1) :
    u * √(δ * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * w) ^ 2)) + 4 * ℓ ^ 3 * (2 * w) * t ≤ 17 * M ^ 2 * ℓ ^ 3 * w := by
  have hM : 0 ≤ M := hu0.trans huM
  have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
  have h1 : √(δ * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * w) ^ 2)) ≤ 9 / 2 * M * ℓ ^ 3 * (2 * w) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : δ * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * w) ^ 2) ≤ 20 * M ^ 2 * ℓ ^ 3 * (2 * w) ^ 2 := by
      have : 0 ≤ 5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * w) ^ 2 := by positivity
      nlinarith
    refine h2.trans ?_
    have h3 : ℓ ^ 3 ≤ (ℓ ^ 3) ^ 2 := by nlinarith
    have h4 : 0 ≤ M ^ 2 * (2 * w) ^ 2 := by positivity
    nlinarith
  have h5 : u * √(δ * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * w) ^ 2)) ≤ 9 * M ^ 2 * ℓ ^ 3 * w := by
    calc _ ≤ M * (9 / 2 * M * ℓ ^ 3 * (2 * w)) := mul_le_mul huM h1 (Real.sqrt_nonneg _) hM
      _ = 9 * M ^ 2 * ℓ ^ 3 * w := by ring
  have h6 : 4 * ℓ ^ 3 * (2 * w) * t ≤ 8 * M ^ 2 * ℓ ^ 3 * w := by
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
    have hlw : 0 ≤ ℓ ^ 3 * w := by positivity
    have h7 : 4 * ℓ ^ 3 * (2 * w) * t ≤ 8 * (ℓ ^ 3 * w) := by nlinarith
    nlinarith
  linarith

/-- `M^{0.004} ≤ M` for `M ≥ 1`. -/
lemma rpow_small_le {M : ℝ} (hM : 1 ≤ M) : M ^ (0.004 : ℝ) ≤ M := by
  have := Real.rpow_le_rpow_of_exponent_le hM (show (0.004 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at this

/-- **The bound of one horizon** from the size bounds of the cells and the cut precisions: with `X ≥ M` (`X = n + M`), `Z ≥ M`
(a bound of the outer enlargement), `Z^{16}w₁ ≤ M^{-0.516}` and `X^{11}Yw₂ ≤ M^{-0.516}`,
`runBound ≤ C(4500M^{0.004}ε₀ + 153493M^{-0.516})`. -/
lemma beta_le {C τ n cβ cΛ m₁ m₂ n₁ n₂ h₀ N₂ e₀ e₁ e₂ M X Z Y w₁ w₂ ε₀ : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M) (hZ : M ≤ Z)
    (hX : M ≤ X) (hτ1 : τ ≤ 1) (hn0 : 0 ≤ n) (hnX : n ≤ X) (hβ0 : 0 ≤ cβ) (hβ : cβ ≤ cΛ)
    (hΛ : cΛ ≤ X ^ 3) (hm₁0 : 0 ≤ m₁) (hm₁ : m₁ ≤ 125) (hn₁ : (n₁ / h₀) ^ 2 ≤ 36 * M ^ (0.004 : ℝ))
    (hm₂ : m₂ ≤ 27 * Z ^ 3) (hn₂ : (n₂ / h₀) ^ 2 ≤ Z ^ 2) (hN₂0 : 0 ≤ N₂) (hN₂ : N₂ ≤ Z ^ 3) (he₀0 : 0 ≤ e₀)
    (he₀ : e₀ ≤ ε₀) (he₁0 : 0 ≤ e₁) (he₁ : e₁ ≤ 17 * Z ^ 5 * w₁) (hw₁ : Z ^ 16 * w₁ ≤ M ^ (-0.516 : ℝ))
    (he₂0 : 0 ≤ e₂) (he₂ : e₂ ≤ 17 * Y * w₂) (hw₂ : X ^ 11 * Y * w₂ ≤ M ^ (-0.516 : ℝ)) :
    runBound C τ n cβ cΛ m₁ m₂ n₁ n₂ h₀ N₂ e₀ e₁ e₂ ≤
      C * (4500 * M ^ (0.004 : ℝ) * ε₀ + 153493 * M ^ (-0.516 : ℝ)) := by
  have hZ1 : 1 ≤ Z := hM.trans hZ
  have hX1 : 1 ≤ X := hM.trans hX
  have hMs : M ^ (0.004 : ℝ) ≤ M := rpow_small_le hM
  have hMs0 : 0 ≤ M ^ (0.004 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hA : m₁ * (n₁ / h₀) ^ 2 ≤ 4500 * M ^ (0.004 : ℝ) := by
    have := mul_le_mul hm₁ hn₁ (sq_nonneg _) (by norm_num)
    linarith
  have hA0 : 0 ≤ m₁ * (n₁ / h₀) ^ 2 := mul_nonneg hm₁0 (sq_nonneg _)
  have hZ5 : Z ≤ Z ^ 5 := le_self_pow₀ hZ1 (by norm_num)
  have hX2 : X ≤ X ^ 2 := le_self_pow₀ hX1 (by norm_num)
  have hAB : m₁ * (n₁ / h₀) ^ 2 + m₂ * (n₂ / h₀) ^ 2 ≤ 4527 * Z ^ 5 := by
    have h1 : m₂ * (n₂ / h₀) ^ 2 ≤ 27 * Z ^ 3 * Z ^ 2 := mul_le_mul hm₂ hn₂ (sq_nonneg _) (by positivity)
    have h2 : 27 * Z ^ 3 * Z ^ 2 = 27 * Z ^ 5 := by ring
    linarith
  have hw₁0 : 0 ≤ w₁ := by
    by_contra hneg
    have : 17 * Z ^ 5 * w₁ < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)
    linarith
  have hNe : N₂ ^ 2 * e₁ ≤ Z ^ 6 * (17 * Z ^ 5 * w₁) := by
    have : N₂ ^ 2 ≤ (Z ^ 3) ^ 2 := pow_le_pow_left₀ hN₂0 hN₂ 2
    calc N₂ ^ 2 * e₁ ≤ (Z ^ 3) ^ 2 * (17 * Z ^ 5 * w₁) := mul_le_mul this he₁ he₁0 (by positivity)
      _ = Z ^ 6 * (17 * Z ^ 5 * w₁) := by ring
  have hε₁ : (m₁ * (n₁ / h₀) ^ 2 + m₂ * (n₂ / h₀) ^ 2) * (N₂ ^ 2 * e₁) ≤ 76959 * M ^ (-0.516 : ℝ) := by
    calc _ ≤ 4527 * Z ^ 5 * (Z ^ 6 * (17 * Z ^ 5 * w₁)) :=
          mul_le_mul hAB hNe (by positivity) (by positivity)
      _ = 76959 * (Z ^ 16 * w₁) := by ring
      _ ≤ 76959 * M ^ (-0.516 : ℝ) := by linarith
  have hY0 : 0 ≤ Y * w₂ := by
    by_contra hneg
    have : 17 * Y * w₂ < 0 := by
      have := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 17) (not_le.1 hneg)
      linarith [mul_assoc 17 Y w₂]
    linarith
  have hA3 : m₁ * (n₁ / h₀) ^ 2 + (1 + τ * n ^ 2) ≤ 4502 * X ^ 2 := by
    have h1 : τ * n ^ 2 ≤ X ^ 2 := by
      have : n ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hn0 hnX 2
      have := mul_le_mul hτ1 this (sq_nonneg n) zero_le_one
      linarith
    have h2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX1
    linarith
  have hB : cβ * cΛ ^ 2 * e₂ ≤ X ^ 9 * (17 * Y * w₂) := by
    have hΛ0 : 0 ≤ cΛ := hβ0.trans hβ
    have h1 : cβ * cΛ ^ 2 ≤ X ^ 3 * (X ^ 3) ^ 2 :=
      mul_le_mul (hβ.trans hΛ) (pow_le_pow_left₀ hΛ0 hΛ 2) (by positivity) (by positivity)
    calc cβ * cΛ ^ 2 * e₂ ≤ X ^ 3 * (X ^ 3) ^ 2 * (17 * Y * w₂) :=
          mul_le_mul h1 he₂ he₂0 (by positivity)
      _ = X ^ 9 * (17 * Y * w₂) := by ring
  have hε₂ : (m₁ * (n₁ / h₀) ^ 2 + (1 + τ * n ^ 2)) * (cβ * cΛ ^ 2 * e₂) ≤ 76534 * M ^ (-0.516 : ℝ) := by
    have h17 : 0 ≤ 17 * Y * w₂ := by rw [mul_assoc]; positivity
    calc _ ≤ 4502 * X ^ 2 * (X ^ 9 * (17 * Y * w₂)) :=
          mul_le_mul hA3 hB (by positivity) (by positivity)
      _ = 76534 * (X ^ 11 * Y * w₂) := by ring
      _ ≤ 76534 * M ^ (-0.516 : ℝ) := by linarith
  refine (runBound_le hC hm₁0 he₀0 hA he₀ hε₁ hε₂).trans (le_of_eq ?_)
  ring

end QD.M6Relative
