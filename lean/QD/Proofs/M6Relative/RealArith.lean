module

public import QD.Proofs.M6Relative.RealHco
public import QD.Proofs.M6Relative.GenericArith

/-!
# Lemma 10.7 at `η = 0`: the bound of one horizon in powers of `M`

"… gives the desired bound `C_qM^{-0.516}`."

* `realK₁`, `realK₂`: the coefficients of `realVar = (k₁h/M)²` and `realDrift = k₂(h/M)²`; antitone in `c`.
* `real_beta`: with `u = M^{0.48}`, `h_max = 2h₀`, `1 ≤ h₀ ≤ M^b`, cells of side `ℓ ≤ 2h₀M^{0.002}`, the middle width `D₁ ≤ ℓ`,
  the outer enlargement `ℓ + 2D₂ + 1 ≤ M^{k_Z}`, the precisions `p₁ ≥ 16k_Z + 1`, `p₂ ≥ 3b + 18` and `(s' - s₀)h₀² ≤ 1`, the
  bound `runBound` of `real_horizon` is at most `C_h(4500(2k₁ + 4k₂) + 153493)M^{-0.516}` (`k_j` at a lower bound `c₀` of
  `Im m`; `incr_uncut_le`, `incr_cut_le`, `beta_le`).
-/

@[expose] public section

namespace QD.M6Relative

/-- The coefficient of the uncut variance bound. -/
noncomputable def realK₁ (c K₀ : ℝ) : ℝ := 3 * 37 ^ 4 * ((c⁻¹ + 64) * (2 * K₀))

/-- The coefficient of the uncut drift bound. -/
noncomputable def realK₂ (c K₀ : ℝ) : ℝ :=
  3 * 37 ^ 4 * (c⁻¹ * (2 * K₀) + 64 * (2 * K₀ + 8 * (2 * K₀) ^ 2)) + 4 * 37 ^ 5 * ((c⁻¹ + 64) * (2 * K₀)) ^ 2

lemma realK_anti {c₀ c K₀ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hK : 0 ≤ K₀) :
    0 ≤ realK₁ c K₀ ∧ 0 ≤ realK₂ c K₀ ∧ realK₁ c K₀ ≤ realK₁ c₀ K₀ ∧ realK₂ c K₀ ≤ realK₂ c₀ K₀ := by
  have hi : c⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hc
  have hi0 : 0 ≤ c⁻¹ := inv_nonneg.2 (hc₀.le.trans hc)
  have h1 : (c⁻¹ + 64) * (2 * K₀) ≤ (c₀⁻¹ + 64) * (2 * K₀) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h0 : 0 ≤ (c⁻¹ + 64) * (2 * K₀) := by positivity
  refine ⟨by unfold realK₁; positivity, by unfold realK₂; positivity, ?_, ?_⟩
  · unfold realK₁
    linarith
  · unfold realK₂
    have h2 : c⁻¹ * (2 * K₀) ≤ c₀⁻¹ * (2 * K₀) := mul_le_mul_of_nonneg_right hi (by positivity)
    have h3 := pow_le_pow_left₀ h0 h1 2
    linarith

/-- `M^x ≤ M^y` for `1 ≤ M`, `x ≤ y`. -/
lemma rpow_mono {M x y : ℝ} (hM : 1 ≤ M) (h : x ≤ y) : M ^ x ≤ M ^ y := Real.rpow_le_rpow_of_exponent_le hM h

/-- The second cut precision. -/
lemma real_w₂ {M X ℓ b h₀ p₂ : ℝ} (hM : 1 ≤ M) (hX : M ≤ X) (hX8 : 8 ≤ X) (hb : 0 < b) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 2 * h₀ * M ^ (0.002 : ℝ)) (hh₀b : h₀ ≤ M ^ b) (hp₂ : 3 * b + 18 ≤ p₂) :
    X ^ 11 * (M ^ 2 * ℓ ^ 3) * X ^ (-p₂) ≤ M ^ (-0.516 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hX0 : 0 < X := by linarith
  have hℓ1 : ℓ ≤ 2 * M ^ (b + 1) := by
    have h1 : M ^ (0.002 : ℝ) ≤ M ^ (1 : ℝ) := rpow_mono hM (by norm_num)
    rw [Real.rpow_add hM0, Real.rpow_one]
    rw [Real.rpow_one] at h1
    have h2 : h₀ * M ^ (0.002 : ℝ) ≤ M ^ b * M :=
      mul_le_mul hh₀b h1 (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg hM0.le _)
    linarith
  have hY : M ^ 2 * ℓ ^ 3 ≤ 8 * X ^ (3 * b + 5) := by
    have h1 : ℓ ^ 3 ≤ (2 * M ^ (b + 1)) ^ 3 := pow_le_pow_left₀ hℓ0 hℓ1 3
    have e : M ^ 2 * (2 * M ^ (b + 1)) ^ 3 = 8 * M ^ (3 * b + 5) := by
      rw [mul_pow, ← Real.rpow_natCast (M ^ (b + 1)), ← Real.rpow_mul hM0.le, ← Real.rpow_natCast M 2,
        mul_left_comm, ← Real.rpow_add hM0]
      norm_num
      ring_nf
    have h2 : M ^ (3 * b + 5) ≤ X ^ (3 * b + 5) := Real.rpow_le_rpow hM0.le hX (by linarith)
    calc M ^ 2 * ℓ ^ 3 ≤ M ^ 2 * (2 * M ^ (b + 1)) ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * M ^ (3 * b + 5) := e
      _ ≤ 8 * X ^ (3 * b + 5) := by linarith
  have hXp : X ^ 11 * X ^ (3 * b + 5) * X ^ (-p₂) ≤ X ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast X 11, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    exact rpow_mono (by linarith) (by push_cast; linarith)
  have hX2 : 8 * X ^ (-2 : ℝ) ≤ M ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hX0.le, Real.rpow_neg hM0.le, Real.rpow_two, Real.rpow_one, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hM0]
    nlinarith
  have hMp : M ^ (-1 : ℝ) ≤ M ^ (-0.516 : ℝ) := rpow_mono hM (by norm_num)
  have hX11 : 0 ≤ X ^ 11 := by positivity
  have hXp0 : 0 ≤ X ^ (-p₂) := Real.rpow_nonneg hX0.le _
  calc X ^ 11 * (M ^ 2 * ℓ ^ 3) * X ^ (-p₂) ≤ X ^ 11 * (8 * X ^ (3 * b + 5)) * X ^ (-p₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY hX11) hXp0
    _ = 8 * (X ^ 11 * X ^ (3 * b + 5) * X ^ (-p₂)) := by ring
    _ ≤ 8 * X ^ (-2 : ℝ) := by linarith
    _ ≤ M ^ (-0.516 : ℝ) := hX2.trans hMp

/-- The first cut precision. -/
lemma real_w₁ {M kZ p₁ : ℝ} (hM : 1 ≤ M) (hp₁ : 16 * kZ + 1 ≤ p₁) :
    (M ^ kZ) ^ 16 * M ^ (-p₁) ≤ M ^ (-0.516 : ℝ) := by
  have hM0 : 0 < M := by linarith
  rw [← Real.rpow_natCast (M ^ kZ), ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]
  exact rpow_mono hM (by push_cast; linarith)

/-- A cut increment is nonnegative. -/
lemma incr_nonneg {u a w ℓ t : ℝ} (hu : 0 ≤ u) (hℓ : 0 ≤ ℓ) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    0 ≤ u * √a + 4 * ℓ ^ 3 * (2 * w) * t := by
  have := Real.sqrt_nonneg a
  positivity

/-- The uncut increment, uniformly in `E`. -/
lemma real_e₀ {K₀ c c₀ h₀ s₀ s' t u : ℝ} {M : ℕ} (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hM1 : 1 ≤ (M : ℝ))
    (hu : u = (M : ℝ) ^ (0.48 : ℝ)) (hh₀ : 1 ≤ h₀) (h0t : s₀ ≤ t) (hts : t ≤ s') (hδ : (s' - s₀) * h₀ ^ 2 ≤ 1) :
    0 ≤ u * √((s' - s₀) * realVar c K₀ (2 * h₀) M) + realDrift c K₀ (2 * h₀) M * (t - s₀) ∧
    u * √((s' - s₀) * realVar c K₀ (2 * h₀) M) + realDrift c K₀ (2 * h₀) M * (t - s₀) ≤
      (2 * realK₁ c₀ K₀ + 4 * realK₂ c₀ K₀) * (M : ℝ) ^ (-0.52 : ℝ) := by
  obtain ⟨hk₁, hk₂, hk₁', hk₂'⟩ := realK_anti hc₀ hc (by linarith : (0 : ℝ) ≤ K₀)
  have h2 : realDrift c K₀ (2 * h₀) M = realK₂ c K₀ * (2 * h₀ / M) ^ 2 := by unfold realDrift realK₂; rfl
  have h3 : realVar c K₀ (2 * h₀) M = (realK₁ c K₀ * (2 * h₀ / M)) ^ 2 := by unfold realVar realK₁; rfl
  rw [h2, h3]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg (by linarith) _
  refine ⟨?_, ?_⟩
  · have := Real.sqrt_nonneg ((s' - s₀) * (realK₁ c K₀ * (2 * h₀ / M)) ^ 2)
    have : 0 ≤ t - s₀ := by linarith
    positivity
  · have h1 := incr_uncut_le (t := t - s₀) hM1 hu hk₁ hk₂ hh₀ rfl (by linarith) hδ (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))

/-- The sizes of the cells and enlargements. -/
lemma real_cells {h₀ Mr Z : ℝ} {ℓ D₁ D₂ : ℕ} (hh₀ : 1 ≤ h₀) (hℓh : (ℓ : ℝ) ≤ 2 * h₀ * Mr ^ (0.002 : ℝ)) (hM0 : 0 < Mr)
    (hD₁ : D₁ ≤ ℓ) (hZ : (ℓ : ℝ) + 2 * D₂ + 1 ≤ Z) :
    ((((2 * (D₁ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ)) ≤ 125 ∧
    (((ℓ : ℝ) + 2 * D₁) / h₀) ^ 2 ≤ 36 * Mr ^ (0.004 : ℝ) ∧
    ((((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ)) ≤ 27 * Z ^ 3 ∧
    (((ℓ : ℝ) + 2 * D₂) / h₀) ^ 2 ≤ Z ^ 2 ∧ ((ℓ : ℝ) + 2 * D₂) ^ 3 ≤ Z ^ 3 := by
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hD0 : (0 : ℝ) ≤ D₂ := Nat.cast_nonneg D₂
  refine ⟨?_, ?_, ?_, ?_, pow_le_pow_left₀ (by positivity) (by linarith) 3⟩
  · have h1 : D₁ / ℓ ≤ 1 := Nat.div_le_of_le_mul (by omega)
    have h2 : (2 * (D₁ / ℓ + 1) + 1) ^ 3 ≤ 125 :=
      (Nat.pow_le_pow_left (show 2 * (D₁ / ℓ + 1) + 1 ≤ 5 by omega) 3).trans (le_of_eq (by norm_num))
    exact_mod_cast h2
  · have hD₁r : (D₁ : ℝ) ≤ ℓ := by exact_mod_cast hD₁
    have h1 : ((ℓ : ℝ) + 2 * D₁) / h₀ ≤ 6 * Mr ^ (0.002 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ Mr ^ (0.002 : ℝ) := Real.rpow_nonneg hM0.le _
      nlinarith
    have h0 : 0 ≤ ((ℓ : ℝ) + 2 * D₁) / h₀ := div_nonneg (by positivity) (by linarith)
    have h2 := pow_le_pow_left₀ h0 h1 2
    have e : (6 * Mr ^ (0.002 : ℝ)) ^ 2 = 36 * Mr ^ (0.004 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (Mr ^ (0.002 : ℝ)), ← Real.rpow_mul hM0.le]
      norm_num
    linarith
  · have h1 : D₂ / ℓ ≤ D₂ := Nat.div_le_self _ _
    have h2 : 2 * (D₂ / ℓ + 1) + 1 ≤ 3 * (D₂ + 1) := by omega
    have h3 : (((2 * (D₂ / ℓ + 1) + 1 : ℕ)) : ℝ) ≤ 3 * Z := by
      calc (((2 * (D₂ / ℓ + 1) + 1 : ℕ)) : ℝ) ≤ ((3 * (D₂ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
        _ = 3 * ((D₂ : ℝ) + 1) := by push_cast; ring
        _ ≤ 3 * Z := by linarith
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 3
    have e : (3 * Z) ^ 3 = 27 * Z ^ 3 := by ring
    rw [Nat.cast_pow]
    linarith
  · have h1 : ((ℓ : ℝ) + 2 * D₂) / h₀ ≤ Z := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) h1 2

/-- **The bound of one horizon** in powers of `M`. -/
lemma real_beta {Ch K₀ c c₀ b p₁ p₂ kZ h₀ s₀ s' t u cβ cΛ : ℝ} {n M ℓ D₁ D₂ : ℕ} (hCh : 0 ≤ Ch) (hK₀ : 1 ≤ K₀)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hM8 : 8 ≤ (M : ℝ)) (hu : u = (M : ℝ) ^ (0.48 : ℝ)) (hh₀ : 1 ≤ h₀)
    (hh₀b : h₀ ≤ (M : ℝ) ^ b) (hb : 0 < b) (hℓ1 : 1 ≤ ℓ) (hℓh : (ℓ : ℝ) ≤ 2 * h₀ * (M : ℝ) ^ (0.002 : ℝ))
    (hD₁ : D₁ ≤ ℓ) (hZ : (ℓ : ℝ) + 2 * D₂ + 1 ≤ (M : ℝ) ^ kZ) (hkZ : 1 ≤ kZ) (hp₁ : 16 * kZ + 1 ≤ p₁)
    (hp₂ : 3 * b + 18 ≤ p₂) (hβ0 : 0 ≤ cβ) (hβΛ : cβ ≤ cΛ) (hΛ : cΛ ≤ ((n : ℝ) + M) ^ 3) (hs₀0 : 0 ≤ s₀)
    (h0t : s₀ ≤ t) (hts : t ≤ s') (hδ : (s' - s₀) * h₀ ^ 2 ≤ 1) :
    runBound Ch (1 - s') n cβ cΛ (((2 * (D₁ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ) (((2 * (D₂ / ℓ + 1) + 1) ^ 3 : ℕ) : ℝ)
        ((ℓ : ℝ) + 2 * D₁) ((ℓ : ℝ) + 2 * D₂) h₀ (((ℓ : ℝ) + 2 * D₂) ^ 3)
        (u * √((s' - s₀) * realVar c K₀ (2 * h₀) M) + realDrift c K₀ (2 * h₀) M * (t - s₀))
        (u * √((s' - s₀) * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * (M : ℝ) ^ (-p₁)) ^ 2)) +
          4 * ℓ ^ 3 * (2 * (M : ℝ) ^ (-p₁)) * (t - s₀))
        (u * √((s' - s₀) * (5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * ((n : ℝ) + M) ^ (-p₂)) ^ 2)) +
          4 * ℓ ^ 3 * (2 * ((n : ℝ) + M) ^ (-p₂)) * (t - s₀)) ≤
      Ch * (4500 * (2 * realK₁ c₀ K₀ + 4 * realK₂ c₀ K₀) + 153493) * (M : ℝ) ^ (-0.516 : ℝ) := by
  have hM1 : 1 ≤ (M : ℝ) := by linarith
  have hM0 : 0 < (M : ℝ) := by linarith
  have hMZ : (M : ℝ) ≤ (M : ℝ) ^ kZ := by
    have := rpow_mono hM1 hkZ
    rwa [Real.rpow_one] at this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX : (M : ℝ) ≤ (n : ℝ) + M := by linarith
  have hh2 : 1 ≤ h₀ ^ 2 := one_le_pow₀ hh₀
  have hδ1 : s' - s₀ ≤ 1 := by nlinarith
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hM0.le _
  have huM : u ≤ (M : ℝ) := by
    have := rpow_mono hM1 (show (0.48 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    exact hu ▸ this
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓZ : (ℓ : ℝ) ≤ (M : ℝ) ^ kZ := by linarith [(Nat.cast_nonneg D₂ : (0 : ℝ) ≤ D₂)]
  obtain ⟨he₀0, he₀⟩ := real_e₀ hK₀ hc₀ hc hM1 hu hh₀ h0t hts hδ
  obtain ⟨hm₁, hn₁, hm₂, hn₂, hN₂⟩ := real_cells hh₀ hℓh hM0 hD₁ hZ
  have hw₁0 : 0 ≤ (M : ℝ) ^ (-p₁) := Real.rpow_nonneg hM0.le _
  have hw₂0 : 0 ≤ ((n : ℝ) + M) ^ (-p₂) := Real.rpow_nonneg (by linarith) _
  have he₁ := incr_cut_le hM1 hu0 huM hℓr hw₁0 hδ1 (by linarith : t - s₀ ≤ 1) (δ := s' - s₀)
  have he₁' : 17 * (M : ℝ) ^ 2 * (ℓ : ℝ) ^ 3 * (M : ℝ) ^ (-p₁) ≤ 17 * ((M : ℝ) ^ kZ) ^ 5 * (M : ℝ) ^ (-p₁) := by
    have h1 : (M : ℝ) ^ 2 * (ℓ : ℝ) ^ 3 ≤ ((M : ℝ) ^ kZ) ^ 2 * ((M : ℝ) ^ kZ) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ hM0.le hMZ 2) (pow_le_pow_left₀ (by positivity) hℓZ 3) (by positivity)
        (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h1 hw₁0
    have e1 : 17 * (M : ℝ) ^ 2 * (ℓ : ℝ) ^ 3 * (M : ℝ) ^ (-p₁) = 17 * ((M : ℝ) ^ 2 * (ℓ : ℝ) ^ 3 * (M : ℝ) ^ (-p₁)) := by
      ring
    have e2 : 17 * ((M : ℝ) ^ kZ) ^ 5 * (M : ℝ) ^ (-p₁) =
        17 * (((M : ℝ) ^ kZ) ^ 2 * ((M : ℝ) ^ kZ) ^ 3 * (M : ℝ) ^ (-p₁)) := by ring
    rw [e1, e2]
    linarith
  have he₂ := incr_cut_le hM1 hu0 huM hℓr hw₂0 hδ1 (by linarith : t - s₀ ≤ 1) (δ := s' - s₀)
  have hw₂ := real_w₂ hM1 hX (by linarith) hb (Nat.cast_nonneg ℓ) hℓh hh₀b hp₂
  have hβ := beta_le (Y := (M : ℝ) ^ 2 * (ℓ : ℝ) ^ 3) (τ := 1 - s') hCh hM1 hMZ hX (by linarith) hn0 (by linarith)
    hβ0 hβΛ hΛ (Nat.cast_nonneg _) hm₁ hn₁ hm₂ hn₂ (by positivity) hN₂ he₀0 he₀
    (incr_nonneg hu0 (Nat.cast_nonneg ℓ) hw₁0 (by linarith)) (he₁.trans he₁') (real_w₁ hM1 hp₁)
    (incr_nonneg hu0 (Nat.cast_nonneg ℓ) hw₂0 (by linarith)) (he₂.trans (le_of_eq (by ring))) hw₂
  refine hβ.trans (le_of_eq ?_)
  have hpow : (M : ℝ) ^ (0.004 : ℝ) * (M : ℝ) ^ (-0.52 : ℝ) = (M : ℝ) ^ (-0.516 : ℝ) := by
    rw [← Real.rpow_add hM0]
    norm_num
  linear_combination (Ch * 4500 * (2 * realK₁ c₀ K₀ + 4 * realK₂ c₀ K₀)) * hpow

end QD.M6Relative
