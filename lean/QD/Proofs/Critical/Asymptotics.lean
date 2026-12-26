module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 22.2: the choice of the scales and the final exponent

With `J` the level of `r` (`J^{200} ≤ r < J^{200B}`), `R = J^{σ/2}`,
`A = J^{σ/16}` and the error `ε ≤ C J^{-149σ}` of Step 3, all the error terms are at most `C' J^{-σ/4} ≤ J^{-σ/8} ≤ r^{-σ/(1600B)}`
once `J` is large.
-/

@[expose] public section

open Real

namespace QD.Critical

lemma rpow_le_rpow_of_one_le {J a b : ℝ} (hJ : 1 ≤ J) (hab : a ≤ b) : J ^ a ≤ J ^ b :=
  Real.rpow_le_rpow_of_exponent_le hJ hab

/-- `r^a ≤ J^{200 B a}` for `r < J^{200B}`, `a ≥ 0`. -/
lemma rpow_le_of_lt_level {J r B a : ℝ} (hr : 0 ≤ r) (hJ : 1 ≤ J) (hrJ : r < J ^ (200 * B)) (ha : 0 ≤ a) :
    r ^ a ≤ J ^ (200 * B * a) := by
  rw [Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow hr hrJ.le ha

/-- `r^{-a} ≤ J^{-200 a}` for `J^{200} ≤ r`, `a ≥ 0`. -/
lemma rpow_neg_le_of_level {J r a : ℝ} (hJ : 1 ≤ J) (hrJ : J ^ (200 : ℝ) ≤ r) (ha : 0 ≤ a) :
    r ^ (-a) ≤ J ^ (-(200 * a)) := by
  have hJ0 : 0 < J ^ (200 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [show -(200 * a) = 200 * (-a) by ring, Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos hJ0 hrJ (by linarith)

/-- `J^{-σ/8} ≤ r^{-σ/(1600B)}` for `r < J^{200B}`. -/
lemma rpow_neg_level_le {J r B σ : ℝ} (hr : 0 < r) (hJ : 1 ≤ J) (hB : 0 < B) (hσ : 0 ≤ σ) (hrJ : r < J ^ (200 * B)) :
    J ^ (-(σ / 8)) ≤ r ^ (-(σ / (1600 * B))) := by
  have h := rpow_le_of_lt_level hr.le hJ hrJ (div_nonneg hσ (by positivity) : 0 ≤ σ / (1600 * B))
  have he : 200 * B * (σ / (1600 * B)) = σ / 8 := by field_simp; ring
  rw [he] at h
  rw [Real.rpow_neg (by linarith), Real.rpow_neg hr.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hr _) h

/-- The error `ε` of Step 3 at the level `J` of `r`. -/
noncomputable def levelError (σ β A Cg cV l J r K : ℝ) : ℝ :=
  (J ^ (-(150 * σ)) + A * (Cg * (J ^ (σ / 2)) ^ 12) * (l + 1) * K / (2 * π ^ 2 * r)) * cV * (l + 2) * r ^ (β / 10 ^ 6)

/-- **The error of Step 3**: `ε ≤ C J^{-149σ}`. -/
lemma levelError_le {σ B β A Cg cV l J r K : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1 / 8000) (hB : 1 < B) (hβ : 0 < β)
    (hβσ : 8000 * B * β ≤ σ) (hA : 0 ≤ A) (hCg : 0 ≤ Cg) (hcV : 0 ≤ cV) (hl : 0 ≤ l) (hJ : 1 ≤ J)
    (hr1 : J ^ (200 : ℝ) ≤ r) (hr2 : r < J ^ (200 * B)) (hK1 : 1 ≤ K) (hK : K ≤ r ^ (β / 10 ^ 7)) :
    levelError σ β A Cg cV l J r K ≤ (1 + A * Cg * (l + 1)) * cV * (l + 2) * J ^ (-(149 * σ)) := by
  have hJ0 : 0 < J := by linarith
  have hr : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hr1
  have hsmall : 200 * B * (β / 10 ^ 6) ≤ σ := by nlinarith
  have hsmall' : 200 * B * (β / 10 ^ 7) ≤ σ := by nlinarith
  have hρ : r ^ (β / 10 ^ 6) ≤ J ^ σ :=
    (rpow_le_of_lt_level hr.le hJ hr2 (by positivity)).trans (rpow_le_rpow_of_one_le hJ hsmall)
  have hK' : K ≤ J ^ σ := hK.trans ((rpow_le_of_lt_level hr.le hJ hr2 (by positivity)).trans
    (rpow_le_rpow_of_one_le hJ hsmall'))
  have hrinv : r⁻¹ ≤ J ^ (-(200 : ℝ)) := by
    have := rpow_neg_le_of_level hJ hr1 (le_refl (1 : ℝ) |>.trans' (by norm_num) : (0 : ℝ) ≤ 1)
    simpa [Real.rpow_neg_one] using this
  have h12 : (J ^ (σ / 2)) ^ 12 = J ^ (6 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
    ring_nf
  have hπ : 1 ≤ 2 * π ^ 2 := by nlinarith [Real.two_le_pi]
  have hterm : A * (Cg * (J ^ (σ / 2)) ^ 12) * (l + 1) * K / (2 * π ^ 2 * r) ≤ A * Cg * (l + 1) * J ^ (-(150 * σ)) := by
    rw [h12, div_le_iff₀ (by positivity)]
    have hprod : J ^ (6 * σ) * K * r⁻¹ ≤ J ^ (-(150 * σ)) := by
      calc J ^ (6 * σ) * K * r⁻¹ ≤ J ^ (6 * σ) * J ^ σ * J ^ (-(200 : ℝ)) := by gcongr
        _ = J ^ (6 * σ + σ + -(200 : ℝ)) := by rw [Real.rpow_add hJ0, Real.rpow_add hJ0]
        _ ≤ J ^ (-(150 * σ)) := rpow_le_rpow_of_one_le hJ (by linarith)
    have hc : 0 ≤ A * Cg * (l + 1) := by positivity
    calc A * (Cg * J ^ (6 * σ)) * (l + 1) * K = A * Cg * (l + 1) * (J ^ (6 * σ) * K * r⁻¹) * r := by
          field_simp
      _ ≤ A * Cg * (l + 1) * J ^ (-(150 * σ)) * r := by gcongr
      _ ≤ A * Cg * (l + 1) * J ^ (-(150 * σ)) * (2 * π ^ 2 * r) := by
          have : 0 ≤ A * Cg * (l + 1) * J ^ (-(150 * σ)) := by positivity
          have h2 : r ≤ 2 * π ^ 2 * r := by nlinarith
          exact mul_le_mul_of_nonneg_left h2 this
  unfold levelError
  have hsum : J ^ (-(150 * σ)) + A * (Cg * (J ^ (σ / 2)) ^ 12) * (l + 1) * K / (2 * π ^ 2 * r) ≤
      (1 + A * Cg * (l + 1)) * J ^ (-(150 * σ)) := by linarith
  calc _ ≤ (1 + A * Cg * (l + 1)) * J ^ (-(150 * σ)) * cV * (l + 2) * J ^ σ := by
        gcongr
    _ = (1 + A * Cg * (l + 1)) * cV * (l + 2) * (J ^ (-(150 * σ)) * J ^ σ) := by ring
    _ = _ := by rw [← Real.rpow_add hJ0]; ring_nf

/-- **The final count** at scale `y = J^{σ/16}` (`R = y⁸`, `A = y`): every term is at most a constant times `y^{-4}`. -/
lemma total_le {y ε Cε C₀ C₂ C₈ τ : ℝ} (hy : 1 ≤ y) (hε : ε ≤ Cε * (y ^ 64)⁻¹) (hτ : τ ≤ (y ^ 4)⁻¹)
    (hCε : 0 ≤ Cε) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hC : 2 * Cε + 5 * C₀ + 5 * C₂ + 10 * C₀ * Cε + 1 + C₈ ≤ y ^ 2) :
    2 * ε + (1 + 4 * y ^ 4) * (C₀ * (y ^ 8)⁻¹ + 2 * (C₂ / (2 * y ^ 8) ^ (2 : ℝ)) + C₀ * (y ^ 8) ^ 6 * (2 * ε)) + τ +
      y ^ (-4 : ℝ) * C₈ ≤ (y ^ 2)⁻¹ := by
  have hy0 : 0 < y := by linarith
  set u := y⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hy0
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hy
  have hyu : y * u = 1 := mul_inv_cancel₀ hy0.ne'
  have hpow : ∀ k : ℕ, (y ^ k)⁻¹ = u ^ k := fun k => by rw [hu, inv_pow]
  have hr2 : (2 * y ^ 8) ^ (2 : ℝ) = 4 * y ^ 16 := by
    rw [Real.rpow_two]
    ring
  have hr4 : y ^ (-4 : ℝ) = u ^ 4 := by
    rw [Real.rpow_neg hy0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hpow]
  rw [hr2, hr4, hpow, hpow]
  rw [hpow] at hε hτ
  have hu4 : ∀ k : ℕ, 4 ≤ k → u ^ k ≤ u ^ 4 := fun k hk => pow_le_pow_of_le_one hu0.le hu1 hk
  -- the products of powers of `y` and `u`
  have hyk : ∀ a b : ℕ, a ≤ b → y ^ a * u ^ b = u ^ (b - a) := fun a b hab => by
    rw [← Nat.add_sub_cancel' hab, pow_add, ← mul_assoc, ← mul_pow, hyu, one_pow, one_mul, Nat.add_sub_cancel_left]
  have hε' : ε ≤ Cε * u ^ 64 := hε
  have t1 : 2 * ε ≤ 2 * Cε * u ^ 4 := by
    have := mul_le_mul_of_nonneg_left (hu4 64 (by norm_num)) hCε
    linarith
  have t2 : (1 + 4 * y ^ 4) * (C₀ * u ^ 8) ≤ 5 * C₀ * u ^ 4 := by
    have h := hyk 4 8 (by norm_num)
    have : (1 + 4 * y ^ 4) * (C₀ * u ^ 8) = C₀ * u ^ 8 + 4 * C₀ * (y ^ 4 * u ^ 8) := by ring
    rw [this, h]
    have := mul_le_mul_of_nonneg_left (hu4 8 (by norm_num)) hC₀
    norm_num at *
    nlinarith
  have t3 : (1 + 4 * y ^ 4) * (2 * (C₂ / (4 * y ^ 16))) ≤ 5 * C₂ * u ^ 4 := by
    have hc : C₂ / (4 * y ^ 16) = C₂ / 4 * u ^ 16 := by rw [← hpow]; field_simp
    rw [hc]
    have h := hyk 4 16 (by norm_num)
    have : (1 + 4 * y ^ 4) * (2 * (C₂ / 4 * u ^ 16)) = C₂ / 2 * u ^ 16 + 2 * C₂ * (y ^ 4 * u ^ 16) := by ring
    rw [this, h]
    have h1 := mul_le_mul_of_nonneg_left (hu4 16 (by norm_num)) hC₂
    have h2 := mul_le_mul_of_nonneg_left (hu4 (16 - 4) (by norm_num)) hC₂
    have h3 : 0 ≤ C₂ * u ^ 4 := by positivity
    norm_num at h2 ⊢
    linarith
  have t4 : (1 + 4 * y ^ 4) * (C₀ * (y ^ 8) ^ 6 * (2 * ε)) ≤ 10 * C₀ * Cε * u ^ 4 := by
    have hε2 : (y ^ 8) ^ 6 * ε ≤ Cε * u ^ 16 := by
      have h := hyk 48 64 (by norm_num)
      calc (y ^ 8) ^ 6 * ε ≤ y ^ 48 * (Cε * u ^ 64) := by
            rw [← pow_mul]; exact mul_le_mul_of_nonneg_left hε' (by positivity)
        _ = Cε * u ^ 16 := by rw [mul_left_comm, h]
    have h := hyk 4 16 (by norm_num)
    have hA : 0 ≤ (1 + 4 * y ^ 4) * (2 * C₀) := by positivity
    calc (1 + 4 * y ^ 4) * (C₀ * (y ^ 8) ^ 6 * (2 * ε)) = (1 + 4 * y ^ 4) * (2 * C₀) * ((y ^ 8) ^ 6 * ε) := by ring
      _ ≤ (1 + 4 * y ^ 4) * (2 * C₀) * (Cε * u ^ 16) := mul_le_mul_of_nonneg_left hε2 hA
      _ = 2 * C₀ * Cε * u ^ 16 + 8 * C₀ * Cε * (y ^ 4 * u ^ 16) := by ring
      _ ≤ 10 * C₀ * Cε * u ^ 4 := by
          rw [h]
          have h1 := mul_le_mul_of_nonneg_left (hu4 16 (by norm_num)) (by positivity : 0 ≤ C₀ * Cε)
          have h2 := mul_le_mul_of_nonneg_left (hu4 (16 - 4) (by norm_num)) (by positivity : 0 ≤ C₀ * Cε)
          have h3 : 0 ≤ C₀ * Cε * u ^ 4 := by positivity
          norm_num at h2 ⊢
          linarith
  have hfin : (2 * Cε + 5 * C₀ + 5 * C₂ + 10 * C₀ * Cε + 1 + C₈) * u ^ 4 ≤ u ^ 2 := by
    calc _ ≤ y ^ 2 * u ^ 4 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = u ^ 2 := hyk 2 4 (by norm_num)
  have hsplit : (1 + 4 * y ^ 4) * (C₀ * u ^ 8 + 2 * (C₂ / (4 * y ^ 16)) + C₀ * (y ^ 8) ^ 6 * (2 * ε)) =
      (1 + 4 * y ^ 4) * (C₀ * u ^ 8) + (1 + 4 * y ^ 4) * (2 * (C₂ / (4 * y ^ 16))) +
        (1 + 4 * y ^ 4) * (C₀ * (y ^ 8) ^ 6 * (2 * ε)) := by ring
  rw [hsplit]
  nlinarith

end QD.Critical
