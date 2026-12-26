module

public import QD.Proofs.M6Relative.RealArith
public import QD.Proofs.M6Relative.MatrixTime

/-!
# Lemma 10.7 at `η = 0`: the conditions on `M` and the final arithmetic

* `log_rpow_le`: `(1 + log M)^C ≤ B M^p` for `M ≥ 1`.
* `real_small`: eventually `C_p(1 + log M)^C + 1 ≤ M^{0.001}` (the middle width `D₁` is at most the cell side `ℓ`).
* `real_outer`: the outer enlargement `ℓ + 2D₂ + 1 ≤ M^{2b + 3 + C₂}` (`D₂ = max D₁ ⌈C_{p,2}M^{2b+2}(1 + log(n + M))^{C₂}⌉`,
  `log(n + 1) ≤ M^{0.95}`).
* `real_final`: Step 5 with `δ = (n + M)^{-(2bκ + 3)}`, `L = M^{2b}`: `(1 + C_mn²δ)BM^{-0.516} + (1 + C_mn²)2C_d(10L + 4)^κδ ≤
  ((1 + C_m)B + (1 + C_m)2C_d14^κ)M^{-0.516}`.
* `real_count`: the union over the doubling intervals and the mesh: `(K + 1)(X^{k'} + 2)·3n³·2n³e^{-u²/2} ≤ X^{k' + 10}e^{-M^{0.96}/2}`.
-/

@[expose] public section

namespace QD.M6Relative

/-- A power of the logarithm is at most a power of `M`. -/
lemma log_rpow_le {C p : ℝ} (hC : 0 < C) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 1 ≤ M → (1 + Real.log M) ^ C ≤ B * M ^ p := by
  set e : ℝ := p / C with he
  have he0 : 0 < e := div_pos hp hC
  refine ⟨(1 + e⁻¹) ^ C, Real.rpow_pos_of_pos (by positivity) _, fun M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have hl0 : 0 ≤ Real.log M := Real.log_nonneg hM
  have h1 : Real.log M ≤ M ^ e / e := Real.log_le_rpow_div hM0.le he0
  have hMe : 1 ≤ M ^ e := Real.one_le_rpow hM he0.le
  have h2 : 1 + Real.log M ≤ (1 + e⁻¹) * M ^ e := by
    rw [div_eq_mul_inv] at h1
    nlinarith [inv_pos.2 he0]
  calc (1 + Real.log M) ^ C ≤ ((1 + e⁻¹) * M ^ e) ^ C := Real.rpow_le_rpow (by linarith) h2 hC.le
    _ = (1 + e⁻¹) ^ C * M ^ p := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM0.le _), ← Real.rpow_mul hM0.le, he,
        div_mul_cancel₀ _ hC.ne']

/-- Eventually `C_p(1 + log M)^C + 1 ≤ M^{0.001}`. -/
lemma real_small {Cp C : ℝ} (hCp : 0 ≤ Cp) (hC : 0 < C) :
    ∀ᶠ M : ℕ in Filter.atTop, Cp * (1 + Real.log M) ^ C + 1 ≤ (M : ℝ) ^ (0.001 : ℝ) := by
  obtain ⟨B, hB, hlog⟩ := log_rpow_le hC (show (0 : ℝ) < 0.0005 by norm_num)
  have ht : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ (0.0005 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (Cp * B + 1), Filter.eventually_ge_atTop 1] with M hM hM1
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (0 : ℝ) < M := by linarith
  have h1 := hlog M hM1r
  have hp : (M : ℝ) ^ (0.001 : ℝ) = (M : ℝ) ^ (0.0005 : ℝ) * (M : ℝ) ^ (0.0005 : ℝ) := by
    rw [← Real.rpow_add hM0]
    norm_num
  have hq : 1 ≤ (M : ℝ) ^ (0.0005 : ℝ) := Real.one_le_rpow hM1r (by norm_num)
  rw [hp]
  have h2 : Cp * (1 + Real.log M) ^ C ≤ Cp * B * (M : ℝ) ^ (0.0005 : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hCp
  nlinarith

/-- The outer enlargement is a power of `M`. -/
lemma real_outer {Cp₂ C₂ b h₀ : ℝ} {n M ℓ D₁ : ℕ} (hCp : 0 ≤ Cp₂) (hC₂ : 0 < C₂) (hb : 0 < b)
    (hM : 9 + 2 * (Cp₂ * 3 ^ C₂) ≤ (M : ℝ)) (hn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ))
    (hh₀b : h₀ ≤ (M : ℝ) ^ b) (hℓ : (ℓ : ℝ) ≤ h₀ * (M : ℝ) ^ (0.002 : ℝ) + 1) (hD₁ : D₁ ≤ ℓ) :
    (ℓ : ℝ) + 2 * (max D₁ ⌈Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂⌉₊ : ℕ) + 1 ≤
      (M : ℝ) ^ (2 * b + 3 + C₂) := by
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 ≤ Cp₂ * 3 ^ C₂ := by positivity
    linarith
  have hM0 : (0 : ℝ) < M := by linarith
  set E : ℝ := 2 * b + 2 + C₂ with hE
  have hME : 1 ≤ (M : ℝ) ^ E := Real.one_le_rpow hM1 (by linarith)
  -- the cell side
  have hℓE : (ℓ : ℝ) ≤ 2 * (M : ℝ) ^ E := by
    have h1 : (M : ℝ) ^ (0.002 : ℝ) ≤ (M : ℝ) ^ (1 : ℝ) := rpow_mono hM1 (by norm_num)
    rw [Real.rpow_one] at h1
    have h2 : h₀ * (M : ℝ) ^ (0.002 : ℝ) ≤ (M : ℝ) ^ b * M :=
      mul_le_mul hh₀b h1 (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg hM0.le _)
    have h3 : (M : ℝ) ^ b * M = (M : ℝ) ^ (b + 1) := by rw [Real.rpow_add hM0, Real.rpow_one]
    have h4 : (M : ℝ) ^ (b + 1) ≤ (M : ℝ) ^ E := rpow_mono hM1 (by linarith)
    linarith
  -- the outer width
  have hlog : 1 + Real.log ((n : ℝ) + M) ≤ 3 * M := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) + M ≤ ((n : ℝ) + 1) * M := by nlinarith
    have h2 : Real.log ((n : ℝ) + M) ≤ Real.log ((n : ℝ) + 1) + Real.log M := by
      rw [← Real.log_mul (by linarith) hM0.ne']
      exact Real.log_le_log (by linarith) h1
    have h3 : (M : ℝ) ^ (0.95 : ℝ) ≤ (M : ℝ) ^ (1 : ℝ) := rpow_mono hM1 (by norm_num)
    rw [Real.rpow_one] at h3
    have h4 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hM0
    linarith
  have hlog0 : 0 ≤ 1 + Real.log ((n : ℝ) + M) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + M by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith
  have hD₂ : Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤ Cp₂ * 3 ^ C₂ * (M : ℝ) ^ E := by
    have h1 : (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤ (3 * M) ^ C₂ := Real.rpow_le_rpow hlog0 hlog hC₂.le
    rw [Real.mul_rpow (by norm_num) hM0.le] at h1
    have e : (M : ℝ) ^ E = (M : ℝ) ^ (2 * b + 2) * (M : ℝ) ^ C₂ := by rw [hE, Real.rpow_add hM0]
    rw [e]
    have h0 : 0 ≤ Cp₂ * (M : ℝ) ^ (2 * b + 2) := by positivity
    calc Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤
        Cp₂ * (M : ℝ) ^ (2 * b + 2) * (3 ^ C₂ * (M : ℝ) ^ C₂) := mul_le_mul_of_nonneg_left h1 h0
      _ = Cp₂ * 3 ^ C₂ * ((M : ℝ) ^ (2 * b + 2) * (M : ℝ) ^ C₂) := by ring
  have hmax : ((max D₁ ⌈Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂⌉₊ : ℕ) : ℝ) ≤
      ℓ + (Cp₂ * 3 ^ C₂ * (M : ℝ) ^ E + 1) := by
    rw [Nat.cast_max]
    have hD₁r : (D₁ : ℝ) ≤ ℓ := by exact_mod_cast hD₁
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂ by
      positivity)
    have : 0 ≤ Cp₂ * 3 ^ C₂ * (M : ℝ) ^ E := by positivity
    exact max_le (by linarith) (by linarith)
  have hfin : (M : ℝ) ^ (2 * b + 3 + C₂) = M * (M : ℝ) ^ E := by
    rw [show 2 * b + 3 + C₂ = 1 + E by rw [hE]; ring, Real.rpow_add hM0, Real.rpow_one]
  rw [hfin]
  have h3 : 0 ≤ Cp₂ * 3 ^ C₂ := by positivity
  nlinarith

/-- **Step 5** in powers of `M`. -/
lemma real_final {Cm Cd κ b B : ℝ} {n M : ℕ} (hCm : 0 ≤ Cm) (hCd : 0 ≤ Cd) (hκ : 0 < κ) (hb : 0 < b) (hB : 0 ≤ B)
    (hM : 1 ≤ (M : ℝ)) :
    (1 + Cm * n ^ 2 * ((n : ℝ) + M) ^ (-(2 * b * κ + 3))) * (B * (M : ℝ) ^ (-0.516 : ℝ)) +
        (1 + Cm * n ^ 2) * (2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 4) ^ κ)) * ((n : ℝ) + M) ^ (-(2 * b * κ + 3)) ≤
      ((1 + Cm) * B + (1 + Cm) * (2 * Cd * 14 ^ κ)) * (M : ℝ) ^ (-0.516 : ℝ) := by
  have hM0 : (0 : ℝ) < M := by linarith
  set X : ℝ := (n : ℝ) + M with hX
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hn2 : (n : ℝ) ^ 2 ≤ X ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ hn0 (by linarith) 2
  have hδ0 : 0 ≤ X ^ (-(2 * b * κ + 3)) := Real.rpow_nonneg hX0.le _
  have hbk : 0 ≤ 2 * b * κ := by positivity
  -- `n²δ ≤ 1`
  have hnδ : (n : ℝ) ^ 2 * X ^ (-(2 * b * κ + 3)) ≤ 1 := by
    calc (n : ℝ) ^ 2 * X ^ (-(2 * b * κ + 3)) ≤ X ^ (2 : ℝ) * X ^ (-(2 * b * κ + 3)) :=
          mul_le_mul_of_nonneg_right hn2 hδ0
      _ = X ^ (2 + -(2 * b * κ + 3)) := (Real.rpow_add hX0 _ _).symm
      _ ≤ X ^ (0 : ℝ) := rpow_mono hX1 (by linarith)
      _ = 1 := Real.rpow_zero X
  have hMp : (0 : ℝ) ≤ (M : ℝ) ^ (-0.516 : ℝ) := Real.rpow_nonneg hM0.le _
  have h1 : (1 + Cm * n ^ 2 * X ^ (-(2 * b * κ + 3))) * (B * (M : ℝ) ^ (-0.516 : ℝ)) ≤
      (1 + Cm) * B * (M : ℝ) ^ (-0.516 : ℝ) := by
    have : Cm * n ^ 2 * X ^ (-(2 * b * κ + 3)) ≤ Cm := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right hCm hnδ
    have hBM : 0 ≤ B * (M : ℝ) ^ (-0.516 : ℝ) := mul_nonneg hB hMp
    nlinarith
  -- the second term
  have hL : (10 * (M : ℝ) ^ (2 * b) + 4) ^ κ ≤ 14 ^ κ * X ^ (2 * b * κ) := by
    have hMb : 1 ≤ (M : ℝ) ^ (2 * b) := Real.one_le_rpow hM (by linarith)
    have h2 : 10 * (M : ℝ) ^ (2 * b) + 4 ≤ 14 * X ^ (2 * b) := by
      have : (M : ℝ) ^ (2 * b) ≤ X ^ (2 * b) := Real.rpow_le_rpow hM0.le (by linarith) (by linarith)
      linarith
    calc (10 * (M : ℝ) ^ (2 * b) + 4) ^ κ ≤ (14 * X ^ (2 * b)) ^ κ := Real.rpow_le_rpow (by positivity) h2 hκ.le
      _ = 14 ^ κ * X ^ (2 * b * κ) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX0.le _), ← Real.rpow_mul hX0.le]
  have hXM : X ^ (-1 : ℝ) ≤ (M : ℝ) ^ (-0.516 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hM0 (by linarith) (by norm_num)).trans (rpow_mono hM (by norm_num))
  have h2 : (1 + Cm * n ^ 2) * (2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 4) ^ κ)) * X ^ (-(2 * b * κ + 3)) ≤
      (1 + Cm) * (2 * Cd * 14 ^ κ) * (M : ℝ) ^ (-0.516 : ℝ) := by
    have hc1 : 1 + Cm * n ^ 2 ≤ (1 + Cm) * X ^ (2 : ℝ) := by
      have : (1 : ℝ) ≤ X ^ (2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      nlinarith
    have hc2 : 2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 4) ^ κ) ≤ 2 * Cd * 14 ^ κ * X ^ (2 * b * κ) := by
      have := mul_le_mul_of_nonneg_left hL hCd
      linarith
    have hpow : X ^ (2 : ℝ) * X ^ (2 * b * κ) * X ^ (-(2 * b * κ + 3)) = X ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      ring_nf
    have h14 : 0 ≤ 2 * Cd * 14 ^ κ := by positivity
    calc (1 + Cm * n ^ 2) * (2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 4) ^ κ)) * X ^ (-(2 * b * κ + 3)) ≤
        ((1 + Cm) * X ^ (2 : ℝ)) * (2 * Cd * 14 ^ κ * X ^ (2 * b * κ)) * X ^ (-(2 * b * κ + 3)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (by positivity) (by positivity)) hδ0
      _ = (1 + Cm) * (2 * Cd * 14 ^ κ) * (X ^ (2 : ℝ) * X ^ (2 * b * κ) * X ^ (-(2 * b * κ + 3))) := by ring
      _ ≤ (1 + Cm) * (2 * Cd * 14 ^ κ) * (M : ℝ) ^ (-0.516 : ℝ) := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hXM (by positivity)
  linarith

/-- **The union over the doubling intervals and the mesh.** -/
lemma real_count {Cb k' : ℝ} {n M : ℕ} (hCb : 0 ≤ Cb) (hM : 2 * Cb + 9 ≤ (M : ℝ)) (hk' : 0 ≤ k') :
    ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) * ((((n : ℝ) + M) ^ k' + 2) * (3 * ((n ^ 3 : ℕ) *
        (2 * (n ^ 3 : ℕ)) * Real.exp (-((((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))))) ≤
      ((n : ℝ) + M) ^ (k' + 10) * Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
  have hu := union_count n M hCb (by linarith) (le_refl (5 : ℝ))
  set X : ℝ := (n : ℝ) + M with hX
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX9 : 9 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hn3 : ((n ^ 3 : ℕ) : ℝ) ≤ X ^ 3 := by
    push_cast
    exact pow_le_pow_left₀ hn0 (by linarith) 3
  have hk1 : 1 ≤ X ^ k' := Real.one_le_rpow (by linarith) hk'
  have hfac : (X ^ k' + 2) * 3 * ((n ^ 3 : ℕ) : ℝ) ≤ X ^ (k' + 5) := by
    have hX2 : 81 ≤ X ^ 2 := by nlinarith
    have h1 : (X ^ k' + 2) * 3 ≤ X ^ k' * X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX2 (by linarith : (0 : ℝ) ≤ X ^ k')
      linarith
    have e : X ^ (k' + 5) = X ^ k' * X ^ 2 * X ^ 3 := by
      rw [Real.rpow_add hX0, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e]
    exact mul_le_mul h1 hn3 (Nat.cast_nonneg _) (by positivity)
  have hexp : Real.exp (-((((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) = Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2) := by
    ring_nf
  have e1 : ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) * ((X ^ k' + 2) * (3 * ((n ^ 3 : ℕ) *
        (2 * (n ^ 3 : ℕ)) * Real.exp (-((((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))))) =
      ((X ^ k' + 2) * 3 * ((n ^ 3 : ℕ) : ℝ)) * (((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) *
        ((((n ^ 3 : ℕ) : ℝ) + ((n ^ 3 : ℕ) : ℝ)) * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))) := by
    rw [hexp]
    ring
  rw [e1]
  have e2 : X ^ (k' + 10) = X ^ (k' + 5) * X ^ (5 : ℝ) := by
    rw [← Real.rpow_add hX0]
    ring_nf
  have hu0 : 0 ≤ ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) *
      ((((n ^ 3 : ℕ) : ℝ) + ((n ^ 3 : ℕ) : ℝ)) * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) := by positivity
  calc _ ≤ X ^ (k' + 5) * (X ^ (5 : ℝ) * Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ)))) :=
        mul_le_mul hfac hu hu0 (by positivity)
    _ = _ := by rw [e2]; ring

end QD.M6Relative
