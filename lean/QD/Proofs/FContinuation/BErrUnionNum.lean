module

public import QD.Proofs.FContinuation.BErrUnionMesh
public import QD.Proofs.FContinuation.Constants
public import QD.Defs.M7.Continuation

/-!
# Proposition 11.5, part (b): the numerics of the union

The constants of the mesh: `K = C₁(n² + R_v + 1)` (with `C₁ ≥ C₀ +` the cube-gap constant,
so `K ≥ K_g`, `K ≥ C₀n²`, `K ≥ C₀(R_v + 1)`), `ρ = 1/(4n)` and the spacing `δ = ρ/(3000K¹³) = 1/(12000 n K¹³)`. Then
`s' - s₂ ≤ δ` gives `3000(s' - s₂)K¹³ ≤ ρ ≤ 1`, and `ρ ≤ h_a^{-0.2}/4` since `h_a ≤ n` (`mesh_rho`). With `R_v = R²`,
`n ≤ e^R` (`log(n + M) ≤ R`): `n² + R² + 1 ≤ 3e^{2R}`, so the number `n · (⌈1/δ⌉ + 1) · 2²` of intervals, mesh points and pairs
is at most `48008 (3C₁)¹³ e^{28R}` (`count_mesh_le`). The errors: `(1 + ρ)e/4 + ρ + C₀² dv ≤ e` for `ρ ≤ e/4`, `ρ ≤ 1`,
`C₀² dv ≤ e/4` (`err_sum_le`), and `C₀² J^{0.00003} h^{-1/2} ≤ h^{-0.2}/4` for `h ≥ J/2`, `J` large (`dv_le`). The failure
probabilities add up to `K e^{KR - κw}` (`fail_sum_le`).
-/

@[expose] public section

open scoped NNReal

namespace QD.FContinuation

/-- **The mesh constants**: `δ = 1/(12000 n K¹³)` is positive, `s' - s₂ ≤ δ` gives `3000(s' - s₂)K¹³ ≤ 1/(4n)`, and
`1/(4n) ≤ 1`, `1/(4n) ≤ h^{-0.2}/4` for `0 < h ≤ n`. -/
lemma mesh_rho {n : ℕ} (hn : 1 ≤ n) {K : ℝ} (hK : 1 ≤ K) :
    0 < 1 / (12000 * (n : ℝ) * K ^ 13) ∧
    (∀ d : ℝ, d ≤ 1 / (12000 * (n : ℝ) * K ^ 13) → 3000 * d * K ^ 13 ≤ 1 / (4 * n)) ∧ 1 / (4 * (n : ℝ)) ≤ 1 ∧
    ∀ h : ℝ, 0 < h → h ≤ n → 1 / (4 * (n : ℝ)) ≤ h ^ (-0.2 : ℝ) / 4 := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK13 : 0 < K ^ 13 := by positivity
  refine ⟨by positivity, fun d hd => ?_, ?_, fun h h0 hhn => ?_⟩
  · have hK0 : K ≠ 0 := by positivity
    have hn0' : (n : ℝ) ≠ 0 := by positivity
    have e : 3000 * (1 / (12000 * (n : ℝ) * K ^ 13)) * K ^ 13 = 1 / (4 * (n : ℝ)) := by
      field_simp
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hK13.le
  · rw [div_le_one (by positivity)]
    linarith
  · have h1 : (n : ℝ) ^ (-0.2 : ℝ) ≤ h ^ (-0.2 : ℝ) := Real.rpow_le_rpow_of_nonpos h0 hhn (by norm_num)
    have h2 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-0.2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn0 (by norm_num)
    rw [Real.rpow_neg_one] at h2
    rw [one_div, mul_inv]
    have : (4 : ℝ)⁻¹ * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ / 4 := by ring
    rw [this]
    linarith

/-- The number of mesh points of an interval of length at most one. -/
lemma meshCount_le {sa sb : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (h : (sb : ℝ) - sa ≤ 1) :
    meshCount sa sb δ ≤ ⌈1 / δ⌉₊ + 1 := by
  unfold meshCount
  have := Nat.ceil_mono (div_le_div_of_nonneg_right h hδ.le)
  omega

/-- **The count** of intervals, mesh points and pairs: `n (⌈12000 n K¹³⌉ + 1) · 4 ≤ 48008 (3C₁)¹³ e^{28R}` for
`K = C₁(n² + R² + 1)`, `C₁ ≥ 1`, `n ≤ e^R`. -/
lemma count_mesh_le {n : ℕ} (hn : 1 ≤ n) {R C₁ : ℝ} (hR : 0 ≤ R) (hC₁ : 1 ≤ C₁) (hnR : (n : ℝ) ≤ Real.exp R) :
    (n : ℝ) * ((⌈12000 * (n : ℝ) * (C₁ * ((n : ℝ) ^ 2 + R ^ 2 + 1)) ^ 13⌉₊ + 1 : ℕ) : ℝ) * 4 ≤
      48008 * (3 * C₁) ^ 13 * Real.exp (28 * R) := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set K := C₁ * ((n : ℝ) ^ 2 + R ^ 2 + 1) with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    exact one_le_mul_of_one_le_of_one_le hC₁ (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hK13 : 1 ≤ K ^ 13 := one_le_pow₀ hK1
  have hc : ((⌈12000 * (n : ℝ) * K ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ 12002 * n * K ^ 13 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 12000 * (n : ℝ) * K ^ 13 by positivity)
    push_cast
    linarith [mul_le_mul hn0 hK13 zero_le_one (by linarith)]
  have hRe : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have he1 : 1 ≤ Real.exp R := Real.one_le_exp hR
  have hE2 : Real.exp (2 * R) = Real.exp R ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hsum : (n : ℝ) ^ 2 + R ^ 2 + 1 ≤ 3 * Real.exp (2 * R) := by
    rw [hE2]
    linarith [pow_le_pow_left₀ (by linarith) hnR 2, pow_le_pow_left₀ hR hRe 2, one_le_pow₀ (n := 2) he1]
  have hK : K ≤ 3 * C₁ * Real.exp (2 * R) := by
    rw [hKdef]
    linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ C₁ by linarith)]
  have hK13' : K ^ 13 ≤ (3 * C₁) ^ 13 * Real.exp (26 * R) := by
    calc K ^ 13 ≤ (3 * C₁ * Real.exp (2 * R)) ^ 13 := pow_le_pow_left₀ (by linarith) hK 13
      _ = (3 * C₁) ^ 13 * Real.exp (26 * R) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
  have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * R) := by
    rw [hE2]
    exact pow_le_pow_left₀ (by linarith) hnR 2
  calc (n : ℝ) * ((⌈12000 * (n : ℝ) * K ^ 13⌉₊ + 1 : ℕ) : ℝ) * 4 ≤ (n : ℝ) * (12002 * n * K ^ 13) * 4 := by gcongr
    _ = 48008 * ((n : ℝ) ^ 2 * K ^ 13) := by ring
    _ ≤ 48008 * (Real.exp (2 * R) * ((3 * C₁) ^ 13 * Real.exp (26 * R))) := by gcongr
    _ = 48008 * (3 * C₁) ^ 13 * Real.exp (28 * R) := by
        rw [mul_left_comm (Real.exp (2 * R)), ← Real.exp_add]
        ring_nf

/-- **The errors add up**: `(1 + ρ)e/4 + ρ + D ≤ e` for `0 ≤ e`, `ρ ≤ e/4`, `ρ ≤ 1`, `D ≤ e/4`. -/
lemma err_sum_le {e ρ D : ℝ} (he : 0 ≤ e) (hρ : ρ ≤ e / 4) (hρ1 : ρ ≤ 1) (hD : D ≤ e / 4) :
    (1 + ρ) * (e / 4) + ρ + D ≤ e := by
  nlinarith [mul_le_mul_of_nonneg_right hρ1 he]

/-- **The trace term**: `C₀² J^{0.00003} h^{-1/2} ≤ h^{-0.2}/4` for `h ≥ J/2` and `J` large. -/
lemma dv_le (C₀ : ℝ) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ h : ℝ, J / 2 ≤ h →
      C₀ ^ 2 * (J ^ (0.00003 : ℝ) * h ^ (-(1 / 2 : ℝ))) ≤ h ^ (-0.2 : ℝ) / 4 := by
  obtain ⟨J₀, hJ₀, hK⟩ := exists_le_rpow (8 * C₀ ^ 2) (δ := 0.2) (by norm_num)
  refine ⟨J₀, hJ₀, fun J hJ h hh => ?_⟩
  have hJ1 : 1 ≤ J := hJ₀.trans hJ
  have hJ0 : 0 < J := by linarith
  have hh0 : 0 < h := by linarith
  have h8 := hK J hJ
  have hsplit : h ^ (-0.2 : ℝ) = h ^ (0.3 : ℝ) * h ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hh0]; norm_num
  have h2 : (2 : ℝ) ^ (0.3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (0.3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h2p : 0 < (2 : ℝ) ^ (0.3 : ℝ) := by positivity
  have hJh : J ^ (0.3 : ℝ) / 2 ≤ h ^ (0.3 : ℝ) := by
    calc J ^ (0.3 : ℝ) / 2 ≤ J ^ (0.3 : ℝ) / 2 ^ (0.3 : ℝ) := by gcongr
      _ = (J / 2) ^ (0.3 : ℝ) := (Real.div_rpow hJ0.le (by norm_num) _).symm
      _ ≤ h ^ (0.3 : ℝ) := Real.rpow_le_rpow (by linarith) hh (by norm_num)
  have hJs : J ^ (0.3 : ℝ) = J ^ (0.2 : ℝ) * J ^ (0.1 : ℝ) := by
    rw [← Real.rpow_add hJ0]; norm_num
  have hJt : J ^ (0.00003 : ℝ) ≤ J ^ (0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hJt0 : 0 ≤ J ^ (0.00003 : ℝ) := by positivity
  have key : C₀ ^ 2 * J ^ (0.00003 : ℝ) ≤ h ^ (0.3 : ℝ) / 4 := by
    have : 8 * C₀ ^ 2 * J ^ (0.00003 : ℝ) ≤ J ^ (0.2 : ℝ) * J ^ (0.1 : ℝ) :=
      mul_le_mul h8 hJt hJt0 (by positivity)
    linarith
  have hp : 0 ≤ h ^ (-(1 / 2 : ℝ)) := by positivity
  rw [hsplit]
  calc C₀ ^ 2 * (J ^ (0.00003 : ℝ) * h ^ (-(1 / 2 : ℝ))) = (C₀ ^ 2 * J ^ (0.00003 : ℝ)) * h ^ (-(1 / 2 : ℝ)) := by
        ring
    _ ≤ (h ^ (0.3 : ℝ) / 4) * h ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right key hp
    _ = h ^ (0.3 : ℝ) * h ^ (-(1 / 2 : ℝ)) / 4 := by ring

/-- **The failure probabilities add up**: the mesh term `C₂e^{28R} · C e^{CR - cw}` and part (a)'s `K_A e^{K_A R - c_A w}`. -/
lemma fail_sum_le {C₂ C c KA cA R w : ℝ} (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (hKA : 0 ≤ KA) (hR : 0 ≤ R) (hw : 0 ≤ w) :
    C₂ * Real.exp (28 * R) * (C * Real.exp (C * R - c * w)) + KA * Real.exp (KA * R - cA * w) ≤
      (2 * (C₂ * C + C + KA + 28)) * Real.exp ((2 * (C₂ * C + C + KA + 28)) * R - min c cA * w) := by
  set K := C₂ * C + C + KA + 28 with hK
  have hCK : 0 ≤ C₂ * C := mul_nonneg hC₂ hC
  have e1 : C₂ * Real.exp (28 * R) * (C * Real.exp (C * R - c * w)) =
      (C₂ * C) * Real.exp ((28 + C) * R - c * w) := by
    rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
  have t1 : (C₂ * C) * Real.exp ((28 + C) * R - c * w) ≤ K * Real.exp ((2 * K) * R - min c cA * w) := by
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    nlinarith [mul_nonneg (min_le_left c cA |> sub_nonneg.2) hw, mul_nonneg hCK hR, mul_nonneg hKA hR]
  have t2 : KA * Real.exp (KA * R - cA * w) ≤ K * Real.exp ((2 * K) * R - min c cA * w) := by
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    nlinarith [mul_nonneg (min_le_right c cA |> sub_nonneg.2) hw, mul_nonneg hCK hR, mul_nonneg hC hR]
  rw [e1]
  linarith

/-- The low bound `n⁻² ≤ 1 - s + η` up to the final time. -/
lemma low_of_le_finalTime {n : ℕ} {η s : ℝ} (hη0 : 0 ≤ η) (hη : η = 0 ∨ (n : ℝ) ^ (-2 : ℝ) ≤ η)
    (hs : s ≤ M7.finalTime n η) : (n : ℝ) ^ (-2 : ℝ) ≤ 1 - s + η := by
  unfold M7.finalTime at hs
  rcases hη with h | h
  · rw [ite_eq_left h] at hs; rw [h]; linarith
  · split_ifs at hs with h'
    · linarith
    · linarith

end QD.FContinuation
