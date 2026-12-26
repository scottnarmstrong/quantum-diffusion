module

public import QD.Proofs.M8Square.NumLarge

/-!
# Lemma 13.10, item (8): the heights and the observation side

`h_j(u) = (1 - u + η_j)^{-1/2}` on `[s₀, s_fin]`, `j ≤ j_fin`: `h_j ≤ ℓ ≤ n = ⌈ℓ^{100}⌉` (`height_le_side`),
`ℓ_in/2 ≤ h_j` (`half_le_height`, `η_j ≤ 2ℓ_in^{-2}`), `h_j(s₀) < ℓ_in` (`height_start_lt`); and
`ℓ_in ≤ n_obs` for large `M` (`ellIn_le_nObs`, both cases of (13.1)).
-/

@[expose] public section

open Filter

namespace QD.M8Square

lemma height_eq_inv_sqrt {τ η : ℝ} (h : 0 ≤ τ + η) : heightLength τ η = (√(τ + η))⁻¹ := by
  rw [heightLength, Real.rpow_neg h, Real.sqrt_eq_rpow]

lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x⁻¹) ^ 2 := by
  rw [Real.rpow_neg hx.le, Real.rpow_two, inv_pow]

/-- `h_j(u) ≤ ℓ ≤ ⌈ℓ^{100}⌉` for `u ≤ s_fin`. -/
lemma height_le_side {ℓ u η : ℝ} (hℓ : 1 ≤ ℓ) (hu : u ≤ M8.finTime ℓ) (hη : 0 ≤ η) :
    heightLength (1 - u) η ≤ M8.sideLength ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hb : ℓ⁻¹ ^ 2 ≤ 1 - u + η := by
    unfold M8.finTime at hu
    rw [← rpow_neg_two_eq hℓ0]
    linarith
  have hpos : 0 < ℓ⁻¹ ^ 2 := by positivity
  rw [height_eq_inv_sqrt (by linarith)]
  have h1 : ℓ⁻¹ ≤ √(1 - u + η) := by
    rw [← Real.sqrt_sq (inv_nonneg.2 hℓ0.le)]
    exact Real.sqrt_le_sqrt hb
  have h2 : (√(1 - u + η))⁻¹ ≤ ℓ := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) h1) hℓ0]
    exact h1
  refine h2.trans ((?_ : ℓ ≤ ℓ ^ (100 : ℝ)).trans (Nat.le_ceil _))
  conv_lhs => rw [← Real.rpow_one ℓ]
  exact Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)

/-- `ℓ_in/2 ≤ h_j(u)` for `s₀ ≤ u`, `η_j ≤ 2ℓ_in^{-2}`. -/
lemma half_le_height {L u η : ℝ} (hL : 0 < L) (hu : M8.startTime L ≤ u) (hu1 : u < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ 2 * L ^ (-2 : ℝ)) : L / 2 ≤ heightLength (1 - u) η := by
  have hb : 1 - u + η ≤ (2 / L) ^ 2 := by
    unfold M8.startTime at hu
    rw [rpow_neg_two_eq hL] at hu hη
    have : (2 / L) ^ 2 = 4 * L⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg L⁻¹]
  have hpos : 0 < 1 - u + η := by linarith
  rw [height_eq_inv_sqrt hpos.le]
  have h1 : √(1 - u + η) ≤ 2 / L := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / L)]
    exact Real.sqrt_le_sqrt hb
  have h2 := inv_anti₀ (Real.sqrt_pos.2 hpos) h1
  rw [inv_div] at h2
  exact h2

/-- `h_j(s₀) < ℓ_in`. -/
lemma height_start_lt {L η : ℝ} (hL : 0 < L) (hη : 0 < η) : heightLength (1 - M8.startTime L) η < L := by
  have e : 1 - M8.startTime L + η = L⁻¹ ^ 2 + η := by
    unfold M8.startTime
    rw [rpow_neg_two_eq hL]
    ring
  have hb : L⁻¹ ^ 2 < 1 - M8.startTime L + η := by rw [e]; linarith
  have hpos : 0 < 1 - M8.startTime L + η := lt_trans (by positivity) hb
  rw [height_eq_inv_sqrt hpos.le]
  have h1 : L⁻¹ < √(1 - M8.startTime L + η) := by
    rw [← Real.sqrt_sq (inv_nonneg.2 hL.le)]
    exact Real.sqrt_lt_sqrt (by positivity) hb
  rw [inv_lt_comm₀ (Real.sqrt_pos.2 hpos) hL]
  exact h1

/-- The growth needed by `ellIn_le_nObs`. -/
lemma eventually_nObs (cbox : ℝ) (hcbox : 0 < cbox) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (0.72 : ℝ) ∧
      (x ^ (10 : ℝ) ^ (-9 : ℤ) + 1) * (1 + Real.log x) ≤ cbox * x ^ (0.9 : ℝ) := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.72)).eventually_ge_atTop 2
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.7)).eventually_ge_atTop (4 / cbox)
  filter_upwards [h1, h2, QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow 1 (by norm_num : (0 : ℝ) < 0.1),
    eventually_ge_atTop (1 : ℝ)] with x h1 h2 h3 hx
  refine ⟨h1, ?_⟩
  have hx0 : 0 < x := by linarith
  have ha : x ^ (10 : ℝ) ^ (-9 : ℤ) ≤ x ^ (0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hb : 1 ≤ x ^ (0.1 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have e1 : x ^ (0.1 : ℝ) * x ^ (0.1 : ℝ) * x ^ (0.7 : ℝ) = x ^ (0.9 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have h4 : 4 ≤ cbox * x ^ (0.7 : ℝ) := by rwa [div_le_iff₀' hcbox] at h2
  have hp : 0 ≤ x ^ (10 : ℝ) ^ (-9 : ℤ) := Real.rpow_nonneg hx0.le _
  calc (x ^ (10 : ℝ) ^ (-9 : ℤ) + 1) * (1 + Real.log x) ≤ (2 * x ^ (0.1 : ℝ)) * (2 * x ^ (0.1 : ℝ)) := by
        apply mul_le_mul <;> nlinarith
    _ = x ^ (0.1 : ℝ) * x ^ (0.1 : ℝ) * 4 := by ring
    _ ≤ x ^ (0.1 : ℝ) * x ^ (0.1 : ℝ) * (cbox * x ^ (0.7 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = cbox * x ^ (0.9 : ℝ) := by rw [← e1]; ring

/-- **`ℓ_in ≤ n_obs`** for large `M` (both cases of (13.1)). -/
lemma ellIn_le_nObs {M : ℕ} {b₁ b₂ cbox Θ ℓ : ℝ} (hset : M8.IsSetup M b₁ b₂ cbox Θ ℓ) (hcell : 1 ≤ M8.cellSide Θ)
    (hM1 : 1 ≤ (M : ℝ)) (h72 : 2 ≤ (M : ℝ) ^ (0.72 : ℝ))
    (hgrow : ((M : ℝ) ^ (10 : ℝ) ^ (-9 : ℤ) + 1) * (1 + Real.log M) ≤ cbox * (M : ℝ) ^ (0.9 : ℝ)) :
    M8.ellIn M Θ ≤ M8.nObs M Θ cbox := by
  obtain ⟨-, -, hcbox, hΘ, -, -⟩ := hset
  have hΘ1 : 1 ≤ Θ := (Real.one_le_rpow hM1 (by norm_num)).trans hΘ
  have hΘ0 : 0 < Θ := by linarith
  unfold M8.ellIn M8.nObs
  split_ifs with hs
  · -- `n_obs = k⌊Θ^{1.05}/k⌋ ≥ Θ^{1.05} - k`, `k ≤ Θ^{1/4}`
    set k := M8.cellSide Θ with hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hcell
    have hkΘ : (k : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hΘ0.le _)
    have hfl : (Θ ^ (1.05 : ℝ) / k - 1) ≤ (⌊Θ ^ (1.05 : ℝ) / k⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (Θ ^ (1.05 : ℝ) / k)
      linarith
    have hn : Θ ^ (1.05 : ℝ) - k ≤ ((k * ⌊Θ ^ (1.05 : ℝ) / (k : ℝ)⌋₊ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hfl (by linarith : (0 : ℝ) ≤ k)
      rw [mul_sub, mul_div_cancel₀ _ (by linarith : (k : ℝ) ≠ 0), mul_one] at this
      exact this
    have h08 : 2 ≤ Θ ^ (0.8 : ℝ) := by
      refine h72.trans ?_
      have : (M : ℝ) ^ (0.72 : ℝ) = ((M : ℝ) ^ (0.9 : ℝ)) ^ (0.8 : ℝ) := by
        rw [← Real.rpow_mul (by linarith)]
        norm_num
      rw [this]
      exact Real.rpow_le_rpow (by positivity) hΘ (by norm_num)
    have e : Θ ^ (1.05 : ℝ) = Θ ^ (0.8 : ℝ) * Θ ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hΘ0]; norm_num
    have h1 : Θ ^ (10 : ℝ) ^ (-9 : ℤ) ≤ Θ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
    have hq : 0 ≤ Θ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hΘ0.le _
    nlinarith
  · -- `n_obs = ⌊c_box Θ / log(eM)⌋ ≥ c_box M^{0.9}/(1 + log M) - 1`
    have hM0 : 0 < (M : ℝ) := by linarith
    have hlog : Real.log (Real.exp 1 * M) = 1 + Real.log M := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
    have hl0 : 0 < 1 + Real.log M := by linarith [Real.log_nonneg hM1]
    rw [hlog]
    have hfl : cbox * Θ / (1 + Real.log M) - 1 ≤ (⌊cbox * Θ / (1 + Real.log M)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (cbox * Θ / (1 + Real.log M))
      linarith
    have h1 : (M : ℝ) ^ (10 : ℝ) ^ (-9 : ℤ) + 1 ≤ cbox * Θ / (1 + Real.log M) := by
      rw [le_div_iff₀ hl0]
      exact hgrow.trans (mul_le_mul_of_nonneg_left hΘ hcbox.le)
    linarith

end QD.M8Square
