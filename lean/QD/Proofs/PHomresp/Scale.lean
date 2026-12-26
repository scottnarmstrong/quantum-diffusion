module

public import QD.Proofs.PHomresp.Consts

/-!
# Proposition 16.3: the small and the large factors in powers of `J`

For `J^{200} ≤ r`, `R_c = ⌈J^{120}⌉`, `ℓ_J = ⌈J^{0.6}⌉`, `ε_I = C_I J^{-3}` and `δ = C_A J^{-c_av}`, every small factor of `errU_le`
is at most `ε₀ = C_s J^{-c_av}` (`smalls`); the large factors are powers of `X = J^{ν_h}` (`bigs`), and `final_le` puts them
together: `2^{40} Z⁴ ε₀ ≤ C J^{-c_av/2}` once `4(N + 11)ν_h ≤ c_av/2`.
-/

@[expose] public section

namespace QD.PHomresp

variable {J r cav : ℝ}

lemma rpow_div_le (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) {a : ℝ} (ha : a ≤ 200 - cav) : J ^ a / r ≤ J ^ (-cav) := by
  have hJ0 : 0 < J := by linarith
  have h200 : 0 < J ^ (200 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  calc J ^ a / r ≤ J ^ a / J ^ (200 : ℝ) := div_le_div_of_nonneg_left (Real.rpow_nonneg hJ0.le _) h200 hr
    _ = J ^ (a - 200) := (Real.rpow_sub hJ0 _ _).symm
    _ ≤ J ^ (-cav) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)

lemma ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

/-- **The small factors.** -/
theorem smalls (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hcav0 : 0 < cav) (hcav : cav ≤ 1 / 2) {CA CI Cc : ℝ} (hCA : 0 ≤ CA)
    (hCI : 0 ≤ CI) (hCc : 0 ≤ Cc) :
    let Rc : ℝ := ⌈J ^ (120 : ℝ)⌉₊
    let εI := CI * J ^ (-3 : ℝ)
    let δ := CA * J ^ (-cav)
    let ℓ := ellOf J
    let ε₀ := (6 + 4 * CA + CI * CA + Cc * CA + CI) * J ^ (-cav)
    (CA * Rc + 1) / r ≤ ε₀ ∧ εI * CA ≤ ε₀ ∧ (1 + J) / r ≤ ε₀ ∧ CA * Rc / r ≤ ε₀ ∧ δ ≤ ε₀ ∧
      Cc * J ^ (101 : ℝ) * CA / r ≤ ε₀ ∧ 1 / r ≤ ε₀ ∧ (CA * Rc + J * CA) / r ≤ ε₀ ∧ 3 * (ℓ : ℝ) / r ≤ ε₀ ∧ εI ≤ ε₀ ∧
      CA * Rc * (1 + J) / r ≤ ε₀ := by
  intro Rc εI δ ℓ ε₀
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hr
  have hs : 0 ≤ J ^ (-cav) := Real.rpow_nonneg hJ0.le _
  have hJ120 : 1 ≤ J ^ (120 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hRc : Rc ≤ 2 * J ^ (120 : ℝ) := ceil_le_two_mul hJ120
  have hRc0 : 0 ≤ Rc := Nat.cast_nonneg _
  have hℓ : (ℓ : ℝ) ≤ 2 * J ^ Numbers.cellExp := ceil_le_two_mul (Real.one_le_rpow hJ (by norm_num [Numbers.cellExp]))
  have p120 := rpow_div_le (cav := cav) hJ hr (a := 120) (by linarith)
  have p121 := rpow_div_le (cav := cav) hJ hr (a := 121) (by linarith)
  have p101 := rpow_div_le (cav := cav) hJ hr (a := 101) (by linarith)
  have p1 := rpow_div_le (cav := cav) hJ hr (a := 1) (by linarith)
  have p0 := rpow_div_le (cav := cav) hJ hr (a := 0) (by linarith)
  have pc := rpow_div_le (cav := cav) hJ hr (a := Numbers.cellExp) (by norm_num [Numbers.cellExp]; linarith)
  rw [Real.rpow_zero] at p0
  rw [Real.rpow_one] at p1
  have hJ3 : J ^ (-3 : ℝ) ≤ J ^ (-cav) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have hJ121 : J * J ^ (120 : ℝ) = J ^ (121 : ℝ) := by
    rw [show (121 : ℝ) = 1 + 120 by norm_num, Real.rpow_add hJ0, Real.rpow_one]
  have hJJ : J ≤ J ^ (120 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ (show (1 : ℝ) ≤ 120 by norm_num)
  have hJ1 : 1 ≤ J ^ (121 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hc : ∀ a : ℝ, 0 ≤ a → a ≤ 6 + 4 * CA + CI * CA + Cc * CA + CI → a * J ^ (-cav) ≤ ε₀ :=
    fun a _ ha => mul_le_mul_of_nonneg_right ha hs
  have hCICA : 0 ≤ CI * CA := mul_nonneg hCI hCA
  have hCcCA : 0 ≤ Cc * CA := mul_nonneg hCc hCA
  have dv : ∀ {x y : ℝ}, x ≤ y → x / r ≤ y / r := fun h => div_le_div_of_nonneg_right h hr0.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (dv (show CA * Rc + 1 ≤ (2 * CA + 1) * J ^ (120 : ℝ) by nlinarith)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left p120 (by positivity)).trans (hc _ (by positivity) (by nlinarith))
  · change CI * J ^ (-3 : ℝ) * CA ≤ ε₀
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hJ3 hCICA).trans (hc _ hCICA (by linarith))
  · refine (dv (show 1 + J ≤ 2 * J by linarith)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left p1 (by norm_num)).trans (hc _ (by norm_num) (by linarith))
  · refine (dv (show CA * Rc ≤ 2 * CA * J ^ (120 : ℝ) by nlinarith)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left p120 (by positivity)).trans (hc _ (by positivity) (by linarith))
  · exact hc _ hCA (by linarith)
  · rw [show Cc * J ^ (101 : ℝ) * CA / r = Cc * CA * (J ^ (101 : ℝ) / r) by ring]
    exact (mul_le_mul_of_nonneg_left p101 hCcCA).trans (hc _ hCcCA (by linarith))
  · rw [show (1 : ℝ) / r = 1 * (1 / r) by ring]
    exact (mul_le_mul_of_nonneg_left p0 (by norm_num)).trans (hc _ (by norm_num) (by linarith))
  · refine (dv (show CA * Rc + J * CA ≤ 3 * CA * J ^ (120 : ℝ) by nlinarith)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left p120 (by positivity)).trans (hc _ (by positivity) (by linarith))
  · refine (dv (show 3 * (ℓ : ℝ) ≤ 6 * J ^ Numbers.cellExp by linarith)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left pc (by norm_num)).trans (hc _ (by norm_num) (by linarith))
  · exact (mul_le_mul_of_nonneg_left hJ3 hCI).trans (hc _ hCI (by linarith))
  · refine (dv (show CA * Rc * (1 + J) ≤ 4 * CA * J ^ (121 : ℝ) by
      have h1 : CA * Rc ≤ CA * (2 * J ^ (120 : ℝ)) := mul_le_mul_of_nonneg_left hRc hCA
      have h2 : CA * Rc * (1 + J) ≤ CA * (2 * J ^ (120 : ℝ)) * (2 * J) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      have h3 : CA * (2 * J ^ (120 : ℝ)) * (2 * J) = 4 * CA * J ^ (121 : ℝ) := by rw [← hJ121]; ring
      exact h2.trans h3.le)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left p121 (by positivity)).trans (hc _ (by positivity) (by linarith))

/-- The constant of the large factors. -/
noncomputable def bigK (Cb Cp cstar c₀ : ℝ) : ℝ := 8 * Cb * Cp + 2 * Cp + 2 ^ 10 + 343 + 2 / cstar + 2 / c₀ + 1

lemma pow_le_pow_big {X : ℝ} (hX : 1 ≤ X) {a N : ℕ} (h : a ≤ N + 11) : X ^ a ≤ X ^ (N + 11) :=
  pow_le_pow_right₀ hX h

/-- **The large factors.** -/
theorem bigs {X K Pu Cp Cb cstar c₀ : ℝ} {N : ℕ} {ζ : ℂ} (hX : 1 ≤ X) (hK0 : 0 ≤ K) (hK : K ≤ X) (hζ : ‖ζ‖ ≤ X)
    (hζre : c₀ / X ≤ ζ.re) (hPu0 : 0 ≤ Pu) (hPu : Pu ≤ Cp * X ^ N) (hCp : 0 ≤ Cp) (hCb : 0 ≤ Cb) (hc : 0 < cstar)
    (hc₀ : 0 < c₀) :
    let Z := bigK Cb Cp cstar c₀ * X ^ (N + 11)
    1 ≤ Z ∧ 2 ^ 3 * Cb * Pu ≤ Z ∧ Pu ≤ Z ∧ ‖ζ‖ ≤ Z ∧ 0 < min (cstar / 2) (ζ.re / 2) ∧
      (min (cstar / 2) (ζ.re / 2))⁻¹ ≤ Z ∧ K * (1 + K) ^ 10 ≤ Z ∧ 2 * K * Pu ≤ Z ∧ (2 * K + 5) ^ 3 ≤ Z := by
  intro Z
  have hX0 : 0 < X := by linarith
  have hXN : 1 ≤ X ^ (N + 11) := one_le_pow₀ hX
  have hp : ∀ a : ℕ, a ≤ N + 11 → X ^ a ≤ X ^ (N + 11) := fun a h => pow_le_pow_big hX h
  have i1 : 0 ≤ 2 / cstar := by positivity
  have i2 : 0 ≤ 2 / c₀ := by positivity
  have hkey : ∀ a : ℝ, 0 ≤ a → a ≤ bigK Cb Cp cstar c₀ → ∀ k : ℕ, k ≤ N + 11 → a * X ^ k ≤ Z := fun a ha hab k hk =>
    mul_le_mul hab (hp k hk) (by positivity) (by unfold bigK; positivity)
  have hPu' : Pu ≤ Cp * X ^ N := hPu
  have hre : 0 < ζ.re := lt_of_lt_of_le (by positivity) hζre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hkey 1 zero_le_one (by unfold bigK; nlinarith) 0 (by omega)
    simpa using this
  · calc 2 ^ 3 * Cb * Pu ≤ (8 * Cb * Cp) * X ^ N := by nlinarith
      _ ≤ Z := hkey _ (by positivity) (by unfold bigK; nlinarith) N (by omega)
  · calc Pu ≤ (2 * Cp) * X ^ N := by nlinarith [pow_pos hX0 N]
      _ ≤ Z := hkey _ (by positivity) (by unfold bigK; nlinarith) N (by omega)
  · calc ‖ζ‖ ≤ 1 * X ^ 1 := by simpa using hζ
      _ ≤ Z := hkey _ zero_le_one (by unfold bigK; nlinarith) 1 (by omega)
  · exact lt_min (by positivity) (by positivity)
  · have h1 : (min (cstar / 2) (ζ.re / 2))⁻¹ ≤ (2 / cstar + 2 / c₀) * X ^ 1 := by
      rw [pow_one]
      rcases min_choice (cstar / 2) (ζ.re / 2) with h | h <;> rw [h]
      · rw [inv_div]
        nlinarith
      · rw [inv_div]
        have : 2 / ζ.re ≤ 2 / c₀ * X := by
          rw [div_le_iff₀ hre]
          have := mul_le_mul_of_nonneg_left hζre (show 0 ≤ 2 / c₀ * X by positivity)
          rw [show 2 / c₀ * X * (c₀ / X) = 2 by field_simp] at this
          linarith
        nlinarith
    exact h1.trans (hkey _ (by positivity) (by unfold bigK; nlinarith) 1 (by omega))
  · calc K * (1 + K) ^ 10 ≤ X * (2 * X) ^ 10 := by gcongr; linarith
      _ = 2 ^ 10 * X ^ 11 := by ring
      _ ≤ Z := hkey _ (by norm_num) (by unfold bigK; nlinarith) 11 (by omega)
  · calc 2 * K * Pu ≤ 2 * X * (Cp * X ^ N) := by gcongr
      _ = (2 * Cp) * X ^ (N + 1) := by ring
      _ ≤ Z := hkey _ (by positivity) (by unfold bigK; nlinarith) (N + 1) (by omega)
  · calc (2 * K + 5) ^ 3 ≤ (7 * X) ^ 3 := by gcongr; linarith
      _ = 343 * X ^ 3 := by ring
      _ ≤ Z := hkey _ (by norm_num) (by unfold bigK; nlinarith) 3 (by omega)

/-- **The final power of `J`.** -/
theorem final_le (hJ : 1 ≤ J) {νh Kb Csm : ℝ} {N : ℕ} (hνc : 4 * ((N : ℝ) + 11) * νh ≤ cav / 2) (hCsm : 0 ≤ Csm) :
    2 ^ 40 * (Kb * (J ^ νh) ^ (N + 11)) ^ 4 * (Csm * J ^ (-cav)) ≤ 2 ^ 40 * Kb ^ 4 * Csm * J ^ (-(cav / 2)) := by
  have hJ0 : 0 < J := by linarith
  have e : ((J ^ νh) ^ (N + 11)) ^ 4 = J ^ (4 * ((N : ℝ) + 11) * νh) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    congr 1
    push_cast
    ring
  have h1 : J ^ (4 * ((N : ℝ) + 11) * νh) * J ^ (-cav) ≤ J ^ (-(cav / 2)) := by
    rw [← Real.rpow_add hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  rw [mul_pow, e]
  have h0 : 0 ≤ 2 ^ 40 * Kb ^ 4 * Csm := by positivity
  calc 2 ^ 40 * (Kb ^ 4 * J ^ (4 * ((N : ℝ) + 11) * νh)) * (Csm * J ^ (-cav)) =
      2 ^ 40 * Kb ^ 4 * Csm * (J ^ (4 * ((N : ℝ) + 11) * νh) * J ^ (-cav)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0

end QD.PHomresp
