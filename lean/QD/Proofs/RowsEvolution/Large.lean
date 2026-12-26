module

public import QD.Lib.LengthLarge
public import QD.Lib.HeightLength
public import QD.Defs.M3.Families

/-!
# The lengths of Lemma 18.5: large `J` and the heights `J² ≤ h`

* `height_facts`: for `s_J ≤ s ≤ 1`, `η > 0` and `J² ≤ h = h(s)`: `h ≥ 1`, `h ≥ J/2`, `J^{ν₀} ≤ h^{10⁻⁸}`,
  `h_d ≤ max(C_d, 1) h^{10⁻⁸} h` (`h(s_J) ≤ h`), `τh² ≤ 1`.
* `upsilon_le`: `K (h^{10⁻⁸})² (h^{1/4})² ≤ h` for `K ≤ J^{1/4}`.
* `eventually_large`: the conditions on `J` alone, for all large `J`.
* `log_le`: `log(n + M) ≤ J^{ν₀}` for `n = ⌈r⁴⌉`, `r < J^{200B}`, `M ≤ J` (Definition 18.1,
  `M4.BasicBounds`).
-/

@[expose] public section

open Filter

namespace QD.RowsEvolution

lemma timeOf_facts {J : ℝ} (hJ : 2 ≤ J) : 1 / 2 ≤ timeOf J ∧ timeOf J ≤ 1 ∧ 1 - timeOf J = J ^ (-2 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have e : J ^ (-2 : ℝ) = (J ^ 2)⁻¹ := by rw [Real.rpow_neg hJ0.le]; norm_cast
  have h4 : (J ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨?_, ?_, by unfold timeOf; ring⟩ <;> unfold timeOf <;> rw [e]
  · linarith
  · have : 0 ≤ (J ^ 2)⁻¹ := by positivity
    linarith

/-- The heights at `s` with `J² ≤ h`. -/
lemma height_facts {J ν₀ s η Cd : ℝ} (hJ1 : 1 ≤ J) (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1 / 10 ^ 16) (hJs : timeOf J ≤ s)
    (hs1 : s ≤ 1) (hη : 0 < η) (hJh : J ^ 2 ≤ heightLength (1 - s) η) :
    1 ≤ heightLength (1 - s) η ∧ J / 2 ≤ heightLength (1 - s) η ∧
      J ^ ν₀ ≤ heightLength (1 - s) η ^ (1 / 10 ^ 8 : ℝ) ∧
      M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) ≤
        max Cd 1 * heightLength (1 - s) η ^ (1 / 10 ^ 8 : ℝ) * heightLength (1 - s) η ∧
      (1 - s) * heightLength (1 - s) η ^ 2 ≤ 1 ∧ 0 ≤ 1 - s := by
  set h := heightLength (1 - s) η with hdef
  have hJ0 : 0 < J := by linarith
  have hJJ : J ≤ J ^ 2 := by nlinarith
  have hh1 : 1 ≤ h := hJ1.trans (hJJ.trans hJh)
  have hh0 : 0 < h := by linarith
  have hJh' : J ≤ h := hJJ.trans hJh
  have hτ : 0 ≤ 1 - s := by linarith
  have hpos : 0 < 1 - s + η := by linarith
  refine ⟨hh1, by linarith, ?_, ?_, ?_, hτ⟩
  · have e : J ^ ν₀ = (J ^ 2) ^ (ν₀ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; congr 1; push_cast; ring
    rw [e]
    calc (J ^ 2) ^ (ν₀ / 2) ≤ h ^ (ν₀ / 2) := Real.rpow_le_rpow (by positivity) hJh (by positivity)
      _ ≤ h ^ (1 / 10 ^ 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
  · have hJt : 1 - timeOf J = J ^ (-2 : ℝ) := by unfold timeOf; ring
    have hle : 1 - s ≤ 1 - timeOf J := by linarith
    have hJl : heightLength (1 - timeOf J) η ≤ h :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)
    have hJl0 : 0 ≤ heightLength (1 - timeOf J) η := Real.rpow_nonneg (by linarith) _
    have hr : (heightLength (1 - timeOf J) η / h) ^ (1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hJl0 hh0.le) ((div_le_one hh0).2 hJl) (by norm_num)
    have hJe : J ^ M3.baseLengthExp ≤ h ^ (1 / 10 ^ 8 : ℝ) := by
      unfold M3.baseLengthExp
      exact Real.rpow_le_rpow hJ0.le hJh' (by norm_num)
    have hX : 1 ≤ h ^ (1 / 10 ^ 8 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    unfold M3.familyLength
    rw [mul_comm h]
    refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) hh0.le
    · calc Cd ≤ max Cd 1 * 1 := by rw [mul_one]; exact le_max_left _ _
        _ ≤ max Cd 1 * h ^ (1 / 10 ^ 8 : ℝ) := by gcongr
    · calc J ^ M3.baseLengthExp * (heightLength (1 - timeOf J) η / h) ^ (1 / 4 : ℝ)
          ≤ h ^ (1 / 10 ^ 8 : ℝ) * 1 := by
            gcongr
      _ ≤ max Cd 1 * h ^ (1 / 10 ^ 8 : ℝ) := by
            rw [mul_one]
            exact le_mul_of_one_le_left (by linarith) (le_max_right _ _)
  · rw [hdef, QD.Lib.HeightLength.heightLength_sq hpos, ← div_eq_mul_inv]
    exact (div_le_one hpos).2 (by linarith)

/-- The condition `υ ≤ 1`: `K (h^{10⁻⁸})² (h^{1/4})² ≤ h` for `K ≤ J^{1/4}`, `J ≤ h`. -/
lemma upsilon_le {J h K : ℝ} (hJ1 : 1 ≤ J) (hJh : J ≤ h) (hK : K ≤ J ^ (1 / 4 : ℝ)) :
    K * (h ^ (1 / 10 ^ 8 : ℝ)) ^ 2 * (h ^ (1 / 4 : ℝ)) ^ 2 ≤ h := by
  have hh0 : 0 ≤ h := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hKh : K ≤ h ^ (1 / 4 : ℝ) := hK.trans (Real.rpow_le_rpow (by linarith) hJh (by norm_num))
  have e : (h ^ (1 / 10 ^ 8 : ℝ)) ^ 2 * (h ^ (1 / 4 : ℝ)) ^ 2 = h ^ (2 / 10 ^ 8 + 1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hh0, ← Real.rpow_mul_natCast hh0, ← Real.rpow_add (by linarith)]
    norm_num
  have hp : 0 ≤ (h ^ (1 / 10 ^ 8 : ℝ)) ^ 2 * (h ^ (1 / 4 : ℝ)) ^ 2 := by positivity
  calc K * (h ^ (1 / 10 ^ 8 : ℝ)) ^ 2 * (h ^ (1 / 4 : ℝ)) ^ 2
      = K * ((h ^ (1 / 10 ^ 8 : ℝ)) ^ 2 * (h ^ (1 / 4 : ℝ)) ^ 2) := by ring
    _ ≤ h ^ (1 / 4 : ℝ) * h ^ (2 / 10 ^ 8 + 1 / 2 : ℝ) := by rw [← e]; gcongr
    _ = h ^ (1 / 4 + (2 / 10 ^ 8 + 1 / 2) : ℝ) := (Real.rpow_add (by linarith) _ _).symm
    _ ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
    _ = h := Real.rpow_one h

/-- `J^{-1/4} ≤ R^{-2}/10` for `R = J^{ν₀}` once `10 ≤ J^{1/4 - 2ν₀}`. -/
lemma rpow_quarter_le {J ν₀ : ℝ} (hJ : 0 < J) (h10 : 10 ≤ J ^ (1 / 4 - 2 * ν₀)) :
    J ^ (-(1 / 4 : ℝ)) ≤ ((J ^ ν₀) ^ 2)⁻¹ / 10 := by
  have e1 : (J ^ ν₀) ^ 2 = J ^ (2 * ν₀) := by
    rw [← Real.rpow_mul_natCast hJ.le]; ring_nf
  have e2 : J ^ (-(1 / 4 : ℝ)) = (J ^ (2 * ν₀))⁻¹ * (J ^ (1 / 4 - 2 * ν₀))⁻¹ := by
    rw [← mul_inv, ← Real.rpow_add hJ, Real.rpow_neg hJ.le]; ring_nf
  rw [e1, e2, div_eq_mul_inv ((J ^ (2 * ν₀))⁻¹)]
  have hp : 0 < (J ^ (2 * ν₀))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hJ _)
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith) (by norm_num)).2 h10) hp.le

/-- **The conditions on `J` alone**, for all large `J`. -/
lemma eventually_large {ν₀ L₀ A δ₁ Cp ε K Bl : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1 / 16) (hδ : 0 < δ₁) (hε : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, L₀ ≤ J ∧ 3 ≤ J ∧ 2 ≤ J ^ ν₀ ∧ J ^ (-(1 / 4 : ℝ)) ≤ ((J ^ ν₀) ^ 2)⁻¹ / 10 ∧ A ≤ J ∧
      J ^ (-10 : ℝ) ≤ δ₁ ∧ Cp * J ^ (-0.1 : ℝ) ≤ ε ∧ Bl * Real.log J ≤ J ^ ν₀ ∧ K ≤ J ^ (1 / 4 : ℝ) := by
  have t10 : ∀ᶠ J : ℝ in atTop, J ^ (-10 : ℝ) < δ₁ :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10))).2 δ₁ hδ
  have t01 : ∀ᶠ J : ℝ in atTop, Cp * J ^ (-0.1 : ℝ) < ε := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.1)).const_mul Cp
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 ε hε
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 3, (tendsto_rpow_atTop hν0).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 4 - 2 * ν₀)).eventually_ge_atTop 10, eventually_ge_atTop A,
    t10, t01, QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow Bl hν0,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop K]
    with J h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, rpow_quarter_le (by linarith) h4, h5, h6.le, h7.le, h8, h9⟩

/-- `log(n + M) ≤ J^{ν₀}` for `n = ⌈r⁴⌉`, `0 < r < J^{200B}`, `M ≤ J`. -/
lemma log_le {J B r ν₀ : ℝ} {M : ℕ} (hJ3 : 3 ≤ J) (hB : 1 ≤ B) (hr0 : 0 < r) (hr : r < J ^ (200 * B))
    (hM : (M : ℝ) ≤ J) (hlog : (800 * B + 1) * Real.log J ≤ J ^ ν₀) :
    Real.log ((⌈r ^ 4⌉₊ : ℕ) + (M : ℝ)) ≤ J ^ ν₀ := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set P := J ^ (800 * B) with hP
  have hr4 : r ^ 4 < P := by
    rw [hP, show 800 * B = 200 * B * (4 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hJ0.le]
    exact pow_lt_pow_left₀ hr hr0.le (by norm_num)
  have hn : ((⌈r ^ 4⌉₊ : ℕ) : ℝ) < r ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJP : J ≤ P := by
    rw [hP]
    calc J = J ^ (1 : ℝ) := (Real.rpow_one J).symm
      _ ≤ J ^ (800 * B) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have hsum : ((⌈r ^ 4⌉₊ : ℕ) : ℝ) + M ≤ 3 * P := by linarith
  have hpos : 0 < ((⌈r ^ 4⌉₊ : ℕ) : ℝ) + M := by
    have : (0 : ℝ) < ((⌈r ^ 4⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
    positivity
  have hlogP : Real.log P = 800 * B * Real.log J := Real.log_rpow hJ0 _
  have hl3 : Real.log 3 ≤ Real.log J := Real.log_le_log (by norm_num) hJ3
  calc Real.log ((⌈r ^ 4⌉₊ : ℕ) + (M : ℝ)) ≤ Real.log (3 * P) := Real.log_le_log hpos hsum
    _ = Real.log 3 + 800 * B * Real.log J := by
        rw [Real.log_mul (by norm_num) (by positivity), hlogP]
    _ ≤ (800 * B + 1) * Real.log J := by linarith
    _ ≤ J ^ ν₀ := hlog

end QD.RowsEvolution
