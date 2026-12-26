module

public import QD.Proofs.M9Transport.ArithLarge
public import QD.Lib.LengthLarge

/-!
# Lemma 14.8: the trace loss

"Dividing the total trace decrease by `M n_obs³` gives at most `C L^{50} (M n_obs)^{-1/2} (√(Θ/log Θ) + 1 + log Θ) = o(1)`.
Indeed `L^{50}√(Θ/(M n_obs))` is at most `CΘ^{50·10^{-9} - 0.025}` in the first case and `CM^{50·10^{-9} - 1/2}√log(eM)` in
the second." We bound each rank crudely by `C_rk⁺(Θ + 1)` and the number of steps by `1 + 2 log Θ / log B`.
-/

@[expose] public section

open Filter

namespace QD.M9Transport

/-- `K √(r L₁₀₀ M n⁵) ≤ (c/2) M n³` from `K² r L₁₀₀ ≤ (c²/4) M n`. -/
lemma sqrt_loss_le {K r L c M n : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hM : 0 ≤ M) (hn : 0 ≤ n)
    (h : K ^ 2 * r * L ≤ c ^ 2 / 4 * M * n) : K * √(r * (L * M * n ^ 5)) ≤ c / 2 * M * n ^ 3 := by
  have hR : 0 ≤ c / 2 * M * n ^ 3 := by positivity
  rw [← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg K)]
  refine Real.sqrt_le_iff.2 ⟨hR, ?_⟩
  have e : K ^ 2 * (r * (L * M * n ^ 5)) = (K ^ 2 * r * L) * (M * n ^ 5) := by ring
  have e2 : (c / 2 * M * n ^ 3) ^ 2 = (c ^ 2 / 4 * M * n) * (M * n ^ 5) := by ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The rank bound `⌊C⁺(Θ + 1)⌋ ≤ 2C⁺Θ` for `Θ ≥ 1`. -/
lemma floor_rank_le {Crk Θ : ℝ} (hΘ : 1 ≤ Θ) : (⌊max Crk 0 * (Θ + 1)⌋₊ : ℝ) ≤ 2 * max Crk 0 * Θ := by
  have h0 : 0 ≤ max Crk 0 := le_max_right _ _
  refine (Nat.floor_le (by positivity)).trans ?_
  nlinarith

/-- **The trace loss** is at most half the lower trace bound, for `M` large. -/
theorem trace_arith {Ccnt B Crk cB cbox : ℝ} (hCcnt : 0 < Ccnt) (hB : 1 < B) (hcB : 0 < cB) (hcbox : 0 < cbox) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ Θ : ℝ, Ccnt * (M : ℝ) ^ (0.9 : ℝ) ≤ Θ → ∀ K : ℕ,
      (K : ℝ) ≤ 1 + 2 * Real.log Θ / Real.log B →
      (K : ℝ) * √((⌊max Crk 0 * (Θ + 1)⌋₊ : ℝ) * (M8.ellIn M Θ ^ (100 : ℝ) * M * (M8.nObs M Θ cbox : ℝ) ^ 5)) ≤
        cB / 2 * M * (M8.nObs M Θ cbox : ℝ) ^ 3 := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  set C₀ := max Crk 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  set A₁ : ℝ := 1 + 2 / (0.01 * Real.log B) with hA₁
  set A₂ : ℝ := 1 + 2 * (10 ^ 25 * 10) / Real.log B with hA₂
  -- the first case, as a property of large `Θ`
  obtain ⟨Θ₁, hΘ₁⟩ := eventually_atTop.1 (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow
    (2 * A₁ ^ 2 * C₀) (by norm_num : (1.0200001 : ℝ) < 1.05) (by positivity : 0 < cB ^ 2 / 8))
  -- the second case, as a property of large `M`
  obtain ⟨M₀, hM₀⟩ := exists_nat_of_eventually ((QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow
    (176 * A₂ ^ 2 * C₀) (by norm_num : (0.3000001 : ℝ) < 1) (by positivity : 0 < cB ^ 2 * cbox)).and
    ((eventually_one_le_mul_rpow hCcnt (by norm_num : (0 : ℝ) < 0.9) (max (max Θ₁ 4) 1)).and
    ((QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (2 / (cbox * Ccnt)) (by norm_num : (0 : ℝ) < 0.9)).and
      (eventually_ge_atTop (Real.exp 1 + 1)))))
  refine ⟨M₀, fun M hM Θ hΘ K hK => ?_⟩
  obtain ⟨hM2, hy, hlogM, hM3⟩ := hM₀ M hM
  have hM1 : (1 : ℝ) ≤ M := by linarith [Real.exp_pos 1]
  have hMn : 1 ≤ M := by exact_mod_cast hM1
  have hΘ4 : 4 ≤ Θ := ((le_max_right _ _).trans (le_max_left _ _)).trans (hy.trans hΘ)
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr := floor_rank_le (Crk := Crk) hΘ1
  refine sqrt_loss_le hK0 hcB.le (Nat.cast_nonneg M) (Nat.cast_nonneg _) ?_
  by_cases hs : M8.IsSmallOrbitalCase M Θ
  · -- first case
    have hL : M8.ellIn M Θ ^ (100 : ℝ) = Θ ^ (1e-7 : ℝ) := by
      unfold M8.ellIn
      simp only [hs, ite_true]
      rw [← Real.rpow_mul hΘ0.le]; norm_num
    obtain ⟨hn1, -⟩ := nObs_small (cbox := cbox) hΘ4 hs
    have hKs : (K : ℝ) ≤ A₁ * Θ ^ (0.01 : ℝ) := hK.trans (steps_le_rpow hB hΘ1 (by norm_num))
    have hK2 : (K : ℝ) ^ 2 ≤ A₁ ^ 2 * Θ ^ (0.02 : ℝ) := by
      have e : Θ ^ (0.02 : ℝ) = (Θ ^ (0.01 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ0.le]; norm_num
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ hK0 hKs 2
    have hfin := hΘ₁ Θ (((le_max_left _ _).trans (le_max_left _ _)).trans (hy.trans hΘ))
    have epow : Θ ^ (0.02 : ℝ) * Θ * Θ ^ (1e-7 : ℝ) = Θ ^ (1.0200001 : ℝ) := by
      rw [show (1.0200001 : ℝ) = 0.02 + 1 + 1e-7 by norm_num, Real.rpow_add hΘ0, Real.rpow_add hΘ0, Real.rpow_one]
    calc (K : ℝ) ^ 2 * (⌊max Crk 0 * (Θ + 1)⌋₊ : ℝ) * M8.ellIn M Θ ^ (100 : ℝ)
        ≤ (A₁ ^ 2 * Θ ^ (0.02 : ℝ)) * (2 * C₀ * Θ) * Θ ^ (1e-7 : ℝ) := by
          rw [hL]; gcongr
      _ = 2 * A₁ ^ 2 * C₀ * Θ ^ (1.0200001 : ℝ) := by rw [← epow]; ring
      _ ≤ cB ^ 2 / 8 * Θ ^ (1.05 : ℝ) := hfin.le
      _ = cB ^ 2 / 4 * 1 * (Θ ^ (1.05 : ℝ) / 2) := by ring
      _ ≤ cB ^ 2 / 4 * M * (M8.nObs M Θ cbox : ℝ) := by gcongr
  · -- second case
    have hM0 : (0 : ℝ) < M := by linarith
    have hL : M8.ellIn M Θ ^ (100 : ℝ) = (M : ℝ) ^ (1e-7 : ℝ) := by
      unfold M8.ellIn
      simp only [hs, ite_false]
      rw [← Real.rpow_mul hM0.le]; norm_num
    have hlogeM : Real.log (Real.exp 1 * M) = 1 + Real.log M := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
    have hlM := Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 0.1)
    have hM01 : 1 ≤ (M : ℝ) ^ (0.1 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have hlogMnn : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hlogM1 : 1 ≤ Real.log M := by rw [Real.le_log_iff_exp_le hM0]; linarith
    have hlM' : Real.log M ≤ 10 * (M : ℝ) ^ (0.1 : ℝ) := by
      have e : (M : ℝ) ^ (0.1 : ℝ) / 0.1 = 10 * (M : ℝ) ^ (0.1 : ℝ) := by ring
      linarith
    have hcbΘ : Real.log (Real.exp 1 * M) ≤ cbox * Θ := by
      rw [hlogeM]
      have h1 : 2 / (cbox * Ccnt) * Real.log M ≤ (M : ℝ) ^ (0.9 : ℝ) := hlogM
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      have h2 : 1 ≤ Ccnt * (M : ℝ) ^ (0.9 : ℝ) := (le_max_right _ _).trans hy
      nlinarith
    obtain ⟨hn1, -⟩ := nObs_large hMn hcbox hs hcbΘ
    -- `log Θ ≤ 10^{25} log M`
    have hlΘ : Real.log Θ ≤ 10 ^ 25 * Real.log M := by
      have h := not_le.1 hs
      have h2 := Real.log_lt_log (Real.rpow_pos_of_pos hΘ0 _) h
      rw [Real.log_rpow hΘ0] at h2
      have : (10 : ℝ) ^ (-25 : ℤ) = 1e-25 := by norm_num
      rw [this] at h2
      nlinarith
    have hKl : (K : ℝ) ≤ A₂ * (M : ℝ) ^ (0.1 : ℝ) := by
      refine hK.trans ?_
      rw [hA₂]
      have h1 : 2 * Real.log Θ / Real.log B ≤ 2 * (10 ^ 25 * 10) / Real.log B * (M : ℝ) ^ (0.1 : ℝ) := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hlB.le
        linarith
      have e : (1 + 2 * (10 ^ 25 * 10) / Real.log B) * (M : ℝ) ^ (0.1 : ℝ) =
          (M : ℝ) ^ (0.1 : ℝ) + 2 * (10 ^ 25 * 10) / Real.log B * (M : ℝ) ^ (0.1 : ℝ) := by ring
      linarith
    have hK2 : (K : ℝ) ^ 2 ≤ A₂ ^ 2 * (M : ℝ) ^ (0.2 : ℝ) := by
      have e : (M : ℝ) ^ (0.2 : ℝ) = ((M : ℝ) ^ (0.1 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ hK0 hKl 2
    have hle11 : Real.log (Real.exp 1 * M) ≤ 11 * (M : ℝ) ^ (0.1 : ℝ) := by rw [hlogeM]; linarith
    have epow : (M : ℝ) ^ (0.2 : ℝ) * (M : ℝ) ^ (1e-7 : ℝ) * (M : ℝ) ^ (0.1 : ℝ) = (M : ℝ) ^ (0.3000001 : ℝ) := by
      rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]; norm_num
    have hlpos : 0 < Real.log (Real.exp 1 * M) := by rw [hlogeM]; linarith
    have hmain : 16 * ((K : ℝ) ^ 2 * C₀ * (M : ℝ) ^ (1e-7 : ℝ)) * Real.log (Real.exp 1 * M) ≤ cB ^ 2 * cbox * M := by
      calc 16 * ((K : ℝ) ^ 2 * C₀ * (M : ℝ) ^ (1e-7 : ℝ)) * Real.log (Real.exp 1 * M)
          ≤ 16 * ((A₂ ^ 2 * (M : ℝ) ^ (0.2 : ℝ)) * C₀ * (M : ℝ) ^ (1e-7 : ℝ)) * (11 * (M : ℝ) ^ (0.1 : ℝ)) := by
            gcongr
        _ = 176 * A₂ ^ 2 * C₀ * (M : ℝ) ^ (0.3000001 : ℝ) := by rw [← epow]; ring
        _ ≤ cB ^ 2 * cbox * (M : ℝ) ^ (1 : ℝ) := hM2.le
        _ = cB ^ 2 * cbox * M := by rw [Real.rpow_one]
    set ℓ := Real.log (Real.exp 1 * M) with hℓ
    have hX : (K : ℝ) ^ 2 * (2 * C₀ * Θ) * (M : ℝ) ^ (1e-7 : ℝ) ≤ cB ^ 2 * cbox * M * Θ / (8 * ℓ) := by
      rw [le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right hmain hΘ0.le
      have e1 : (K : ℝ) ^ 2 * (2 * C₀ * Θ) * (M : ℝ) ^ (1e-7 : ℝ) * (8 * ℓ) =
          16 * ((K : ℝ) ^ 2 * C₀ * (M : ℝ) ^ (1e-7 : ℝ)) * ℓ * Θ := by ring
      rw [e1]
      exact h
    have e : cB ^ 2 * cbox * M * Θ / (8 * ℓ) = cB ^ 2 / 4 * M * (cbox * Θ / (2 * ℓ)) := by ring
    calc (K : ℝ) ^ 2 * (⌊max Crk 0 * (Θ + 1)⌋₊ : ℝ) * M8.ellIn M Θ ^ (100 : ℝ)
        ≤ (K : ℝ) ^ 2 * (2 * C₀ * Θ) * (M : ℝ) ^ (1e-7 : ℝ) := by rw [hL]; gcongr
      _ ≤ cB ^ 2 / 4 * M * (cbox * Θ / (2 * ℓ)) := hX.trans e.le
      _ ≤ cB ^ 2 / 4 * M * (M8.nObs M Θ cbox : ℝ) := by gcongr

end QD.M9Transport
