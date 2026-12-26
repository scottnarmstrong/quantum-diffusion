module

public import QD.Proofs.M8Distances.DistSample
public import QD.Proofs.M8Distances.EBlocks

/-!
# Lemma 13.8, the strict-bounds step, distances: `StrictDist`

**`strictDist_holds`**: `StrictDist` from the inputs of `correction_jumps`, Proposition 5.9 and `M1ContinuationClaim`.

Constants, on the interval `I' = [min a 0, max b 0]` of `Re z_j`: the chain tools `R_i, C_i` of `dist_tools` (after `c_*, I`);
`C_c = max C₁ C₂`, `R = min_i R_i/(1 + C_c)`, `C_dist = max 1 C_c`; `μ_max` of `correction_jumps`; `μ₀max = min(ν, R/(2C_dist))`
(`ν` of `correction_jumps`); `C_m = ⌈6C_vol⌉ + 2`; `q*₀` of `correction_jumps`; `C = 3C_c`; `M₀` with `ℓ_in ≥ 28`,
`2(C₃ + C₄ + 1)K_corr ≤ ℓ_in` (`mul_kCorr_le_rpow`) and `(3C_c + 1)ℓ_in^{-0.014} ≤ R/2`. Then at a sample `distLt_of_sample`
applies with `ε_J = ℓ_in^{-700}` (the jumps of `correction_jumps` against any reference, as in `strictBlocks_holds`) and
`ε_M = ℓ_in^{-0.014}/(2K_corr)`: `K_corr ε_J ≤ ℓ_in^{-0.014}/2` (`kc_eps_le`), the mesh error `C_i ℓ_in^{-C_m}η_j^{-6} ≤ ε_M`
(`mesh_num`, `η_j^{-1} ≤ ℓ_in^{C_vol}`), and `C_i μ₀ + C_i K_corr(ε_J + ε_C + ε_M) < C_dist μ₀ + 3C_c ℓ_in^{-0.014}` (`fin_num`).
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

/-- `K_corr ℓ_in^{-700} ≤ ℓ_in^{-0.014}/2` once `2K_corr ≤ ℓ_in`. -/
lemma kc_eps_le {L kc : ℝ} (hL : 1 ≤ L) (hk : 2 * kc ≤ L) :
    kc * L ^ (-700 : ℝ) ≤ L ^ (-0.014 : ℝ) / 2 := by
  have hL0 : 0 < L := by linarith
  have h1 : kc * L ^ (-700 : ℝ) ≤ L / 2 * L ^ (-700 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL0.le _)
  have h2 : L / 2 * L ^ (-700 : ℝ) = L ^ (-699 : ℝ) / 2 := by
    rw [show (-699 : ℝ) = -700 + 1 by norm_num, Real.rpow_add_one hL0.ne']
    ring
  have h3 : L ^ (-699 : ℝ) ≤ L ^ (-0.014 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  linarith

/-- The mesh error is below `ℓ_in^{-0.014}/(2K_corr)`. -/
lemma mesh_num {L kc D η Cvol : ℝ} {Cm : ℕ} (hL : 1 ≤ L) (hkc : 0 < kc) (hD : 0 ≤ D) (h2 : 2 * kc * D ≤ L)
    (hη : 0 < η) (hinv : η⁻¹ ≤ L ^ Cvol) (hCm : 6 * Cvol + 2 ≤ Cm) :
    D * L ^ (-(Cm : ℝ)) * η⁻¹ ^ 6 ≤ L ^ (-0.014 : ℝ) / (2 * kc) := by
  have hL0 : 0 < L := by linarith
  have h6 : η⁻¹ ^ 6 ≤ L ^ (Cvol * 6) := by
    have e : L ^ (Cvol * 6) = (L ^ Cvol) ^ 6 := by
      rw [← Real.rpow_mul_natCast hL0.le]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (inv_nonneg.2 hη.le) hinv 6
  have hp : L ^ (-(Cm : ℝ)) * L ^ (Cvol * 6) ≤ L ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h1 : D * L ^ (-(Cm : ℝ)) * η⁻¹ ^ 6 ≤ D * L ^ (-2 : ℝ) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD
    exact (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hL0.le _)).trans hp
  refine h1.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have e : L * L ^ (-2 : ℝ) = L ^ (-1 : ℝ) := by
    rw [show (-1 : ℝ) = -2 + 1 by norm_num, Real.rpow_add_one hL0.ne']
    ring
  have h3 : L ^ (-1 : ℝ) ≤ L ^ (-0.014 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h4 : D * L ^ (-2 : ℝ) * (2 * kc) ≤ L * L ^ (-2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL0.le (-2 : ℝ))
    linarith
  linarith

/-- The final comparison of constants. -/
lemma fin_num {L kc Ci Cc Cdist μ₀ εJ : ℝ} (hL : 0 < L) (hkc : 0 < kc) (hCiC : Ci ≤ Cc)
    (hCd : Cc ≤ Cdist) (hCc : 0 < Cc) (hμ0 : 0 ≤ μ₀) (hεJ : 0 ≤ εJ) (hJ : kc * εJ ≤ L ^ (-0.014 : ℝ) / 2) :
    Ci * μ₀ + Ci * (kc * (εJ + (L ^ (-0.014 : ℝ) / kc + L ^ (-0.014 : ℝ) / (2 * kc)))) <
      Cdist * μ₀ + 3 * Cc * L ^ (-0.014 : ℝ) := by
  have ha : 0 < L ^ (-0.014 : ℝ) := Real.rpow_pos_of_pos hL _
  have e : kc * (εJ + (L ^ (-0.014 : ℝ) / kc + L ^ (-0.014 : ℝ) / (2 * kc))) =
      kc * εJ + 3 / 2 * L ^ (-0.014 : ℝ) := by
    field_simp
    ring
  rw [e]
  have h1 : Ci * μ₀ ≤ Cdist * μ₀ := mul_le_mul_of_nonneg_right (hCiC.trans hCd) hμ0
  have h2 : kc * εJ + 3 / 2 * L ^ (-0.014 : ℝ) ≤ 2 * L ^ (-0.014 : ℝ) := by linarith
  have h3 : Ci * (kc * εJ + 3 / 2 * L ^ (-0.014 : ℝ)) ≤ Cc * (2 * L ^ (-0.014 : ℝ)) :=
    mul_le_mul hCiC h2 (by positivity) hCc.le
  have h4 : 0 < Cc * L ^ (-0.014 : ℝ) := mul_pos hCc ha
  linarith

/-- **The numbers of the assembly.** -/
lemma dist_numbers {L kc R₁ R₂ R₃ R₄ D₁ D₂ D₃ D₄ Cvol μ₀ : ℝ} {Cm : ℕ} (hL1 : 1 ≤ L) (hkc1 : 1 ≤ kc)
    (hk2 : 2 * (D₃ + D₄ + 1) * kc ≤ L) (hD₁ : 0 < D₁) (hD₃ : 0 < D₃) (hD₄ : 0 < D₄) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hR₃ : 0 < R₃) (hR₄ : 0 < R₄) (hμ₀ : 0 < μ₀)
    (hμ₀R : μ₀ ≤ min (min R₁ R₂) (min R₃ R₄) / (1 + max D₁ D₂) / (2 * max 1 (max D₁ D₂)))
    (hL₂ : (3 * max D₁ D₂ + 1) * L ^ (-0.014 : ℝ) < min (min R₁ R₂) (min R₃ R₄) / (1 + max D₁ D₂) / 2)
    (hCm : 6 * Cvol + 2 ≤ Cm) :
    (μ₀ ≤ R₁ ∧ μ₀ ≤ R₂) ∧
    (max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ) ≤ R₁ ∧
      D₁ * (max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ)) ≤ R₁ ∧
      max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ) ≤ R₂ ∧
      D₂ * (max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ)) ≤ R₂ ∧
      max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ) ≤ R₃ ∧
      max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ) ≤ R₄) ∧
    L ^ (-0.014 : ℝ) / kc ≤ 1 ∧
    (∀ η : ℝ, 0 < η → η⁻¹ ≤ L ^ Cvol → D₃ * L ^ (-(Cm : ℝ)) * η⁻¹ ^ 6 ≤ L ^ (-0.014 : ℝ) / (2 * kc) ∧
      D₄ * L ^ (-(Cm : ℝ)) * η⁻¹ ^ 6 ≤ L ^ (-0.014 : ℝ) / (2 * kc)) ∧
    (D₁ * μ₀ + D₁ * (kc * (L ^ (-700 : ℝ) + (L ^ (-0.014 : ℝ) / kc + L ^ (-0.014 : ℝ) / (2 * kc)))) <
        max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ) ∧
      D₂ * μ₀ + D₂ * (kc * (L ^ (-700 : ℝ) + (L ^ (-0.014 : ℝ) / kc + L ^ (-0.014 : ℝ) / (2 * kc)))) <
        max 1 (max D₁ D₂) * μ₀ + 3 * max D₁ D₂ * L ^ (-0.014 : ℝ)) := by
  set Cc := max D₁ D₂ with hCc
  have hCc0 : 0 < Cc := lt_max_of_lt_left hD₁
  set m := min (min R₁ R₂) (min R₃ R₄) with hm
  have hm0 : 0 < m := lt_min (lt_min hR₁ hR₂) (lt_min hR₃ hR₄)
  set R := m / (1 + Cc) with hRdef
  have hR0 : 0 < R := div_pos hm0 (by linarith)
  set Cdist := max 1 Cc with hCd
  have hCd1 : 1 ≤ Cdist := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hJe : kc * L ^ (-700 : ℝ) ≤ L ^ (-0.014 : ℝ) / 2 := kc_eps_le hL1 (by nlinarith)
  have hρ : Cdist * μ₀ + 3 * Cc * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ) ≤ R := by
    have e1 : Cdist * μ₀ ≤ R / 2 := by
      have h := mul_le_mul_of_nonneg_left hμ₀R (by linarith : (0 : ℝ) ≤ Cdist)
      rwa [mul_div_assoc', mul_comm Cdist (R), mul_div_mul_right _ _ (by linarith : Cdist ≠ 0)] at h
    have e3 : L ^ (-700 : ℝ) ≤ L ^ (-0.014 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hRm : R * (1 + Cc) = m := div_mul_cancel₀ _ (by linarith)
  have hRe : R * (1 + Cc) = R + Cc * R := by ring
  have hCR0 : 0 ≤ Cc * R := mul_nonneg hCc0.le hR0.le
  have hRle : R ≤ m := by linarith
  have hCR : Cc * R ≤ m := by linarith
  have hK0 : 0 ≤ Cdist * μ₀ + 3 * Cc * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ) := by positivity
  have hD1c : D₁ * (Cdist * μ₀ + 3 * Cc * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ)) ≤ Cc * R :=
    mul_le_mul (le_max_left _ _) hρ hK0 hCc0.le
  have hD2c : D₂ * (Cdist * μ₀ + 3 * Cc * L ^ (-0.014 : ℝ) + L ^ (-700 : ℝ)) ≤ Cc * R :=
    mul_le_mul (le_max_right _ _) hρ hK0 hCc0.le
  have m1 := min_le_left (min R₁ R₂) (min R₃ R₄)
  have m2 := min_le_right (min R₁ R₂) (min R₃ R₄)
  have m3 := min_le_left R₁ R₂
  have m4 := min_le_right R₁ R₂
  have m5 := min_le_left R₃ R₄
  have m6 := min_le_right R₃ R₄
  have hμR : μ₀ ≤ R := hμ₀R.trans (div_le_self hR0.le (by linarith))
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    div_le_one_of_le₀ ((Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)).trans hkc1) (by linarith),
    fun η hη hinv => ⟨mesh_num hL1 (by linarith) hD₃.le (by nlinarith) hη hinv hCm,
      mesh_num hL1 (by linarith) hD₄.le (by nlinarith) hη hinv hCm⟩,
    fin_num hL0 (by linarith) (le_max_left _ _) (le_max_right _ _) hCc0 hμ₀.le (by positivity) hJe,
    fin_num hL0 (by linarith) (le_max_right _ _) (le_max_right _ _) hCc0 hμ₀.le (by positivity) hJe⟩

/-- The parameters `z_j`, `j ≤ j_fin`: `0 < Im z_j ≤ 1`, `(Im z_j)⁻¹ ≤ ℓ_in^{C_vol}`. -/
lemma param_im_facts {E ℓ ℓin Cvol : ℝ} (hℓ1 : 1 ≤ ℓ) (h28 : 28 ≤ ℓin) (hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol) {j : ℕ}
    (hj : j ≤ M8.jFin ℓ ℓin) :
    0 < (M8.param E ℓ j).im ∧ (M8.param E ℓ j).im ≤ 1 ∧ (M8.param E ℓ j).im⁻¹ ≤ ℓin ^ Cvol := by
  have hℓ0 : 0 < ℓ := by linarith
  have hzim : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
  have hη0 : 0 < M8.eta ℓ j := mul_pos (pow_pos two_pos j) (Real.rpow_pos_of_pos hℓ0 _)
  refine ⟨hzim ▸ hη0, hzim ▸ QD.Lib.M8Shared.eta_le_one hℓ1 h28 hj, ?_⟩
  rw [hzim]
  have h1 : ℓ ^ (-2 : ℝ) ≤ M8.eta ℓ j := le_mul_of_one_le_left (Real.rpow_nonneg hℓ0.le _) (one_le_pow₀ (by norm_num))
  have h2 : (ℓ ^ (-2 : ℝ))⁻¹ = ℓ ^ 2 := by rw [Real.rpow_neg hℓ0.le, inv_inv, Real.rpow_two]
  exact (inv_anti₀ (Real.rpow_pos_of_pos hℓ0 _) h1).trans (h2.le.trans hℓ2)

/-- **Strict bounds, distances.** -/
theorem strictDist_holds (hEnt : QD.M2Entries.Stmt) (hSums : QD.M1Sums.Stmt) (hJump : QD.M8Jump.Stmt)
    (hStab : QD.Stability.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hLoc : QD.M3LocderivClaim.Stmt)
    (hXj : QD.M8XjumpClaim.Stmt) (hW : QD.WardPairClaim.Stmt) (hCont : QD.Continuation.Stmt)
    (hKc : QD.M1ContinuationClaim.Stmt) : StrictDist := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨R₁, D₁, R₂, D₂, R₃, D₃, R₄, D₄, hR₁, hD₁, hR₂, hD₂, hR₃, hD₃, hR₄, hD₄, htools⟩ :=
    dist_tools hCont hKc hc0 hc1 (lt_min ha (by norm_num : (-2 : ℝ) < 0)) ((min_le_right a 0).trans (le_max_right b 0))
      (max_lt hb (by norm_num : (0 : ℝ) < 2))
  set Cc := max D₁ D₂ with hCc
  have hCc0 : 0 < Cc := lt_max_of_lt_left hD₁
  set R := min (min R₁ R₂) (min R₃ R₄) / (1 + Cc) with hRdef
  have hR0 : 0 < R := div_pos (lt_min (lt_min hR₁ hR₂) (lt_min hR₃ hR₄)) (by linarith)
  set Cdist := max 1 Cc with hCd
  have hCd1 : 1 ≤ Cdist := le_max_left _ _
  obtain ⟨μ1, hμ1, hμ1', h1⟩ := correction_jumps hEnt hSums hJump hStab hFl hLoc hXj hW cstar hc0 hc1 a b ha hab hb Cpr
    hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨Cdist, hCd1, μ1, hμ1, hμ1', fun μ hμ hμle => ?_⟩
  obtain ⟨ν, hν, hνμ, k⟩ := h1 μ hμ hμle
  refine ⟨min ν (R / (2 * Cdist)), lt_min hν (by positivity), (min_le_left _ _).trans_lt hνμ,
    fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨Q, l⟩ := k μ₀ hμ₀ (hμ₀le.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨⌈6 * Cvol⌉₊ + 2, Q, fun qStar hq qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨M1, m1⟩ := l qStar hq qin cbox hcbox Cgrid hCgrid
  refine ⟨3 * Cc, by positivity, ?_⟩
  obtain ⟨L₁, -, hL₁⟩ := mul_kCorr_le_rpow (C := 2 * (D₃ + D₄ + 1)) (Cvol := Cvol) (ε := 1) (by positivity) hCvol.le
    one_pos
  have hev : ∀ᶠ L : ℝ in atTop, (3 * Cc + 1) * L ^ (-0.014 : ℝ) < R / 2 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.014)).const_mul (3 * Cc + 1)
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 _ (by positivity)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 hev
  obtain ⟨M2, hM2⟩ := exists_M0_ellIn (max (max L₁ L₂) 28)
  refine ⟨max (max M1 M2) 1, fun M hM Θ ℓ hset hk E hE Λ _ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hM1 : M1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2' : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMn : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hLbig := hM2 M hM2' b₁ b₂ cbox Θ ℓ hset
  have h28 : 28 ≤ M8.ellIn M Θ := (le_max_right _ _).trans hLbig
  obtain ⟨hbox, hz, hre, hL1, hLℓ, hs0, hsFin⟩ := assembly_setting_facts ha hb hMn hset h28 hE hcube
  have hℓ2 : ℓ ^ 2 ≤ M8.ellIn M Θ ^ Cvol := by
    have hΘ : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
    have h3 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
    have h4 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
    linarith [hord.1]
  set L := M8.ellIn M Θ with hLdef
  have hkc1 : (1 : ℝ) ≤ kCorr ℓ L := by exact_mod_cast one_le_kCorr (ℓ := ℓ) hL1
  have hk2 : 2 * (D₃ + D₄ + 1) * kCorr ℓ L ≤ L := by
    simpa using hL₁ L ℓ ((le_max_left _ _).trans ((le_max_left _ _).trans hLbig)) (hL1.trans hLℓ) hℓ2
  have hpf := fun j (hj : j ≤ M8.jFin ℓ L) => param_im_facts (E := E) (hL1.trans hLℓ) h28 hℓ2 hj
  have hCm : 6 * Cvol + 2 ≤ ((⌈6 * Cvol⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (6 * Cvol)]
  obtain ⟨hμR, hρR, hεC, hmesh, hfin⟩ := dist_numbers (kc := kCorr ℓ L) hL1 hkc1 hk2 hD₁ hD₃ hD₄ hR₁ hR₂ hR₃ hR₄
    hμ₀ (hμ₀le.trans (min_le_right _ _)) (hL₂ L ((le_max_right _ _).trans ((le_max_left _ _).trans hLbig))) hCm
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hcj := m1 M hM1 Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord
  intro S 𝒬 ℓin s₀ sFin Ω mΩ P ℱ W hW' sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule Hhat RL RR G0 K ω
    hcont hCS t ht0 ht1 hRR hEG hSG
  have hHh : ∀ u, (Hhat ω u).IsHermitian := fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω
  have hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian := fun s hs =>
    QD.Lib.M8Stretch.isHermitian_Ytilde (hrule ω) hs
  refine distLt_of_sample hW hc0 hc1 hbox hc hdeg (by omega) (εJ := L ^ (-700 : ℝ))
    (εM := L ^ (-0.014 : ℝ) / (2 * kCorr ℓ L))
    (fun j hj => htools Λ hbox c hc hdeg 𝒢 _ (QD.Lib.M8Shared.param_re_mem hE hsFin.le j) (hpf j hj).1 (hpf j hj).2.1)
    hz hre hL1 hLℓ hcont hHh hY hs0 hsFin (by positivity) (by positivity) hμ₀.le hD₁.le hD₂.le hμR hρR hεC
    (fun j hj => hmesh _ (hpf j hj).1 (hpf j hj).2.2) hfin hCS ht0 ht1 hRR hEG hSG ?_
  · intro j hj s hs hst gl hgl gr hgr
    have hs0' : s₀ ≤ s := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL1 hLℓ hs
    have hRRs : RR ω s := by
      rcases hst.lt_or_eq with h | h
      · exact ⟨QD.Lib.M8DistShared.isReachedLeft_anti h.le hRR.1, (hRR.1.2.2 s hs0' h).1⟩
      · rw [h]
        exact hRR
    obtain ⟨G, N, B, assign, xQ, hG, hbox', hYs⟩ := (hrule ω s hs).1 hRRs
    classical
    let gs : ℕ → Λ → ℂ := fun i => if h : i ≤ M8.jFin ℓ ℓin then Classical.choose (hG i h) else 0
    have hgs : ∀ i, i ≤ M8.jFin ℓ ℓin →
        IsUpperSolution (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s) S s (M8.param E ℓ i) (gs i) ∧
          G i = shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s) S s (M8.param E ℓ i) (gs i) :=
      fun i hi => by
        simp only [gs, hi, ↓reduceDIte]
        exact Classical.choose_spec (hG i hi)
    have hHl := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL1 hHh hY s
    have hgl' : gl = gs j := QD.Lib.UpperUniqueHermitian.upperSolution_unique (by omega) hHl hc' hdeg (hs0.trans hs0')
      (hst.trans (ht1.trans hsFin.le)) hgl (hgs j hj).1
    have e : M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) s =
        M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s + ((1 : ℝ) : ℂ) • Ytilde ω s := by
      rw [Complex.ofReal_one, one_smul]
      exact QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL1 hs
    rw [hYs] at e
    rw [e] at hgr ⊢
    have hcor := hcj (Hhat ω s₀) (hHh s₀) (QD.Lib.RangeOne.isRangeOne_sum_direction S _) hRRs.1.1 (g₀ ω)
      hRRs.1.2.1 s hs hs0' (hst.trans ht1) _ hHl hRRs.2 G gs hgs _
      (QD.Lib.M8Path.isHermitian_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).1) _ _)
      (QD.Lib.M8Path.isRangeOne_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).2) _ _) N B assign xQ hbox' j hj gr hgr
    rw [hgl', ← (hgs j hj).2]
    have h900 : ℓin ^ (-900 : ℝ) ≤ ℓin ^ (-700 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact ⟨hcor.2.1, fun K' => (hcor.2.2 K').trans (by linarith)⟩

end QD.M8Distances
