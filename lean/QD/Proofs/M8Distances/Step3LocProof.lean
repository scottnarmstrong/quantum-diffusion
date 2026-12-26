module

public import QD.Proofs.M8Distances.Step3LocBound
public import QD.Proofs.M8Distances.Step3LocCirc
public import QD.Proofs.M8Distances.Step3FarLive
public import QD.Proofs.M8Distances.Step3Ratio
public import QD.Proofs.M8Distances.Step3Shares
public import QD.Proofs.M8Distances.Step3Numerics
public import QD.Proofs.M8Distances.Step3Window
public import QD.Proofs.M8Distances.Step3LocNumerics
public import QD.Proofs.M8Distances.Step3LocGroups
public import QD.Proofs.M8Distances.Step3LocFacts
public import QD.Proofs.M8Distances.CorrCount
public import QD.Proofs.M8Distances.Step3Large
public import QD.Lib.SiteFacts

/-!
# Lemma 13.8, Step 3, Step 3: the localized `C°` tail at the stop (proof of `LocCircBound`)

`locCircBound_holds`. Constants: `ε₂₀ = min(ε₂₀ of circLoc_tail, 1/8, 1/(2B + 1))` (`B = 32/√(4 - A'²)`,
`A' = max(-a, b)`); after `C_vol`: `K = C_vol + 2`, `p = 6C_vol + 2` in `farCoeff_of_stop` (giving `q, C_p, C`) and
`q₀ = 10⁸(C_vol + q)`; after `C_m, C_grid, ε`: `L₀` the maximum of the thresholds. On the interval: the groups of the
insertion boxes at `s_a` enlarged by `d = ⌈C₁h̃ + D_𝒬⌉` (`loc_groups`, `D_𝒬 = C_p(b' + b_𝒬)(1 + log ℓ_in)^C`,
`b' = max(1, h̃(s₁)ℓ_in^{3·10⁻⁸})`), the far coefficients `≤ ℓ_in^{-p}` at every time of the stop (`farCoeff_of_stop`),
`circLoc_tail` at `A = Ω`, its threshold below `β_C` (`circLoc_numerics_wide` with `geo_bound`, `ratio_facts`, `farSum_le`,
`incrementBound_le`) and its bound below `ε/(4D)` (`tail_share`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M8Distances

/-- **The localized `C°` tail at the stop**. See the module docstring. -/
theorem locCircBound_holds (hEnt : QD.M2Entries.Stmt) (hM2Cont : QD.M2Continuation.Stmt) (hM2Ito : QD.M2Ito.Stmt)
    (hLocal : QD.M2Locality.Stmt) (hInc : QD.Increments.Stmt) (hFl : QD.M1FloorClaim.Stmt)
    (hRel : QD.M3RelincrementClaim.Stmt) (hIto : QD.ItoFormula.Stmt) (hItoInt : QD.ItoIntegralExists.Stmt)
    (hVille : QD.SupermartingaleMaximal.Stmt) : LocCircBound := by
  intro cstar hc0 hc1 a b ha hab hb c₁ C₁ hc₁ hc₁' hC₁ Cf hCf
  obtain ⟨Cl, cl, C₂, Ll, εl, hCl, hcl, hC₂, -, hεl, hmain⟩ :=
    circLoc_tail hEnt hM2Cont hM2Ito hInc hFl hRel hIto hItoInt hVille hc0 hc1 ha hab hb
  have hA'2 : max (-a) b < 2 := max_lt (by linarith) hb
  have hA'0 : 0 ≤ max (-a) b := by
    rcases le_total 0 a with h | h
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  have hD4 : 0 < 4 - max (-a) b ^ 2 := by nlinarith
  set B := 32 / √(4 - max (-a) b ^ 2) with hBdef
  have hB0 : 0 ≤ B := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨min εl (min (1 / 8) (1 / (2 * B + 1))), by positivity, fun Cvol hCvol => ?_⟩
  obtain ⟨q, hq, Cp, Cfar, hCp, hCfar, hfar⟩ := farCoeff_of_stop hLocal hc0 hc1 ha hab hb (K := Cvol + 2)
    (by linarith) (p := 6 * Cvol + 2) (by positivity)
  refine ⟨10 ^ 8 * (Cvol + q), fun Cm Cgrid hCg ε hε => ?_⟩
  set K₁ := 4 * C₁ + 2 * Cp * (2 + Cgrid) + 3 with hK₁
  set v₀ := √((4 - max (-a) b ^ 2) / 64) with hv₀
  have hv0 : 0 < v₀ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨L1, -, h1⟩ := incrementBound_le hCl.le
  obtain ⟨L2, h2⟩ := Filter.eventually_atTop.1 (eventually_logpow_le_small (2 * K₁) hCfar)
  obtain ⟨L3, h3⟩ := Filter.eventually_atTop.1 (eventually_logpow_le_small (K₁ / c₁) hCfar)
  obtain ⟨L4, -, h4⟩ := circLoc_numerics_wide hC₂.le hCf hCvol.le
  obtain ⟨L5, -, h5⟩ := const_mul_rpow_le (C := 88) (a := -1) (b := -0.018) (by norm_num) (by norm_num)
  obtain ⟨L6, -, h6⟩ := tail_share hCl.le hcl hCvol.le hε Cm
  refine ⟨max (max (max Ll L1) (max L2 L3)) (max (max L4 L5) (max L6 (max (max 2 (2 * B))
    (max (2 + 1 / v₀) (1024 / (4 - max (-a) b ^ 2)))))), ?_⟩
  intro ℓin ℓ hLin hℓinℓ hℓ2 M hM hM2 hn3 Λ hΛ c hc hdeg 𝒢 hgrid E η hE hη hη1 qs hqs sa s₁ hs0 hsas₁ hs₁1 h4s h3s
    hLh Ω mΩ P ℱ W σ H' g ε₂ hSS hε₂0 hε₂1 N B' assign xQ hB D hD0 hDle S z Δ vs G
  have hle : ∀ x, x ≤ max (max (max Ll L1) (max L2 L3)) (max (max L4 L5) (max L6 (max (max 2 (2 * B))
      (max (2 + 1 / v₀) (1024 / (4 - max (-a) b ^ 2)))))) → x ≤ ℓin := fun x hx => hx.trans hLin
  have hL2' : (2 : ℝ) ≤ ℓin := hle _ (by simp)
  have hL1' : 1 ≤ ℓin := by linarith
  have hL0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓ := hL1'.trans hℓinℓ
  have hn1 : 1 ≤ M8.sideLength ℓ := one_le_sideLength hℓ1
  have hn1' : (1 : ℝ) ≤ M8.sideLength ℓ := by exact_mod_cast hn1
  have hX1 : 1 ≤ ℓin ^ Cvol := Real.one_le_rpow hL1' hCvol.le
  have hcard : (Fintype.card Λ : ℝ) = (M8.sideLength ℓ : ℝ) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]; push_cast; ring
  have hcX : (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol := hcard ▸ hn3
  have hNX : (N : ℝ) ≤ ℓin ^ Cvol := by
    have h := card_insertionBoxes_le hB
    rw [← Fintype.card_coe] at h
    exact (Nat.cast_le.2 h).trans hcX
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMX : (M : ℝ) ≤ ℓin ^ Cvol := le_of_sq_le_of_one_le hM1 hM2
  have hsa1 : (sa : ℝ) < 1 := (NNReal.coe_le_coe.2 hsas₁).trans_lt hs₁1
  obtain ⟨-, hT₁2, hTh, hhT⟩ := htilde_facts (NNReal.coe_le_coe.2 hsas₁) hs₁1 h4s hη h3s
  have hTℓ : ℓin ≤ heightLength (1 - (sa : ℝ)) 0 := le_heightLength_of_startTime hL0 hs0 hsa1
  have hh₀ : 0 < heightLength (1 - (sa : ℝ)) η := Real.rpow_pos_of_pos (by linarith) _
  have hwin : ∀ t : ℝ≥0, sa ≤ t → t ≤ s₁ → heightLength (1 - (sa : ℝ)) η ≤ heightLength (1 - t) η ∧
      heightLength (1 - t) η ≤ 2 * heightLength (1 - (sa : ℝ)) η :=
    fun t ht1 ht2 => height_window hη ht1 ht2 hs₁1.le h4s
  have hlg : 1 ≤ (1 + Real.log ℓin) ^ Cfar := Real.one_le_rpow (by linarith [Real.log_nonneg hL1']) hCfar.le
  have hgd0 : (0 : ℝ) ≤ M3.gridDiameter 𝒢 := Nat.cast_nonneg _
  have hb'1 : (1 : ℝ) ≤ max 1 (heightLength (1 - (s₁ : ℝ)) 0 * ℓin ^ (3 / 10 ^ 8 : ℝ)) := le_max_left _ _
  have hDQ : 0 ≤ Cp * (max 1 (heightLength (1 - (s₁ : ℝ)) 0 * ℓin ^ (3 / 10 ^ 8 : ℝ)) + M3.gridDiameter 𝒢) *
      (1 + Real.log ℓin) ^ Cfar :=
    mul_nonneg (mul_nonneg hCp.le (add_nonneg (zero_le_one.trans hb'1) hgd0)) (zero_le_one.trans hlg)
  have hTpos : 0 < heightLength (1 - (sa : ℝ)) 0 := by linarith
  have hC₁0 : (0 : ℝ) ≤ C₁ := (by norm_num : (0 : ℝ) ≤ 3).trans hC₁
  have hC₁T : 0 ≤ C₁ * heightLength (1 - (sa : ℝ)) 0 := mul_nonneg hC₁0 hTpos.le
  obtain ⟨o, U, n₁, m, ho, hUbox, hm, hnear, hn₁lo, hn₁hi, hmle⟩ :=
    loc_groups (mul_pos hc₁ hTpos) hC₁T hDQ hB
  have hgeo := geo_bound (C₁ := C₁) (lg := (1 + Real.log ℓin) ^ Cfar) hC₁0 hCp.le hCg.le
    (hL1'.trans hTℓ) hL1' hlg hT₁2
    (hgrid.trans (mul_le_mul_of_nonneg_left hTℓ hCg.le))
  have hY0 : 0 ≤ 4 * (C₁ * heightLength (1 - (sa : ℝ)) 0) + 2 * (Cp * (max 1 (heightLength (1 - (s₁ : ℝ)) 0 *
      ℓin ^ (3 / 10 ^ 8 : ℝ)) + M3.gridDiameter 𝒢) * (1 + Real.log ℓin) ^ Cfar) + 3 := by
    have := mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hDQ
    have := mul_nonneg (zero_le_four : (0 : ℝ) ≤ 4) hC₁T
    linarith
  have hhT₁ : heightLength (1 - (sa : ℝ)) 0 ≤ C₁ * heightLength (1 - (sa : ℝ)) 0 :=
    le_mul_of_one_le_left hTpos.le ((by norm_num : (1 : ℝ) ≤ 3).trans hC₁)
  obtain ⟨hr, hmr⟩ := ratio_facts (a := ℓin ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log ℓin) ^ Cfar) (K₁ := K₁)
    (hC₁T.trans hn₁lo) hn₁hi
    (hgeo.trans_eq (by ring)) hY0 hTpos hTh hc₁ hmle
    (le_of_eq_of_le (by ring) (h2 ℓin (hle _ (by simp)))) (le_of_eq_of_le (by ring) (h3 ℓin (hle _ (by simp)))) hL0
  have hR2 : M8.radius ℓin ^ 2 ≤ ℓin :=
    (radius_pow_le hL1' (by norm_num)).trans (Real.rpow_le_self_of_one_le hL1' (by norm_num))
  obtain ⟨hMK, hBW, hGW, hTW, hqW⟩ := farCoeff_sizes (B := B) (v := v₀) (q := q) (qs := qs) hL2' hCvol.le rfl
    (hle _ (by simp)) hv0 (hle _ (by simp)) (Nat.cast_nonneg _) hcX hR2 hMX hqs
  have h8 : ε₂ ≤ 1 / 8 := hε₂1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hBε : B * ε₂ ≤ 1 / 2 := mul_le_half hB0 (hε₂1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hLA : 1024 / (4 - max (-a) b ^ 2) ≤ ℓin := hle _ (by simp)
  have hfar' := fun ω (t : ℝ≥0) (ht1 : sa < t) (ht2 : t ≤ min (σ ω) s₁) =>
    hfar ℓin hL2' (M8.sideLength ℓ) Λ hΛ c hc hdeg M hM hMK E η hE hη hη1 ℓin hLA t s₁
      (hs0.trans (NNReal.coe_le_coe.2 ht1.le)) (NNReal.coe_le_coe.2 (ht2.trans (min_le_right _ _))) hs₁1
      (rat_le (NNReal.coe_lt_coe.2 ht1) h4s hη) (H' t ω) (g t ω) (hSS.herm t ω) 𝒢 (M8.sideLength ℓ) ℓin
      (M8.radius ℓin) ε₂ qs _ (hSS.live t ω ht1.le (ht2.trans (min_le_left _ _))).1
      (hSS.live t ω ht1.le (ht2.trans (min_le_left _ _))).2.2.1
      (hSS.live t ω ht1.le (ht2.trans (min_le_left _ _))).2.2.2 hε₂0.le h8 hBε hBW hGW hTW hqW hb'1
      ((mul_le_mul_of_nonneg_right (htilde_mono (NNReal.coe_le_coe.2 (ht2.trans (min_le_right _ _))) hs₁1)
        (by positivity)).trans (le_max_right _ _)) assign U hnear
  have hw : (1 : ℝ) ≤ ℓin ^ (0.001 : ℝ) := Real.one_le_rpow hL1' (by norm_num)
  have key := hmain _ nu_pos nu_le ℓin (hle _ (by simp)) ε₂ hε₂0 (hε₂1.trans (min_le_left _ _)) (M8.sideLength ℓ) Λ
    hΛ hn1 c hc hdeg M hM E η hE hη hη1 𝒢 sa s₁ _ hsas₁ hs₁1 hwin hh₀ Ω mΩ P ℱ W hSS.brown σ hSS.isStop hSS.le_stop
    H' g hSS.meas hSS.herm (fun t ω h => hSS.form t ω h) hSS.cont hSS.adapt (hSS.gcont_min s₁) (hSS.branch_min s₁)
    (hSS.live_min s₁) N assign U o n₁ m ho hUbox hm (hhT.trans (hhT₁.trans hn₁lo)) (ℓin ^ (-(6 * Cvol + 2)))
    (Fintype.card (Root Λ) * ℓin ^ (-(6 * Cvol + 2))) (ℓin ^ (0.001 : ℝ)) (by positivity) (by positivity) hw
    (fun ω ι t ht1 ht2 x y hxy => (hfar' ω t ht1 ht2).1 ι x y hxy)
    (fun k ω t ht1 ht2 x y hxy => (hfar' ω t ht1 ht2).2 k x y hxy) univ MeasurableSet.univ
  simp only [univ_inter, hSS.prob_univ, mul_one] at key
  -- the far sum
  have hdir : (Fintype.card (CubeDirection Λ M) : ℝ) ≤ 9 * (ℓin ^ Cvol) ^ 2 :=
    dir_le_sq dir_card_le (Nat.cast_nonneg _) hcX hM2
  have hrt : (Fintype.card (Root Λ) : ℝ) ≤ 4 * ℓin ^ Cvol :=
    root_card_le.trans (mul_le_mul_of_nonneg_left hcX (by norm_num))
  have hn2 : 1 + (M8.sideLength ℓ : ℝ) ^ 2 ≤ 2 * ℓin ^ Cvol := one_add_sq_le hn1' hn3
  have hfs := farSum_le hX1 hL1' (e := ℓin ^ (-(6 * Cvol + 2))) (by positivity) (Nat.cast_nonneg N) hNX
    (Nat.cast_nonneg _) hcX (Nat.cast_nonneg _) hdir (Nat.cast_nonneg _) hrt hn2
  rw [farSum_rpow hL0] at hfs
  have hfs' := hfs.trans (h5 ℓin (hle _ (by simp)))
  set εf := (N : ℝ) * ((Fintype.card Λ : ℝ) ^ 2 * (2 * (√(2 * ℓin ^ (0.001 : ℝ)) *
    (√(Fintype.card (CubeDirection Λ M) + 1) * ℓin ^ (-(6 * Cvol + 2)))) +
      Fintype.card (Root Λ) * ℓin ^ (-(6 * Cvol + 2)))) with hεf
  have hεf0 : 0 ≤ εf := by positivity
  obtain ⟨he, he'⟩ := tail_factor_le (n := (M8.sideLength ℓ : ℝ)) s₁.2 hεf0
  have hε₀ : M3.incrementBound Cl (M3.lengthR ℓin ((10 : ℝ) ^ (-16 : ℤ))) (ℓin ^ (0.001 : ℝ))
      (ℓin ^ (-(4 / 100 : ℝ))) ≤ ℓin ^ (-0.018 : ℝ) := by
    rw [neg_four_div_hundred]; exact h1 ℓin (hle _ (by simp))
  have hthr := h4 ℓin ℓ (hle _ (by simp)) hℓ1 hℓ2 m _ _ εf _ (Nat.cast_nonneg _) hmr (by positivity) hr
    (by unfold M3.incrementBound; positivity) hε₀ hεf0 (he'.trans hfs') (he.trans hfs')
  have hv : vs = vStarPair (scStieltjes z) (conj (scStieltjes z)) := by
    change vStarPair _ (scStieltjes (conj z)) = _
    rw [QD.Lib.Semicircle.scStieltjes_conj]
  refine le_trans (measure_mono fun ω hω => ?_) (key.trans ?_)
  · obtain ⟨t, ht1, ht2, ht3⟩ := hω
    rw [hv] at ht3
    exact ⟨t, ht1, ht2, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hthr) ht3⟩
  · have hk : (Fintype.card (Λ × Λ × Bool) : ℝ) = 2 * (Fintype.card Λ : ℝ) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_bool]; push_cast; ring
    rw [ofReal_tail_eq (by positivity) (by positivity), hk]
    exact ENNReal.ofReal_le_ofReal (h6 ℓin (hle _ (by simp)) D hD0 hDle N _ _ (Nat.cast_nonneg _) hNX
      (Nat.cast_nonneg _) hcX (by positivity) hn3).2

end QD.M8Distances
