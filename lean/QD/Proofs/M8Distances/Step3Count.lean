module

public import QD.Proofs.M8Distances.Step3Num
public import QD.Lib.M8Shared

/-!
# Lemma 13.8, Step 3: the polynomial counts of Step 3

"All unions here are polynomial in `ℓ_in`". The failure probability allowed to one triple `(interval, j, horizon)` by
`CIntervalBound` is `ε/(5K_corr(j_fin + 1)|mesh|)`; its denominator is polynomial in `ℓ_in`:
* `ncard_meshHorizons_le`: `|mesh| ≤ ℓ_in^{C_m} + 1 + K_corr` (the mesh points `s₀ + iℓ_in^{-C_m} ≤ s_fin` have
  `i ≤ (s_fin - s₀)ℓ_in^{C_m} ≤ ℓ_in^{C_m}`);
* `jFin_add_one_le`: `j_fin + 1 ≤ ℓ_in` for `ℓ_in` large (`j_fin ≤ 2C_vol log ℓ_in + 1`, `QD.Lib.M8Shared.jFin_facts`);
* `denom_le`: `5K_corr(j_fin + 1)|mesh| ≤ 15ℓ_in^{C_m + 3}` for `ℓ_in ≥ L₀(C_vol, C_m)`, `1 ≤ ℓ`, `ℓ² ≤ ℓ_in^{C_vol}`;
* `card_cube_le`: the cube has `|Λ| = n³ ≤ ℓ_in^{C_vol}` sites (from `M8.Orders`), which bounds the groups and `|Λ|²` the blocks.
-/

@[expose] public section

namespace QD.M8Distances

/-- **The number of horizons**: `|mesh| ≤ ℓ_in^{C_m} + 1 + K_corr` for `ℓ_in ≥ 1`, `ℓ ≥ 0`. -/
lemma ncard_meshHorizons_le {ℓ ℓin : ℝ} (hℓin : 1 ≤ ℓin) (hℓ : 0 ≤ ℓ) (Cm : ℕ) :
    ((meshHorizons ℓ ℓin Cm).ncard : ℝ) ≤ ℓin ^ (Cm : ℝ) + 1 + kCorr ℓ ℓin := by
  have hL0 : 0 < ℓin := by linarith
  have hδ : 0 < ℓin ^ (-(Cm : ℝ)) := Real.rpow_pos_of_pos hL0 _
  set N := ⌊(M8.finTime ℓ - M8.startTime ℓin) / ℓin ^ (-(Cm : ℝ))⌋₊ + 1 with hN
  set F : Finset ℝ := (Finset.range N).image fun i : ℕ => M8.startTime ℓin + i * ℓin ^ (-(Cm : ℝ)) with hF
  have hsub : meshHorizons ℓ ℓin Cm ⊆ (F : Set ℝ) ∪ {s : ℝ | M8.IsCorrectionTime ℓ ℓin s} := by
    rintro s (⟨⟨i, rfl⟩, hs⟩ | h)
    · refine Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), rfl⟩))
      rw [le_div_iff₀ hδ]
      linarith
    · exact Or.inr h
  have h1 := Set.ncard_le_ncard hsub (F.finite_toSet.union (QD.Lib.M8Path.finite_correctionTimes hℓin))
  have h2 := Set.ncard_union_le (F : Set ℝ) {s : ℝ | M8.IsCorrectionTime ℓ ℓin s}
  rw [Set.ncard_coe_finset] at h2
  have h3 : F.card ≤ N := Finset.card_image_le.trans (Finset.card_range N).le
  have hx : (M8.finTime ℓ - M8.startTime ℓin) / ℓin ^ (-(Cm : ℝ)) ≤ ℓin ^ (Cm : ℝ) := by
    rw [div_le_iff₀ hδ, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero, M8.finTime, M8.startTime]
    have h4 : ℓin ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hℓin (by norm_num)
    have h5 : 0 ≤ ℓ ^ (-2 : ℝ) := Real.rpow_nonneg hℓ _
    linarith
  have h4 : (N : ℝ) ≤ ℓin ^ (Cm : ℝ) + 1 := by
    rw [hN, Nat.cast_add, Nat.cast_one]
    refine add_le_add_left ?_ 1
    rcases le_total ((M8.finTime ℓ - M8.startTime ℓin) / ℓin ^ (-(Cm : ℝ))) 0 with h | h
    · rw [Nat.floor_of_nonpos h, Nat.cast_zero]
      exact Real.rpow_nonneg hL0.le _
    · exact (Nat.floor_le h).trans hx
  have h5 : (meshHorizons ℓ ℓin Cm).ncard ≤ N + kCorr ℓ ℓin := h1.trans (h2.trans (by unfold kCorr; omega))
  calc ((meshHorizons ℓ ℓin Cm).ncard : ℝ) ≤ ((N + kCorr ℓ ℓin : ℕ) : ℝ) := by exact_mod_cast h5
    _ ≤ ℓin ^ (Cm : ℝ) + 1 + kCorr ℓ ℓin := by push_cast; linarith

/-- `j_fin + 1 ≤ ℓ_in` for `ℓ_in ≥ L₀(C_vol)`, when `0 < ℓ`, `ℓ² ≤ ℓ_in^{C_vol}`. -/
lemma jFin_add_one_le {Cvol : ℝ} (hCvol : 0 ≤ Cvol) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → 0 < ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol → (M8.jFin ℓ ℓin : ℝ) + 1 ≤ ℓin := by
  obtain ⟨L₀, hL₀, h⟩ := const_mul_rpow_le (C := 4 * Cvol + 2) (a := 1 / 2) (b := 1) (by positivity) (by norm_num)
  refine ⟨L₀, hL₀, fun ℓin ℓ hL hℓ hsq => ?_⟩
  have hL1 : 1 ≤ ℓin := hL₀.trans hL
  have hL0 : 0 < ℓin := by linarith
  have hj := (QD.Lib.M8Shared.jFin_facts hL1 hCvol hℓ hsq).1
  have hlog : Real.log ℓin ≤ ℓin ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hL0.le (by norm_num)
  have hq : 1 ≤ ℓin ^ (1 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have h1 := h ℓin hL
  rw [Real.rpow_one] at h1
  have h2 : 2 * Cvol * Real.log ℓin ≤ 4 * Cvol * ℓin ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * Cvol by linarith)
    linarith
  nlinarith

/-- **The denominator of `CIntervalBound` is polynomial**: `5K_corr(j_fin + 1)|mesh| ≤ 15ℓ_in^{C_m + 3}` for `ℓ_in` large. -/
lemma denom_le {Cvol : ℝ} (hCvol : 0 ≤ Cvol) (Cm : ℕ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → 1 ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol →
      5 * (kCorr ℓ ℓin : ℝ) * ((M8.jFin ℓ ℓin : ℝ) + 1) * ((meshHorizons ℓ ℓin Cm).ncard : ℝ) ≤
        15 * ℓin ^ ((Cm : ℝ) + 3) := by
  obtain ⟨L₁, hL₁, hK⟩ := mul_kCorr_le_rpow (C := 1) (ε := 1) zero_le_one hCvol one_pos
  obtain ⟨L₂, hL₂, hJ⟩ := jFin_add_one_le hCvol
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun ℓin ℓ hL hℓ hsq => ?_⟩
  have hL1 : 1 ≤ ℓin := hL₁.trans ((le_max_left _ _).trans hL)
  have hL0 : 0 < ℓin := by linarith
  have hk : (kCorr ℓ ℓin : ℝ) ≤ ℓin := by
    have := hK ℓin ℓ ((le_max_left _ _).trans hL) hℓ hsq
    rwa [one_mul, Real.rpow_one] at this
  have hj := hJ ℓin ℓ ((le_max_right _ _).trans hL) (by linarith) hsq
  have hm := ncard_meshHorizons_le hL1 (by linarith : (0 : ℝ) ≤ ℓ) Cm
  have hp : ℓin ^ (Cm : ℝ) ≤ ℓin ^ ((Cm : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hp1 : 1 ≤ ℓin ^ ((Cm : ℝ) + 1) := Real.one_le_rpow hL1 (by positivity)
  have hpL : ℓin ≤ ℓin ^ ((Cm : ℝ) + 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ (Cm : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) Cm])
  have hmesh : ((meshHorizons ℓ ℓin Cm).ncard : ℝ) ≤ 3 * ℓin ^ ((Cm : ℝ) + 1) := by linarith
  have e : ℓin ^ ((Cm : ℝ) + 3) = ℓin * ℓin * ℓin ^ ((Cm : ℝ) + 1) := by
    rw [show (Cm : ℝ) + 3 = 1 + 1 + ((Cm : ℝ) + 1) by ring, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have hk0 : (0 : ℝ) ≤ kCorr ℓ ℓin := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (M8.jFin ℓ ℓin : ℝ) + 1 := by positivity
  rw [e]
  calc 5 * (kCorr ℓ ℓin : ℝ) * ((M8.jFin ℓ ℓin : ℝ) + 1) * ((meshHorizons ℓ ℓin Cm).ncard : ℝ)
      ≤ 5 * ℓin * ℓin * (3 * ℓin ^ ((Cm : ℝ) + 1)) := by gcongr
    _ = 15 * (ℓin * ℓin * ℓin ^ ((Cm : ℝ) + 1)) := by ring

end QD.M8Distances
