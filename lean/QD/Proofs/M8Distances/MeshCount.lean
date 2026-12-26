module

public import QD.Proofs.M8Distances.CBound
public import QD.Lib.M8Path

/-!
# Lemma 13.8: the correction times and the horizons are finite (§13.2)

For `ℓ_in ≥ 1` and `δ = ℓ_in^{-C_m} > 0`, the correction times (`M8.IsCorrectionTime`) and the horizons (`meshHorizons`) form
finite sets containing `s₀`, so `K_corr ≥ 1` and `|mesh| ≥ 1`: the denominator `5K_corr(j_fin + 1)|mesh|` of
`CIntervalBound` is positive and the union bound over the triples `(interval, j, horizon)` is a finite sum.
* `QD.Lib.M8Path.finite_correctionTimes`, `one_le_kCorr`;
* `meshHorizons_finite`, `one_le_ncard_meshHorizons`.
-/

@[expose] public section

namespace QD.M8Distances

/-- `K_corr ≥ 1`: `s₀` is a correction time. -/
lemma one_le_kCorr {ℓ ℓin : ℝ} (hℓin : 1 ≤ ℓin) : 1 ≤ kCorr ℓ ℓin :=
  (Set.ncard_pos (QD.Lib.M8Path.finite_correctionTimes hℓin)).2 ⟨M8.startTime ℓin, Or.inl rfl⟩

/-- The horizons form a finite set (`ℓ_in ≥ 1`): the mesh points `s₀ + iδ ≤ s_fin` have `i ≤ (s_fin - s₀)/δ`. -/
lemma meshHorizons_finite {ℓ ℓin : ℝ} (hℓin : 1 ≤ ℓin) (Cm : ℕ) : (meshHorizons ℓ ℓin Cm).Finite := by
  have hδ : 0 < ℓin ^ (-(Cm : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  refine (((Finset.range (⌊(M8.finTime ℓ - M8.startTime ℓin) / ℓin ^ (-(Cm : ℝ))⌋₊ + 1)).finite_toSet.image
    fun i : ℕ => M8.startTime ℓin + i * ℓin ^ (-(Cm : ℝ))).union (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hℓin)).subset ?_
  rintro s (⟨⟨i, rfl⟩, hs⟩ | h)
  · refine Or.inl ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_))), rfl⟩
    rw [le_div_iff₀ hδ]
    linarith
  · exact Or.inr h

/-- `|mesh| ≥ 1`: `s₀` is a horizon. -/
lemma one_le_ncard_meshHorizons {ℓ ℓin : ℝ} (hℓin : 1 ≤ ℓin) (Cm : ℕ) : 1 ≤ (meshHorizons ℓ ℓin Cm).ncard :=
  (Set.ncard_pos (meshHorizons_finite hℓin Cm)).2 ⟨M8.startTime ℓin, Or.inr (Or.inl rfl)⟩

end QD.M8Distances
