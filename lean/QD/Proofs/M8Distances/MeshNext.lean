module

public import QD.Proofs.M8Distances.CBound

/-!
# Lemma 13.8: the next horizon of the mesh

"Take the next point of a deterministic polynomial mesh for the horizon of each comparison." Every `t ∈ [s₀, s_fin]` has a
horizon `s' ∈ meshHorizons` with `t ≤ s' ≤ t + ℓ_in^{-C_m}` (`exists_next_horizon`): the first mesh point `s₀ + iδ ≥ t`, or
`s_fin` (a correction time) if that point lies beyond `s_fin`.
-/

@[expose] public section

namespace QD.M8Distances

/-- **The next horizon.** -/
lemma exists_next_horizon {ℓ ℓin : ℝ} (hℓin : 0 < ℓin) (Cm : ℕ) {t : ℝ} (ht0 : M8.startTime ℓin ≤ t)
    (ht1 : t ≤ M8.finTime ℓ) :
    ∃ s' ∈ meshHorizons ℓ ℓin Cm, t ≤ s' ∧ s' ≤ t + ℓin ^ (-(Cm : ℝ)) := by
  set δ := ℓin ^ (-(Cm : ℝ)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hℓin _
  set i := ⌈(t - M8.startTime ℓin) / δ⌉₊ with hi
  have h1 : (t - M8.startTime ℓin) / δ ≤ i := Nat.le_ceil _
  have h2 : (i : ℝ) < (t - M8.startTime ℓin) / δ + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hδ0.le)
  have hlo : t ≤ M8.startTime ℓin + i * δ := by
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hhi : M8.startTime ℓin + i * δ ≤ t + δ := by
    have := mul_lt_mul_of_pos_right h2 hδ0
    rw [add_mul, div_mul_cancel₀ _ hδ0.ne'] at this
    linarith
  by_cases hfin : M8.startTime ℓin + i * δ ≤ M8.finTime ℓ
  · exact ⟨_, Or.inl ⟨⟨i, rfl⟩, hfin⟩, hlo, hhi⟩
  · exact ⟨M8.finTime ℓ, Or.inr (Or.inr (Or.inr rfl)), ht1, by linarith⟩

end QD.M8Distances
