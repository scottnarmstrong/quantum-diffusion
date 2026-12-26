module

public import QD.Proofs.M8Distances.CBound
public import QD.Lib.M8Path

/-!
# Lemma 13.8, the strict-bounds step: the correction times up to a time, in order (§13.2, proof of Lemma 13.8)

The chain of the strict-bounds step at a reached time `t` runs through the correction times `s₀ = c₀ < c₁ < … < c_{n-1} ≤ t`
(both sides of each)
and ends at `t`. `exists_corrEnum` enumerates them: `1 ≤ n ≤ K_corr`, consecutive ones bound correction intervals
(`IsCorrectionInterval`), every correction time `≤ t` is one of them, and the next correction time after `c_{n-1}` is after `t`.
-/

@[expose] public section

namespace QD.M8Distances

/-- **The correction times up to `t`, in order.** -/
lemma exists_corrEnum {ℓ ℓin t : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (ht : M8.startTime ℓin ≤ t) :
    ∃ (n : ℕ) (c : ℕ → ℝ), 1 ≤ n ∧ n ≤ kCorr ℓ ℓin ∧ c 0 = M8.startTime ℓin ∧
      (∀ i < n, M8.IsCorrectionTime ℓ ℓin (c i) ∧ c i ≤ t) ∧
      (∀ i, i + 1 < n → IsCorrectionInterval ℓ ℓin (c i) (c (i + 1))) ∧
      (∀ s, M8.IsCorrectionTime ℓ ℓin s → s ≤ t → ∃ i < n, s = c i) ∧
      (∀ s, M8.IsCorrectionTime ℓ ℓin s → c (n - 1) < s → t < s) := by
  classical
  set T := (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ t) with hT
  have hmemT : ∀ s, s ∈ T ↔ M8.IsCorrectionTime ℓ ℓin s ∧ s ≤ t := fun s => by
    rw [hT, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have h0T : M8.startTime ℓin ∈ T := (hmemT _).2 ⟨Or.inl rfl, ht⟩
  set n := T.card with hn
  have hn0 : 0 < n := Finset.card_pos.2 ⟨_, h0T⟩
  set e := T.orderEmbOfFin hn.symm with he
  let c : ℕ → ℝ := fun i => if h : i < n then e ⟨i, h⟩ else t
  have hc : ∀ i (h : i < n), c i = e ⟨i, h⟩ := fun i h => by simp only [c, h, ↓reduceDIte]
  have hcT : ∀ i (h : i < n), c i ∈ T := fun i h => by
    rw [hc i h]
    exact T.orderEmbOfFin_mem hn.symm _
  have hlt : ∀ i k (hi : i < n) (hk : k < n), c i < c k ↔ i < k := fun i k hi hk => by
    rw [hc i hi, hc k hk, e.lt_iff_lt, Fin.mk_lt_mk]
  have hsurj : ∀ s ∈ T, ∃ i < n, s = c i := by
    intro s hs
    have : s ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact hs
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, (hc i hi).symm⟩
  refine ⟨n, c, hn0, ?_, ?_, fun i hi => (hmemT _).1 (hcT i hi), ?_, fun s hs hst => hsurj s ((hmemT s).2 ⟨hs, hst⟩), ?_⟩
  · have hsub : (T : Set ℝ) ⊆ {s : ℝ | M8.IsCorrectionTime ℓ ℓin s} := fun s hs => ((hmemT s).1 hs).1
    have := Set.ncard_le_ncard hsub (QD.Lib.M8Path.finite_correctionTimes hL)
    rw [Set.ncard_coe_finset] at this
    exact this
  · rw [hc 0 hn0, he, Finset.orderEmbOfFin_zero hn.symm hn0]
    refine le_antisymm (Finset.min'_le T _ h0T) (Finset.le_min' _ _ _ fun y hy => ?_)
    exact QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ ((hmemT y).1 hy).1
  · intro i hi
    have hi' : i < n := by omega
    refine ⟨((hmemT _).1 (hcT i hi')).1, ((hmemT _).1 (hcT _ hi)).1, (hlt i (i + 1) hi' hi).2 (by omega), ?_⟩
    rintro s hs ⟨h1, h2⟩
    obtain ⟨k, hk, rfl⟩ := hsurj s ((hmemT s).2 ⟨hs, h2.le.trans ((hmemT _).1 (hcT _ hi)).2⟩)
    have a := (hlt i k hi' hk).1 h1
    have b := (hlt k (i + 1) hk hi).1 h2
    omega
  · intro s hs hlast
    by_contra hst
    push Not at hst
    obtain ⟨k, hk, rfl⟩ := hsurj s ((hmemT s).2 ⟨hs, hst⟩)
    have := (hlt (n - 1) k (by omega) hk).1 hlast
    omega

end QD.M8Distances
