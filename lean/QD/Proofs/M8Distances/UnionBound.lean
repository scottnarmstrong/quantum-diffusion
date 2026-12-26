module

public import QD.Proofs.M8Distances.MeshCount

/-!
# Lemma 13.8: the union bound over intervals, parameters and horizons (proof of Lemma 13.8)

The events of `CIntervalBound`, one per correction interval `[c, c')`, `j ≤ j_fin` and horizon `s' ≥ c`, each of probability
`≤ ε/(5K_corr(j_fin + 1)|mesh|)`, have a union of probability `≤ ε/5`: a correction interval is determined by its left end
(`IsCorrectionInterval.right_unique`), so there are at most `K_corr` of them.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.M8Distances

/-- A correction interval is determined by its left end. -/
lemma IsCorrectionInterval.right_unique {ℓ ℓin c c₁ c₂ : ℝ} (h₁ : IsCorrectionInterval ℓ ℓin c c₁)
    (h₂ : IsCorrectionInterval ℓ ℓin c c₂) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with h | h | h
  · exact absurd ⟨h₁.2.2.1, h⟩ (h₂.2.2.2 c₁ h₁.2.1)
  · exact h
  · exact absurd ⟨h₂.2.2.1, h⟩ (h₁.2.2.2 c₂ h₂.2.1)

/-- **The union bound.** -/
theorem measure_union_intervals_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ℓ ℓin : ℝ} (hℓin : 1 ≤ ℓin)
    (Cm jfin : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (A : ℝ → ℝ → ℕ → ℝ → Set Ω)
    (hA : ∀ c c', IsCorrectionInterval ℓ ℓin c c' → ∀ j ≤ jfin, ∀ s' ∈ meshHorizons ℓ ℓin Cm, c ≤ s' →
      μ (A c c' j s') ≤ ENNReal.ofReal (ε / (5 * kCorr ℓ ℓin * (jfin + 1) * (meshHorizons ℓ ℓin Cm).ncard))) :
    μ {ω | ∃ c c', IsCorrectionInterval ℓ ℓin c c' ∧ ∃ j ≤ jfin, ∃ s' ∈ meshHorizons ℓ ℓin Cm, c ≤ s' ∧
      ω ∈ A c c' j s'} ≤ ENNReal.ofReal (ε / 5) := by
  classical
  set T := (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hℓin).toFinset with hT
  set H := (meshHorizons_finite (ℓ := ℓ) hℓin Cm).toFinset with hH
  set P := (T ×ˢ T).filter fun p => IsCorrectionInterval ℓ ℓin p.1 p.2 with hP
  set I := (P ×ˢ Finset.range (jfin + 1)) ×ˢ H with hI
  set b := ENNReal.ofReal (ε / (5 * kCorr ℓ ℓin * (jfin + 1) * (meshHorizons ℓ ℓin Cm).ncard)) with hb
  set B : ((ℝ × ℝ) × ℕ) × ℝ → Set Ω := fun i =>
    if IsCorrectionInterval ℓ ℓin i.1.1.1 i.1.1.2 ∧ i.1.2 ≤ jfin ∧ i.2 ∈ meshHorizons ℓ ℓin Cm ∧ i.1.1.1 ≤ i.2
    then A i.1.1.1 i.1.1.2 i.1.2 i.2 else ∅ with hB
  have hsub : {ω | ∃ c c', IsCorrectionInterval ℓ ℓin c c' ∧ ∃ j ≤ jfin, ∃ s' ∈ meshHorizons ℓ ℓin Cm, c ≤ s' ∧
      ω ∈ A c c' j s'} ⊆ ⋃ i ∈ I, B i := by
    rintro ω ⟨c, c', hcc, j, hj, s', hs', hcs, hω⟩
    refine Set.mem_biUnion (x := (((c, c'), j), s')) ?_ ?_
    · refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(Set.Finite.mem_toFinset _).2 hcc.1, (Set.Finite.mem_toFinset _).2 hcc.2.1⟩, hcc⟩,
        Finset.mem_range.2 (Nat.lt_succ_of_le hj)⟩, (Set.Finite.mem_toFinset _).2 hs'⟩
    · simp only [hB]
      rw [ite_eq_left (⟨hcc, hj, hs', hcs⟩ : IsCorrectionInterval ℓ ℓin c c' ∧ j ≤ jfin ∧
        s' ∈ meshHorizons ℓ ℓin Cm ∧ c ≤ s')]
      exact hω
  have hBle : ∀ i ∈ I, μ (B i) ≤ b := by
    intro i _
    simp only [hB]
    split_ifs with h
    · exact hA _ _ h.1 _ h.2.1 _ h.2.2.1 h.2.2.2
    · simp
  have hPcard : P.card ≤ kCorr ℓ ℓin := by
    have hinj : Set.InjOn Prod.fst (P : Set (ℝ × ℝ)) := by
      intro p hp q hq hpq
      have hp' := (Finset.mem_filter.1 hp).2
      have hq' := (Finset.mem_filter.1 hq).2
      rw [hpq] at hp'
      exact Prod.ext hpq (hp'.right_unique hq')
    calc P.card = (P.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card fun x hx => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
      _ = kCorr ℓ ℓin := by rw [hT, kCorr, Set.ncard_eq_toFinset_card _ (QD.Lib.M8Path.finite_correctionTimes hℓin)]
  have hHcard : H.card = (meshHorizons ℓ ℓin Cm).ncard := by
    rw [hH, Set.ncard_eq_toFinset_card _ (meshHorizons_finite hℓin Cm)]
  have hIcard : (I.card : ℝ) ≤ kCorr ℓ ℓin * (jfin + 1) * (meshHorizons ℓ ℓin Cm).ncard := by
    rw [hI, Finset.card_product, Finset.card_product, Finset.card_range, hHcard]
    push_cast
    gcongr
  have hK : (0 : ℝ) < kCorr ℓ ℓin := by exact_mod_cast one_le_kCorr hℓin
  have hN : (0 : ℝ) < (meshHorizons ℓ ℓin Cm).ncard := by exact_mod_cast one_le_ncard_meshHorizons hℓin Cm
  have hD : (0 : ℝ) < 5 * kCorr ℓ ℓin * (jfin + 1) * (meshHorizons ℓ ℓin Cm).ncard := by positivity
  calc _ ≤ μ (⋃ i ∈ I, B i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, μ (B i) := measure_biUnion_finset_le I B
    _ ≤ ∑ _i ∈ I, b := Finset.sum_le_sum hBle
    _ = ENNReal.ofReal (I.card * (ε / (5 * kCorr ℓ ℓin * (jfin + 1) * (meshHorizons ℓ ℓin Cm).ncard))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hb, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (ε / 5) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_div_iff₀ hD (by norm_num)]
        have := mul_le_mul_of_nonneg_left hIcard (by positivity : (0 : ℝ) ≤ ε * 5)
        nlinarith

end QD.M8Distances
