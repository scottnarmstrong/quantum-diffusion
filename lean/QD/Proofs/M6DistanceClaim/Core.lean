module

public import QD.Proofs.M6DistanceClaim.ChainRun
public import QD.Proofs.M6DistanceClaim.RealRun

/-!
# `M6DistanceClaim`: the chain at the doubling times and the given time

The chain of comparisons runs through the doubling times `t_0 = 0 ≤ t_1 ≤ … ≤ t_K ≤ s` and ends at the given time `s ≤ t_{K+1}`
(§10.4, "at the preceding doubling times, including time zero, and the given time"). Each step goes from a doubling time
`t_j` to a time `u ≤ t_{j+1}`, where `h(u) ≤ 2 h(t_j)` and Lemma 10.7 applies.
-/

@[expose] public section

open scoped Matrix ENNReal NNReal

namespace QD.M6DistanceClaim

/-- The times of the chain: the doubling times up to `t_K`, then `s`. -/
noncomputable def chainTime (dt : ℕ → ℝ≥0) (K : ℕ) (s : ℝ≥0) (j : ℕ) : ℝ≥0 :=
  if j ≤ K then dt j else s

section Times

variable {dt : ℕ → ℝ≥0} {K : ℕ} {s : ℝ≥0}

lemma chainTime_le (hdt : Monotone dt) (hKs : dt K ≤ s) (j : ℕ) : chainTime dt K s j ≤ s := by
  unfold chainTime
  split_ifs with h
  · exact (hdt h).trans hKs
  · exact le_rfl

lemma chainTime_zero (hdt0 : dt 0 = 0) : chainTime dt K s 0 = 0 := by
  simp [chainTime, hdt0]

lemma chainTime_last : chainTime dt K s (K + 1) = s := by
  simp [chainTime]

lemma chainTime_mono (hdt : Monotone dt) (hKs : dt K ≤ s) :
    ∀ j < K + 1, (chainTime dt K s j : ℝ) ≤ chainTime dt K s (j + 1) := by
  intro j hj
  rw [NNReal.coe_le_coe]
  unfold chainTime
  split_ifs with h h'
  · exact hdt (Nat.le_succ j)
  · exact (hdt (by omega : j ≤ K)).trans hKs
  · omega
  · omega

/-- A step of the chain goes from the doubling time `t_{j-1}` to a time in `[t_{j-1}, t_j]`. -/
lemma chainTime_step (hdt : Monotone dt) (hKs : dt K ≤ s) (hsK : s ≤ dt (K + 1)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ K + 1) :
    chainTime dt K s (j - 1) = dt (j - 1) ∧ dt (j - 1) ≤ chainTime dt K s j ∧ chainTime dt K s j ≤ dt (j - 1 + 1) := by
  have e : chainTime dt K s (j - 1) = dt (j - 1) := by
    unfold chainTime
    split_ifs with h
    · rfl
    · omega
  refine ⟨e, ?_, ?_⟩
  · rw [← e, ← NNReal.coe_le_coe]
    have := chainTime_mono hdt hKs (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj1] at this
  · rw [Nat.sub_add_cancel hj1]
    unfold chainTime
    split_ifs with h
    · exact le_rfl
    · rwa [show j = K + 1 by omega]

end Times

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The distance at the given time from the direct continuation of the data at zero. -/
lemma dist_core {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Δ vs : ℂ} {ref : ℝ → Matrix Λ Λ ℂ} {R₀ C : ℝ}
    (hC : ChainProp S 𝒬 Δ vs ref R₀ C) (hC0 : 0 ≤ C) (v : ℝ≥0 → Λ → ℂ) (X : ℝ≥0 → Matrix Λ Λ ℂ)
    (dt : ℕ → ℝ≥0) (K : ℕ) (s : ℝ≥0) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hR : δ + ε ≤ R₀) (hdt0 : dt 0 = 0)
    (hdt : Monotone dt) (hKs : dt K ≤ s) (hsK : s ≤ dt (K + 1)) (hs1 : (s : ℝ) ≤ 1) (hpos : 0 < ‖Δ‖ + (1 - s))
    (hlive : ∀ u ≤ s, WardPair S (1 - u) Δ (v u) (X u) ∧
      distOpp S 𝒬 (1 - u) Δ vs (v u) (X u) (fun _ => vs) (ref u) ≤ ENNReal.ofReal δ)
    (hcmp : ∀ j ≤ K, ∀ u, dt j ≤ u → u ≤ s → u ≤ dt (j + 1) →
      IsUnit (1 - ((u - dt j : ℝ) : ℂ) • (X (dt j) * cplx S)) ∧
      distOpp S 𝒬 (1 - u) Δ vs (v u) (X u) (v (dt j)) (continuation S (u - dt j) (X (dt j))) ≤ ENNReal.ofReal ε) :
    IsUnit (1 - ((s : ℝ) : ℂ) • (X 0 * cplx S)) ∧
      distOpp S 𝒬 (1 - s) Δ vs (v s) (X s) (v 0) (continuation S s (X 0)) ≤ ENNReal.ofReal (C * ((K + 1) * ε)) := by
  have hTs := chainTime_le (K := K) hdt hKs
  have h := chain_run hC hC0 (K + 1) (fun j => (chainTime dt K s j : ℝ)) (fun j => v (chainTime dt K s j))
    (fun j => X (chainTime dt K s j)) hδ hε hR
    (NNReal.coe_nonneg _) (chainTime_mono hdt hKs) (by rw [chainTime_last]; exact hs1)
    (by rw [chainTime_last]; exact hpos)
    (fun j _ => by
      have : (chainTime dt K s j : ℝ) ≤ s := NNReal.coe_le_coe.2 (hTs j)
      have := norm_nonneg Δ
      linarith)
    (fun j _ => (hlive _ (hTs j)).1) (fun j _ => (hlive _ (hTs j)).2)
    (fun j hj1 hjk => by
      obtain ⟨e, h1, h2⟩ := chainTime_step hdt hKs hsK hj1 hjk
      simp only [e]
      exact hcmp (j - 1) (by omega) _ h1 (hTs j) h2)
  simp only [chainTime_last, chainTime_zero hdt0, NNReal.coe_zero, sub_zero, Nat.cast_succ] at h
  exact h

/-- The relative error at the given time at `η = 0`. -/
lemma real_core {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {vr κ c₀ C δ ε : ℝ}
    (hRC : RealChainProp S 𝒬 (vr : ℂ) c₀ C) (hE : EProp S 𝒬 (vr : ℂ)) (hC0 : 0 ≤ C) (hκ : 0 < κ) (hvr : κ ≤ vr)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hc₀ : δ + δ / κ ≤ c₀) (v : ℝ≥0 → Λ → ℝ) (X : ℝ≥0 → Matrix Λ Λ ℝ)
    (dt : ℕ → ℝ≥0) (K : ℕ) (s : ℝ≥0) (hdt0 : dt 0 = 0) (hdt : Monotone dt) (hKs : dt K ≤ s) (hsK : s ≤ dt (K + 1))
    (hs1 : (s : ℝ) < 1) (hv0 : v 0 = fun _ => vr) (hX0 : X 0 = 1)
    (hlive : ∀ u ≤ s, ((∀ x, 0 < v u x) ∧ (∀ x y, 0 ≤ X u x y) ∧
      WardPair S (1 - u) 0 (fun x => (v u x : ℂ)) (cplx (X u))) ∧
      IsUnit (1 + ((1 - u : ℝ) : ℂ) • (cplx (X u) * (1 - cplx S))) ∧
      relError S (1 - u) (transformT 𝒬 (1 - u) 0 (vr : ℂ) fun x => (v u x : ℂ)) (cplx (X u)) ≤ ENNReal.ofReal δ ∧
      matOpNorm (Matrix.diagonal (fun x => (v u x : ℂ) - (vr : ℂ)) * 𝒬) ≤ δ)
    (hcmp : ∀ j ≤ K, ∀ u, dt j ≤ u → u ≤ s → u ≤ dt (j + 1) →
      relNorm (energyForm S (1 - u) 0)
          (comparisonC (transformT 𝒬 (1 - u) 0 (vr : ℂ) fun x => (v u x : ℂ)) (transfer S (1 - u) (cplx (X u))) -
            comparisonC (transformT 𝒬 (1 - u) 0 (vr : ℂ) fun x => (v (dt j) x : ℂ))
              (transfer S (1 - u) (continuation S (u - dt j) (cplx (X (dt j)))))) ≤ ENNReal.ofReal ε ∧
      matOpNorm (Matrix.diagonal (fun x => (v u x : ℂ) - (v (dt j) x : ℂ)) * 𝒬) ≤ ε) :
    relError S (1 - s) (transformT 𝒬 (1 - s) 0 (vr : ℂ) fun x => (v s x : ℂ)) (cplx (X s)) ≤
      ENNReal.ofReal (C * ((K + 1) * (ε + ε / κ))) := by
  have hTs := chainTime_le (K := K) hdt hKs
  have hT0 : chainTime dt K s 0 = 0 := chainTime_zero hdt0
  have h := real_run hRC hE hC0 hκ hvr hδ0 hδ1 hε hc₀ (K + 1) (fun j => (chainTime dt K s j : ℝ))
    (fun j => v (chainTime dt K s j)) (fun j => X (chainTime dt K s j)) (by simp [hT0]) (chainTime_mono hdt hKs) (fun j _ => NNReal.coe_nonneg _)
    (fun j _ => lt_of_le_of_lt (NNReal.coe_le_coe.2 (hTs j)) hs1) (fun j _ => (hlive _ (hTs j)).1)
    (by simp only [hT0]; exact hv0) (by simp only [hT0]; exact hX0) (fun j _ => (hlive _ (hTs j)).2)
    (fun j hj1 hjk => by
      obtain ⟨e, h1, h2⟩ := chainTime_step hdt hKs hsK hj1 hjk
      simp only [e]
      exact hcmp (j - 1) (by omega) _ h1 (hTs j) h2)
  simp only [chainTime_last, Nat.cast_succ] at h
  exact h

end QD.M6DistanceClaim
