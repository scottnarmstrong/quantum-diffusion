module

public import QD.Proofs.M8Distances.LeftGood

/-!
# Lemma 13.8, the strict-bounds step: an interval's block change at the left limit of its end (proof of Lemma 13.8)

Step 3 bounds the block change `G_t - G_{c}` for `t ∈ [c, c')` at the right values of the path (`IntervalConcl`). The chain of the strict-bounds step
needs it at the left limit `c'⁻`: just before `c'` no correction time occurs, so the right values are the left values
(`QD.Lib.M8DistShared.eventually_not_isCorrectionTime_nhdsLT`), which converge to the left limit (`QD.Lib.M8DistShared.tendsto_comparisonPath_nhdsLT`); the upper solutions and
resolvents converge (`tendsto_upper_left`) and the block bound is closed (`block_le_of_tendsto`): `block_interval_left`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **An interval's block change at the left limit of its end.** If just before `c'` every right value has an upper solution whose
resolvent differs from `G'` by blocks `≤ B`, then so does the upper solution of the left value at `c'`. -/
theorem block_interval_left (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {z : ℂ} (hz : 0 < z.im) (hL : 1 ≤ ℓin) (hHc : Continuous Hhat) (hHh : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {B : ℝ}
    (hev : ∀ᶠ u in 𝓝[<] t, ∃ g : Λ → ℂ, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g ∧
      ∀ a b : Λ, matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g - G')
        a b) ≤ B)
    {g : Λ → ℂ} (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g) (a b : Λ) :
    matOpNorm (block (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g - G') a b) ≤ B := by
  classical
  set Q : ℝ → (Λ → ℂ) → Prop := fun u g' =>
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g' ∧
      ∀ a b : Λ, matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g' - G')
        a b) ≤ B with hQ
  let gf : ℝ → Λ → ℂ := fun u => if h : ∃ g', Q u g' then Classical.choose h else 0
  have hgf : ∀ u, (∃ g', Q u g') → Q u (gf u) := fun u h => by
    simp only [gf, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hherm := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL hHh hY
  have hev' : ∀ᶠ u in 𝓝[<] t, (M8.comparisonPath ℓ ℓin Hhat Ytilde u).IsHermitian ∧
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z (gf u) := by
    filter_upwards [hev, QD.Lib.M8DistShared.eventually_not_isCorrectionTime_nhdsLT (ℓ := ℓ) hL t] with u hu hn
    have h := (hgf u hu).1
    rw [QD.Lib.M8Path.comparisonPath_of_not hL hn] at h ⊢
    exact ⟨hherm u, h⟩
  obtain ⟨-, h2⟩ := tendsto_upper_left hM hc hdeg (QD.Lib.M8DistShared.tendsto_comparisonPath_nhdsLT hL hHc t) hz hev' (hherm t) ht0 ht1 hg
  exact block_le_of_tendsto h2 (hev.mono fun u hu => (hgf u hu).2) a b

end QD.M8Distances
