module

public import QD.Proofs.M8Distances.IntervalLeft

/-!
# Lemma 13.8, Step 4: a displacement bound at the left limit of a correction time (proof of Lemma 13.8)

"At the end of a full doubling of `h̃` still in this range … the bound is less than `1/4` even after the correction." The damping
claim bounds the displacement errors at the right values `t' ∈ (c'', c)` just before a correction time `c` (by `1/5` near the end
of a full doubling, `damp_doubling`); the bound passes to the left limit `c⁻` exactly as the block bound does
(`block_interval_left`): the right values just before `c` are left values, they converge, so do the upper solutions and resolvents
(`tendsto_upper_left`), and the displacement error is closed (`displacementError_le_of_tendsto`): `disp_interval_left`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **A displacement bound at the left limit.** If just before `t < 1` every right value has an upper solution whose displacement
error in direction `i` is `≤ B`, then so does the upper solution of the left value at `t`. -/
theorem disp_interval_left (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {z : ℂ} (hz : 0 < z.im) (hL : 1 ≤ ℓin) (hHc : Continuous Hhat) (hHh : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (i : Fin 3) {B : ℝ}
    (hev : ∀ᶠ u in 𝓝[<] t, ∃ g : Λ → ℂ, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g ∧
      displacementError (1 - u) z.im i
        (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g)
          (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g)ᴴ)
        (walkKernel (walkMatrix c Λ) u (scStieltjes z) (scStieltjes (conj z))) ≤ B)
    {g : Λ → ℂ} (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g) :
    displacementError (1 - t) z.im i
      (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)
        (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)ᴴ)
      (walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes (conj z))) ≤ B := by
  classical
  set Q : ℝ → (Λ → ℂ) → Prop := fun u g' =>
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g' ∧
      displacementError (1 - u) z.im i
        (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g')
          (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g')ᴴ)
        (walkKernel (walkMatrix c Λ) u (scStieltjes z) (scStieltjes (conj z))) ≤ B with hQ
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
  obtain ⟨-, h2⟩ := tendsto_upper_left hM hc hdeg (QD.Lib.M8DistShared.tendsto_comparisonPath_nhdsLT hL hHc t) hz hev' (hherm t) ht0 ht1.le hg
  have htt : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact displacementError_le_of_tendsto (by linarith) htt ((QD.Lib.BranchRegularity.continuous_twoRes_adj.tendsto _).comp h2)
    ((continuousAt_kernels hc hdeg hz ht0 ht1.le).2.tendsto.comp htt) i (hev.mono fun u hu => (hgf u hu).2)

end QD.M8Distances
