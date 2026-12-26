module

public import QD.Defs.M9.Event
public import QD.Lib.RealFactors
public import QD.Lib.GridBoxCells

/-!
# The strict selection estimate from regularity at the preceding level

proof of Lemma 14.16: "Choose `V` by Lemma 14.6 with `u = Θ_sel`; the required probability `> 1/4`
holds since the estimates at `s_{J_-}` hold with probability `1 - O(n^{-D₀})` by `IH(j)`." On the event that the input at
`s_{J_-}` is regular at level `j - 1` and that (14.16) of Lemma 14.12 holds, the strict estimate of the selection
lemma holds at `E` with the thresholds `R = J_-^{ν₀/2}`, `μ = 𝖺_{j-1}`, `σ = M^{-0.43}`, `ρ = 𝖾_{j-1}`, `δ = 1/5`,
`κ = J^{-γ₂}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M9Corrected

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma isBoxWithSidesAtLeast_mono {L L' : ℝ} {Q : Finset (Fin 3 → ℤ)} (h : IsBoxWithSidesAtLeast L Q) (hL : L' ≤ L) :
    IsBoxWithSidesAtLeast L' Q := by
  obtain ⟨lo, hi, hlh, hQ, hs⟩ := h
  exact ⟨lo, hi, hlh, hQ, fun i => hL.trans (hs i)⟩

/-- **The strict estimate at `E`.** -/
lemma strict {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {𝒢 : Finpartition Λ}
    {Cpr ν₀ Cemp q₀ γ₃ CG Jm Jp E A a e κ γ₂ : ℝ} (hA : A < 2) (hE : |E| ≤ A) (ha : 0 ≤ a)
    (ha2 : a / (√(4 - A ^ 2) / 2) < 1) (hell : 0 < ellOf Jm) (hellJ : (ellOf Jm : ℝ) ≤ Jm)
    (h𝒢 : IsGridOfLevel (ellOf Jm) Λ 𝒢) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hreg : Regular (walkMatrix c Λ) Cpr ν₀ Cemp q₀ γ₃ CG Jm E 𝒢 a e H)
    (hsm : ∀ g : Λ → ℂ, IsPositiveBranch H (walkMatrix c Λ) (timeOf Jm) E g →
      let G := shiftedResolvent H (walkMatrix c Λ) (timeOf Jm) (E : ℂ) g
      let F := continuedTransfer (walkMatrix c Λ) Jm Jp (twoRes G Gᴴ)
      IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) • (twoRes G Gᴴ * cplx (walkMatrix c Λ))) ∧
      matOpNorm (F - Fᵀ) ≤ Jp ^ (-γ₂))
    (hκ : Jp ^ (-γ₂) ≤ κ) :
    let S := walkMatrix c Λ
    let s := timeOf Jm
    let τ := tauOf Jm
    H.IsHermitian ∧ IsRangeOne H ∧
    ∃ g : Λ → ℂ, IsPositiveBranch H S s E g ∧
      CrudeBoundsCore Cpr q₀ Jm (Jm ^ (ν₀ / 2)) H (shiftedResolvent H S s (E : ℂ) g) ∧
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast Jm Q → ExcessesAtMost Cemp a Q (shiftedResolvent H S s (E : ℂ) g) g) ∧
      distSame τ 0 (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g))
        (walkKernel S s (mscBoundary E) (mscBoundary E)) ≤ (M : ℝ) ^ (-Numbers.sameSignExp) ∧
      IsUnit (1 + ((τ : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ *
        (1 - cplx S))) ∧
      relError S τ (realT (cellAverage 𝒢) s E g)
        (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal e ∧
      (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a) ∧
      (∀ i, displacementError τ 0 i (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ)
        (walkKernel S s (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 5) ∧
      RegularG2 S Cemp Jm E a H g ∧
      IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) •
        (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ * cplx S)) ∧
      matOpNorm (continuedTransfer S Jm Jp (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ) -
        (continuedTransfer S Jm Jp
          (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ))ᵀ) ≤ κ := by
  dsimp only
  obtain ⟨hH, hR, g, hbr, ⟨hcr, hss, hdisp⟩, hG2, hunit, hrel, -⟩ := hreg
  obtain ⟨hsu, hsk⟩ := hsm g hbr
  have hcells : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a := fun Q hQ =>
    (hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hell h𝒢 hQ)).1
  have hs1 : timeOf Jm < 1 := hbr.1
  have hT := QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1 hE hA ha hcells
  have hT1 : ‖realT (cellAverage 𝒢) (timeOf Jm) E g - 1‖ < 1 := hT.trans_lt ha2
  refine ⟨hH, hR, g, hbr, hcr, fun Q hQ hQb => (hG2 Q hQ (isBoxWithSidesAtLeast_mono hQb hellJ)).2, ?_, hunit, ?_,
    hcells, hdisp, hG2, hsu, hsk.trans hκ⟩
  · rw [distSame, add_zero, tauOf]
    exact hss
  · rw [QD.Lib.RealFactors.relNorm_real_eq_relError hc hdeg 𝒢 hs1 hT1] at hrel
    rw [tauOf, ← sub_sub_cancel 1 (Jm ^ (-2 : ℝ))]
    exact hrel

end QD.M9Corrected
