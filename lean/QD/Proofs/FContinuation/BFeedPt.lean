module

public import QD.Proofs.FContinuation.BFeedDet
public import QD.Proofs.FContinuation.BFeedData
public import QD.Proofs.FContinuation.BErrUnionShape
public import QD.Lib.PairBounds

/-!
# Proposition 11.5, part (b): the estimates at a mesh point on one path

`FeedGood` collects what the estimates at the mesh point `s'` take besides
Steps 1–2 on one path: clause (a) (the diagonal blocks of `G(s₂) - G(s₁)` at most `d`, for both parameters) and, at a real
parameter, the two transfer inverses of the continued data and `τ'𝒴₂` of norm at most `K_F` (`M7aInversesClaim` (d)). With
the
changes `D` of the continued data and the relative norms of Step 2 written on the data of the statement, `meshEst_of_feed`
gives `meshEst` with the error `feedErr` (`Δ` of `bErr` is the gap also at a real parameter, `gap_eq`; `mscLowF = conj mscF`;
at a real parameter `v_*` is `vStarPair (m(E)) (conj m(E))`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate

namespace QD.FContinuation

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **What the estimates at the mesh point take besides Steps 1–2**, on one path: clause (a) with the bound `d` for both
parameters and, at a real parameter, the transfer inverses of the continued data `𝒴ᵢ = 𝒴(s' - sᵢ)X⁺_{sᵢ}` and `τ'𝒴₂` of norm
at most `K_F` (`τ' = 1 - s'`). -/
def FeedGood (S : Matrix Λ Λ ℝ) (η : ℝ) (z₁ z₂ : ℂ) (G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (s₁ s₂ s' : ℝ≥0) (d KF : ℝ) : Prop :=
  (∀ x, matOpNorm (block (G z₁ s₂ - G z₁ s₁) x x) ≤ d) ∧ (∀ x, matOpNorm (block (G z₂ s₂ - G z₂ s₁) x x) ≤ d) ∧
  (η = 0 →
    IsUnit (1 + ((1 - (s' : ℝ) : ℝ) : ℂ) •
      (continuation S ((s' : ℝ) - s₂) (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ) * (1 - cplx S))) ∧
    IsUnit (1 + ((1 - (s' : ℝ) : ℝ) : ℂ) •
      (continuation S ((s' : ℝ) - s₁) (twoRes (G z₁ s₁) (G z₂ s₁)ᴴ) * (1 - cplx S))) ∧
    ‖(1 + ((1 - (s' : ℝ) : ℝ) : ℂ) •
      (continuation S ((s' : ℝ) - s₂) (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ) * (1 - cplx S)))⁻¹‖ ≤ KF ∧
    ‖(1 + ((1 - (s' : ℝ) : ℝ) : ℂ) •
      (continuation S ((s' : ℝ) - s₁) (twoRes (G z₁ s₁) (G z₂ s₁)ᴴ) * (1 - cplx S)))⁻¹‖ ≤ KF ∧
    ‖((1 - (s' : ℝ) : ℝ) : ℂ) • continuation S ((s' : ℝ) - s₂) (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ)‖ ≤ KF)

/-- **The estimates at the mesh point on one path** from the changes `D` of the continued data, the relative norms of Step 2
and `FeedGood`. -/
lemma meshEst_of_feed {c : Cond} (𝒢 : Finpartition Λ) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {η E₁ E₂ : ℝ} (hη : 0 ≤ η) (hE : η = 0 → E₁ = E₂)
    {G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℂ → ℝ≥0 → Λ → ℂ} {s₁ s₂ s' : ℝ≥0}
    (hs'1 : (s' : ℝ) ≤ 1) (hs'η : η = 0 → (s' : ℝ) < 1)
    (e₁₁ : ∀ x, g ⟨E₁, η⟩ s₁ x = siteTrace (G ⟨E₁, η⟩ s₁) x) (e₂₁ : ∀ x, g ⟨E₂, η⟩ s₁ x = siteTrace (G ⟨E₂, η⟩ s₁) x)
    (e₁₂ : ∀ x, g ⟨E₁, η⟩ s₂ x = siteTrace (G ⟨E₁, η⟩ s₂) x) (e₂₂ : ∀ x, g ⟨E₂, η⟩ s₂ x = siteTrace (G ⟨E₂, η⟩ s₂) x)
    {D d St₁ St₂ KF : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hSt₁ : 0 ≤ St₁) (hSt₂ : 0 ≤ St₂) (hKF : 1 ≤ KF)
    (hY : ‖continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) (twoRes (G ⟨E₁, η⟩ s₂) (G ⟨E₂, η⟩ s₂)ᴴ) -
      continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) (twoRes (G ⟨E₁, η⟩ s₁) (G ⟨E₂, η⟩ s₁)ᴴ)‖ ≤ D)
    (hZ : ‖continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) (twoRes (G ⟨E₁, η⟩ s₂) (G ⟨E₂, η⟩ s₂)) -
      continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) (twoRes (G ⟨E₁, η⟩ s₁) (G ⟨E₂, η⟩ s₁))‖ ≤ D)
    (hcirc : relNorm (energyForm (walkMatrix c Λ) (1 - (s' : ℝ)) ‖specGap ⟨E₁, η⟩ (conj ⟨E₂, η⟩)‖)
      (circDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) (specGap ⟨E₁, η⟩ (conj ⟨E₂, η⟩))
        (vStarPair (mscF ⟨E₁, η⟩) (conj (mscF ⟨E₂, η⟩)))
        (traceGap (g ⟨E₁, η⟩ s₂) fun x => conj (g ⟨E₂, η⟩ s₂ x))
        (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) (twoRes (G ⟨E₁, η⟩ s₂) (G ⟨E₂, η⟩ s₂)ᴴ))
        (traceGap (g ⟨E₁, η⟩ s₁) fun x => conj (g ⟨E₂, η⟩ s₁ x))
        (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) (twoRes (G ⟨E₁, η⟩ s₁) (G ⟨E₂, η⟩ s₁)ᴴ))) ≤
      ENNReal.ofReal St₁)
    (hcomp : η = 0 → relNorm (energyForm (walkMatrix c Λ) (1 - (s' : ℝ)) 0)
      (comparisonC (transformT (cellAverage 𝒢) (1 - (s' : ℝ)) 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁)))
          (traceGap (g ⟨E₁, η⟩ s₂) fun x => conj (g ⟨E₂, η⟩ s₂ x)))
        (transfer (walkMatrix c Λ) (1 - (s' : ℝ))
          (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) (twoRes (G ⟨E₁, η⟩ s₂) (G ⟨E₂, η⟩ s₂)ᴴ))) -
       comparisonC (transformT (cellAverage 𝒢) (1 - (s' : ℝ)) 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁)))
          (traceGap (g ⟨E₁, η⟩ s₁) fun x => conj (g ⟨E₂, η⟩ s₁ x)))
        (transfer (walkMatrix c Λ) (1 - (s' : ℝ))
          (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) (twoRes (G ⟨E₁, η⟩ s₁) (G ⟨E₂, η⟩ s₁)ᴴ)))) ≤
      ENNReal.ofReal St₂)
    (hgood : FeedGood (walkMatrix c Λ) η ⟨E₁, η⟩ ⟨E₂, η⟩ G s₁ s₂ s' d KF) :
    meshEst (walkMatrix c Λ) (cellAverage 𝒢) η ⟨E₁, η⟩ ⟨E₂, η⟩ G g s₁ s₂ s'
      (feedErr (1 - (s' : ℝ)) η ‖specGap ⟨E₁, η⟩ (conj ⟨E₂, η⟩)‖ ‖vStarPair (mscF ⟨E₁, η⟩) (mscLowF ⟨E₂, η⟩)‖
        D d St₁ St₂ KF) := by
  obtain ⟨B, -, -, hSn, -, -, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hgap : (if 0 < η then specGap (⟨E₁, η⟩ : ℂ) (conj ⟨E₂, η⟩) else 0) = specGap ⟨E₁, η⟩ (conj ⟨E₂, η⟩) :=
    gap_eq hη rfl fun h0 => by rw [hE h0]
  have hv := traceGap_sub_le_of_blocks hM e₁₁ e₂₁ e₁₂ e₂₂ hgood.1 hgood.2.1
  have hτ : 0 ≤ 1 - (s' : ℝ) := by linarith
  have hτη : η = 0 → 0 < 1 - (s' : ℝ) := fun h0 => by linarith [hs'η h0]
  unfold meshEst
  rw [hgap, mscLowF_eq hη]
  refine feedErr_bounds hSn (PairBounds.norm_cellAverage_le 𝒢) hτ hτη hη hD hd hSt₁ hSt₂ hKF hY hZ hv hcirc
    (fun h0 => ?_) hgood.2.2
  subst h0
  obtain rfl := hE rfl
  rw [mscF_zero]
  exact hcomp rfl

end QD.FContinuation
