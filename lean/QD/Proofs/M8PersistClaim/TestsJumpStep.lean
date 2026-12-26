module

public import QD.Proofs.M8PersistClaim.TestsSetup
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Proofs.M8PersistClaim.Weighted

/-!
# One reached correction (§13.3)

`JumpChangeFrom` is the part of Lemma 13.7 used here: the change at `u = 1` of the shifted resolvent when the truncated
correction `truncAt` (the inserted matrix of the rule) is added to an unstopped left value, at the retained
orders. `stepBounds_reached`: at a correction whose right side is reached, the rule inserts `truncAt` of the drift integral
(Hermitian, of range one), and Lemma 13.7 with `jumpData_of` bounds the four jumps of (P3) by `32 ℓ_in^{-999}`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The truncated correction of the rule at the correction `t` (§13.3), from the resolvents `G` before `t`. -/
noncomputable def truncAt (ℓ ℓin : ℝ) (qstar : ℕ) (t : ℝ) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {N : ℕ}
    (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ)
    (Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  M8.truncatedCorrection ℓin (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t))
    (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qstar)
    (M8.fejerAverage (heightLength (1 - t) 0) (M8.weightFull (M8.jFin ℓ ℓin) (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t))
      ℓin (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qstar) (fun j => heightLength (1 - t) (M8.eta ℓ j)) G))
    B assign xQ Y'

/-- The change part of Lemma 13.7 at `u = 1`, for the initial data `H₀`, `g₀`. -/
def JumpChangeFrom (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar : ℕ) (c₁ C₁ : ℝ)
    (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) : Prop :=
  ∀ t : ℝ, M8.IsCorrectionTime ℓ ℓin t → M8.startTime ℓin ≤ t → t ≤ M8.finTime ℓ →
  ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
    M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ t H (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t)) →
  ∀ (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gs : ℕ → Λ → ℂ),
    (∀ j, j ≤ M8.jFin ℓ ℓin → IsUpperSolution H S t (M8.param E ℓ j) (gs j) ∧
      G j = shiftedResolvent H S t (M8.param E ℓ j) (gs j)) →
  ∀ Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y'.IsHermitian → IsRangeOne Y' →
  ∀ (N : ℕ) (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ),
    M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - t) 0) B assign xQ →
  ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ gu : Λ → ℂ,
    IsUpperSolution (H + ((1 : ℝ) : ℂ) • truncAt ℓ ℓin qstar t G B assign xQ Y') S t (M8.param E ℓ j) gu →
    ∀ k ∈ M8.ordersUpTo (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t) - 3),
      let Z := orbDisplaceNorm (M3.jumpDenominators ℓin (heightLength (1 - t) 0) qstar) k
        (shiftedResolvent (H + ((1 : ℝ) : ℂ) • truncAt ℓ ℓin qstar t G B assign xQ Y') S t (M8.param E ℓ j) gu - G j)
      matOpNorm Z ≤ ℓin ^ (-1000 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) ^ 2 ∧
        (∀ x y : Λ, matOpNorm (siteProj M x * Z * siteProj M y) ≤ ℓin ^ (-1000 : ℝ)) ∧
        ∀ x : Λ, matOpNorm (siteProj M x * Z) + matOpNorm (Z * siteProj M x) ≤
          ℓin ^ (-1000 : ℝ) * heightLength (1 - t) (M8.eta ℓ j)

/-- **One reached correction**: the four jumps of (P3) are at most `32 ℓ_in^{-999}`. -/
theorem stepBounds_reached {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin c₁ C₁ K : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {Hh Hd Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} (hL : 1 ≤ ℓin) (hq : 1 ≤ qpol)
    (hrule : M8.IsCorrectionRule (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hh Hd Y g₀)
    (hHd : ∀ u, (Hd u).IsHermitian ∧ IsRangeOne (Hd u)) (hHh : ∀ u, (Hh u).IsHermitian)
    (hYH : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Y s).IsHermitian)
    (hJ : JumpChangeFrom (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar c₁ C₁ (Hh (M8.startTime ℓin)) g₀)
    {t : ℝ} (ht : M8.IsCorrectionTime ℓ ℓin t) (hst : M8.startTime ℓin ≤ t) (htF : t ≤ M8.finTime ℓ) (ht0 : 0 ≤ t)
    (ht1 : t < 1)
    (hRR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ t)
    {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) (hη : 0 ≤ M8.eta ℓ j)
    (hgu : IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Y t) (walkMatrix c Λ) t (M8.param E ℓ j)
      (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t (M8.param E ℓ j) (M8.comparisonPath ℓ ℓin Hh Y t)))
    (hK0 : 0 ≤ K) (hKL : K ≤ ℓin) (hw0 : ∀ x, 0 ≤ M4.weightField (walkMatrix c Λ) (g₀ j) x)
    (hwK : ∀ x, M4.weightField (walkMatrix c Λ) (g₀ j) x ≤ K)
    (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → ℓin⁻¹ ≤ M4.testU (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) x₀ ψ)
    (hrank : ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ)) :
    StepBounds (walkMatrix c Λ) (g₀ j)
      (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
      ℓin (M8.param E ℓ j).im t qpol qstar (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t) - 3)
      (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Y t) (walkMatrix c Λ) t (M8.param E ℓ j)
        (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t (M8.param E ℓ j) (M8.comparisonPathLeft ℓ ℓin Hh Y t)))
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Y t) (walkMatrix c Λ) t (M8.param E ℓ j)
        (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t (M8.param E ℓ j) (M8.comparisonPath ℓ ℓin Hh Y t)))
      (32 * ℓin ^ (-999 : ℝ)) := by
  set S := walkMatrix c Λ
  set Hl := M8.comparisonPathLeft ℓ ℓin Hh Y t with hHl_def
  obtain ⟨hex, -⟩ := hrule t ht
  obtain ⟨G, N, B, assign, xQ, hG, hboxes, hYt⟩ := hex hRR
  have hHl : Hl.IsHermitian := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL hHh hYH t
  have hGgs : ∀ i, i ≤ M8.jFin ℓ ℓin → IsUpperSolution Hl S t (M8.param E ℓ i)
      (QD.Lib.BranchSel.branchSel S t (M8.param E ℓ i) Hl) ∧
      G i = shiftedResolvent Hl S t (M8.param E ℓ i) (QD.Lib.BranchSel.branchSel S t (M8.param E ℓ i) Hl) := by
    intro i hi
    obtain ⟨g, hg, hGi⟩ := hG i hi
    rw [branchSel_of_upper hc hdeg hM hHl ht0 ht1.le hg]
    exact ⟨hg, hGi⟩
  have hpath : M8.comparisonPath ℓ ℓin Hh Y t =
      Hl + ((1 : ℝ) : ℂ) • truncAt ℓ ℓin qstar t G B assign xQ (M8.driftIncrement Hd (M8.prevCorrectionTime ℓ ℓin t) t) := by
    rw [Complex.ofReal_one, one_smul, QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL ht, hYt]
    rfl
  have hgu' := hgu
  rw [hpath] at hgu'
  have hsite := hJ t ht hst htF Hl hHl hRR.2 G (fun i => QD.Lib.BranchSel.branchSel S t (M8.param E ℓ i) Hl) hGgs _
    (QD.Lib.M8Path.isHermitian_driftIncrement (fun u => (hHd u).1) _ _)
    (QD.Lib.M8Path.isRangeOne_driftIncrement (fun u => (hHd u).2) _ _) N B assign xQ hboxes j hj _ hgu'
  obtain ⟨g', hg', -, -, -, -, htest, -, -⟩ := hRR.2 j hj
  rw [← branchSel_of_upper hc hdeg hM hHl ht0 ht1.le hg'] at htest
  rw [← hpath, (hGgs j hj).2] at hsite
  have hh : 0 < heightLength (1 - t) (M8.param E ℓ j).im := by
    rw [param_im]
    exact QD.Lib.BranchRegularity.heightLength_pos (by linarith)
  refine (jumpData_of hL hq hh htest (fun k hk => ?_) hK0 hKL hw0 hwK hU hrank).stepBounds
  rw [param_im]
  exact hsite k hk

end QD.M8PersistClaim
