module

public import QD.Proofs.M8PersistClaim.TestsJumpStep
public import QD.Proofs.M8PersistClaim.TestsInput
public import QD.Proofs.M8PersistClaim.TestsInit
public import QD.Lib.Walk
public import QD.Proofs.M8PersistClaim.TestsOk
public import QD.Lib.PersistShared2

/-!
# (P3) and the initial tests of Proposition 8.11 at every sample (§13.3, §13.5)

`persistP3_sample`: (P3) at one sample. Off `A` and at the corrections whose right side is not reached the correction is
zero (`stepBounds_of_eq`); at a reached correction `stepBounds_reached` applies. `tests_start`: the tests with factor `1/8` at
`s₀⁺` on `A`, from Lemma 13.4 (`θ = 1/16`, the hypothesis `hI`) and, when `s₀⁺` is reached, the jump at `s₀`
(`jumpTests_after`). `tests_start_all`: the same at every sample (off `A` the data are those of the fixed sample `ω'`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type}

/-- **(P3) at one sample.** -/
theorem persistP3_sample (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin c₁ C₁ K : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {A : Set Ω} {Hc Hd Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ} {ω' ω : Ω}
    (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hF1 : M8.finTime ℓ < 1) (hq : 1 ≤ qpol)
    (hrule : M8.IsCorrectionRule (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ (Hc ω) (Hd ω) (Y ω)
      (g₀ ω))
    (hHd : ∀ u, (Hd ω u).IsHermitian ∧ IsRangeOne (Hd ω u)) (hHc : ∀ u, (Hc ω u).IsHermitian)
    (hYH : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Y ω s).IsHermitian) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    (hη : 0 < M8.eta ℓ j)
    (hJ : ω ∈ A → (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hc ω (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
      (M8.param E ℓ i) (g₀ ω i)) →
      JumpChangeFrom (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar c₁ C₁ (Hc ω (M8.startTime ℓin)) (g₀ ω))
    (hKU : ω ∈ A → (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hc ω (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ i) (g₀ ω i)) →
      (∀ x, M4.weightField (walkMatrix c Λ) (g₀ ω j) x ≤ K) ∧ ∀ x₀ ψ, M3.IsUnitVec ψ →
        ℓin⁻¹ ≤ M4.testU (shiftedResolvent (Hc ω (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
          (M8.param E ℓ j) (g₀ ω j)) x₀ ψ)
    (hK0 : 0 ≤ K) (hKL : K ≤ ℓin)
    (hrank : ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ)) {T C : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ M8.startTime ℓin < u) (hCT : C ⊆ T)
    (hcard : (C.card : ℝ) * (32 * ℓin ^ (-999 : ℝ)) ≤ 1 / 8) :
    M4.PersistP3 (walkMatrix c Λ)
      (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j)
        (initInput A (M8.startTime ℓin) Hc ω' ω))
      (shiftedResolvent (initInput A (M8.startTime ℓin) Hc ω' ω) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j)
        (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j)
          (initInput A (M8.startTime ℓin) Hc ω' ω)))
      ℓin (M8.param E ℓ j).im qpol qstar (qmaxP qstar T) C
      (fun t => shiftedResolvent (preInput A ℓ ℓin (M8.startTime ℓin) Hc Y ω' t ω) (walkMatrix c Λ) t (M8.param E ℓ j)
        (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t (M8.param E ℓ j)
          (preInput A ℓ ℓin (M8.startTime ℓin) Hc Y ω' t ω)))
      (fun t => shiftedResolvent (inputPath A ℓ ℓin (M8.startTime ℓin) Hc Y ω' t ω) (walkMatrix c Λ) t (M8.param E ℓ j)
        (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t (M8.param E ℓ j)
          (inputPath A ℓ ℓin (M8.startTime ℓin) Hc Y ω' t ω))) := by
  have hε : (0 : ℝ) ≤ 32 * ℓin ^ (-999 : ℝ) := by positivity
  have hcge : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  refine persistP3_of_steps hε hcard fun t htC => ?_
  obtain ⟨hct, hst⟩ := (hT t).1 (hCT htC)
  have hs0 := QD.Lib.M8Stretch.startTime_nonneg hL
  have ht0 : 0 ≤ (t : ℝ) := t.2
  have htF : (t : ℝ) ≤ M8.finTime ℓ := QD.Lib.M8GoodSet.le_finTime (by linarith) hLℓ hct
  by_cases hA : ω ∈ A
  · rw [preInput_of_mem hA, inputPath_of_mem hA, initInput_of_mem hA]
    by_cases hRR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (Hc ω) (Y ω) (g₀ ω) t
    · have hup := hRR.1.2.1
      rw [branchSel_of_upper hcge hdeg hM (hHc _) hs0 (by linarith [hst, htF]) (hup j hj),
        qmaxP_of_corr hL hT qstar hst.le hct]
      obtain ⟨hwK, hU⟩ := hKU hA hup
      exact stepBounds_reached hcge hdeg hM hL hq hrule hHd hHc hYH (hJ hA hup) hct hst.le htF ht0 (by linarith)
        hRR hj hη.le (upper_branchSel hstab hc0 hc1 hbox hc hdeg hM
          (QD.Lib.M8Stretch.isHermitian_comparisonPath hL hHc hYH t) ht0 (by linarith)
          (by rw [param_im]; exact hη))
        hK0 hKL (weightField_nonneg hcge hdeg fun y => ((hup j hj).2.2 y)) hwK hU hrank
    · refine stepBounds_of_eq hε ?_
      rw [QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL hct, (hrule t hct).2 hRR, add_zero]
  · refine stepBounds_of_eq hε ?_
    rw [preInput_of_not_mem hA]

/-- **The tests with factor `1/8` at `s₀⁺`** on the initialized event. -/
theorem tests_start (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin c₁ C₁ K : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {Hh Hd Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hL : 256 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hq : 1 ≤ qpol)
    (hrule : M8.IsCorrectionRule (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hh Hd Y g₀)
    (hHd : ∀ u, (Hd u).IsHermitian ∧ IsRangeOne (Hd u)) (hHh : ∀ u, (Hh u).IsHermitian)
    (hYH : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Y s).IsHermitian) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    (hη : 0 < M8.eta ℓ j)
    (hI : ∀ g : ℕ → Λ → ℂ, (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ i) (g i)) →
      M4.JumpTests (1 / 16) (walkMatrix c Λ) (g j)
        (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g j))
        (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g j))
        ℓin (M8.eta ℓ j) (M8.startTime ℓin) qpol qstar (M8.qMax qstar (M8.correctionsFrom ℓ ℓin (M8.startTime ℓin))))
    (hJ : (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
      (M8.param E ℓ i) (g₀ i)) →
      JumpChangeFrom (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar c₁ C₁ (Hh (M8.startTime ℓin)) g₀)
    (hKU : (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ i) (g₀ i)) →
      (∀ x, M4.weightField (walkMatrix c Λ) (g₀ j) x ≤ K) ∧ ∀ x₀ ψ, M3.IsUnitVec ψ →
        ℓin⁻¹ ≤ M4.testU (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
          (M8.param E ℓ j) (g₀ j)) x₀ ψ)
    (hK0 : 0 ≤ K) (hKL : K ≤ ℓin)
    (hrank : ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ)) :
    M4.JumpTests (1 / 8) (walkMatrix c Λ)
      (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (Hh (M8.startTime ℓin)))
      (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j)
        (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (Hh (M8.startTime ℓin))))
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Y (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
        (M8.param E ℓ j) (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j)
          (M8.comparisonPath ℓ ℓin Hh Y (M8.startTime ℓin))))
      ℓin (M8.param E ℓ j).im (M8.startTime ℓin) qpol qstar
      (M8.qMax qstar (M8.correctionsFrom ℓ ℓin (M8.startTime ℓin)) - 3) := by
  have hL1 : 1 ≤ ℓin := by linarith
  have hcge : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hs0 := QD.Lib.M8Stretch.startTime_nonneg hL1
  have hs1 : M8.startTime ℓin < 1 := by
    have : 0 < ℓin ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [M8.startTime]; linarith
  have hc₀ : M8.IsCorrectionTime ℓ ℓin (M8.startTime ℓin) := Or.inl rfl
  have hηi : 0 < (M8.param E ℓ j).im := by rw [param_im]; exact hη
  have hupb : ∀ i, IsUpperSolution (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ i)
      (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ i) (Hh (M8.startTime ℓin))) :=
    fun i => upper_branchSel hstab hc0 hc1 hbox hc hdeg hM (hHh _) hs0 hs1.le
      (by rw [param_im]; exact QD.Lib.PersistShared2.eta_pos (by linarith) i)
  have hUpos := fun x₀ ψ (hψ : M3.IsUnitVec ψ) => testU_pos (hHh (M8.startTime ℓin))
    (QD.Lib.Walk.walkMatrix_nonneg hcge hdeg) hs1.le (hupb j) x₀ hψ
  have hh : 0 < heightLength (1 - M8.startTime ℓin) (M8.param E ℓ j).im :=
    QD.Lib.BranchRegularity.heightLength_pos (by linarith)
  have hL0 : (0 : ℝ) < ℓin := by linarith
  by_cases hRR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ (M8.startTime ℓin)
  · have hup := hRR.1.2.1
    have hpre := hI g₀ hup
    rw [← param_im] at hpre
    rw [branchSel_of_upper hcge hdeg hM (hHh _) hs0 hs1.le (hup j hj)]
    rw [branchSel_of_upper hcge hdeg hM (hHh _) hs0 hs1.le (hup j hj)] at hUpos
    obtain ⟨hwK, hU⟩ := hKU hup
    have hstep := stepBounds_reached hcge hdeg hM hL1 hq hrule hHd hHh hYH (hJ hup) hc₀ le_rfl
      (QD.Lib.M8GoodSet.le_finTime (by linarith) hLℓ hc₀) hs0 hs1 hRR hj hη.le (upper_branchSel hstab hc0 hc1 hbox hc hdeg hM
        (QD.Lib.M8Stretch.isHermitian_comparisonPath hL1 hHh hYH _) hs0 hs1.le hηi)
      hK0 hKL (weightField_nonneg hcge hdeg fun y => ((hup j hj).2.2 y)) hwK hU hrank
    rw [QD.Lib.M8Path.comparisonPathLeft_startTime hL1 hLℓ,
      branchSel_of_upper hcge hdeg hM (hHh _) hs0 hs1.le (hup j hj)] at hstep
    have hε : 32 * ℓin ^ (-999 : ℝ) ≤ 1 / 1000 := by
      have h := card_mul_eps_le hL le_rfl
      have h2 : (1 : ℝ) ≤ ℓin := hL1
      nlinarith [Real.rpow_nonneg hL0.le (-999 : ℝ)]
    exact jumpTests_after hL0 hh hUpos (by norm_num) le_rfl hε hpre hstep
  · have e : M8.comparisonPath ℓ ℓin Hh Y (M8.startTime ℓin) = Hh (M8.startTime ℓin) := by
      rw [QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL1 hc₀, (hrule _ hc₀).2 hRR, add_zero,
        QD.Lib.M8Path.comparisonPathLeft_startTime hL1 hLℓ]
    have hpre := hI _ fun i _ => hupb i
    rw [← param_im] at hpre
    rw [e]
    exact jumpTests_after hL0 hh hUpos (by norm_num) le_rfl (by norm_num) hpre (stepBounds_self le_rfl)

end QD.M8PersistClaim
