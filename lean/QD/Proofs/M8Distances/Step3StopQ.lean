module

public import QD.Proofs.M8Distances.Step3Apply
public import QD.Proofs.M8Distances.Step3Band
public import QD.Proofs.M8Distances.LeftGood
public import QD.Lib.M8GoodSet.Set
public import QD.Lib.M8GoodSet.Clauses
public import QD.Lib.BulkHalf
public import QD.Lib.BranchRegularity.Closed
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Lib.BranchRegularity.RightClosed

/-!
# Lemma 13.8, Step 3: the closed condition of the stop for Step 3 (§13.2)

The stop of Step 3 is the exit time from the closed good set `QD.Lib.M8GoodSet.goodSet … Q` of
`QD.Lib.M8Stretch.exists_stretchStop` (the upper solution with the bounds of the evolution at `ε₂`) with the condition
`Q = stopQ`: `u ≤ 1`, the fourth-power test with jumps `∑ₓ pₓ² ≤ 𝗐 = L^{-0.08}h²` in both orientations (the fourth-power part of
the non-strict tests `M4.OrbitalTestsAt 1` with no tested pair and no box), and the distance from the walk of the conjugate
pair `≤ ε₂`, and the band clause `BandClause L q_* u G` of `Step3Band` ((13.19) for `G`, `G^*`).

* `qClosed_stopQ`: `stopQ` passes to limits (`QD.Lib.BranchRegularity.orbitalTestsAt_of_tendsto`,
  `distFromWalk_le_of_tendsto'`).
* `stopQ_of_clauses`: the clauses of the stop (strict, with `μ ≤ ε₂`, top order `q_max ≥ q_*`, `ℓ_in ≥ 1`) give `stopQ`
  at any upper solution (the hypothesis `hQ` of `QD.Lib.M8GoodSet.hF_goodSet`).
* `liveAt_of_goodSet`: at a state of the good set, the selected branch is the upper solution, `1 - (1 - u)X⁺⁺S` is invertible
  on the bulk (`ε₂ ≤ 1/4`, `QD.Lib.BulkHalf`), and the five hypotheses `LiveAt` of Proposition 7.1 hold (`υ = L^{-0.04}`),
  given the deterministic `log(n + M) ≤ R` and `L/2 ≤ h(u)`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

open QD.Lib.M8GoodSet QD.Lib.BranchRegularity QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The condition `Q` of the stop of Step 3**: `u ≤ 1`, the fourth-power test with jumps (non-strict, both orientations) and
the distance from the walk of the conjugate pair `≤ ε₂`, for the resolvent `G` of the state at `z = E' + iη`. -/
def stopQ (c : Cond) (𝒬 : Matrix Λ Λ ℂ) (E' η L : ℝ) (qs : ℕ) (ε₂ : ℝ) :
    ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
  fun u A _ g => u ≤ 1 ∧
    M4.OrbitalTestsAt 1 (walkMatrix c Λ) 0 0 (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) (heightLength (1 - u) η)
      0 0 (fun _ => M4.wJump L (heightLength (1 - u) η)) 1 ∅ ∅ ∧
    distFromWalk (walkMatrix c Λ) 𝒬 u ⟨E', η⟩ (conj ⟨E', η⟩) (scStieltjes ⟨E', η⟩) (scStieltjes (conj ⟨E', η⟩)) g
      (fun x => conj (g x)) (twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
    BandClause L qs u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)

/-- **`stopQ` is closed.** -/
theorem qClosed_stopQ {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒬 : Matrix Λ Λ ℂ)
    {E' η L ε₂ : ℝ} {qs : ℕ} (hη : 0 < η) (hE : |E'| < 2) :
    QClosed (Λ := Λ) (M := M) c E' η (stopQ c 𝒬 E' η L qs ε₂) := by
  intro uk Ak A₀k gk u A A₀ g hu _ _ hg hG hu0 hu1 hQ
  have hpos : 0 < 1 - u + η := by linarith
  have hh : Tendsto (fun k => heightLength (1 - uk k) η) atTop (𝓝 (heightLength (1 - u) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hu
  refine ⟨hu1, orbitalTestsAt_of_tendsto tendsto_const_nhds tendsto_const_nhds one_pos hG hh tendsto_const_nhds
    tendsto_const_nhds (fun _ _ _ => (hh.pow 2).const_mul _) (fun p hp => absurd hp (Set.notMem_empty p))
    fun k => (hQ k).2.1, ?_, bandClause_of_tendsto hu hG fun k => (hQ k).2.2.2⟩
  exact distFromWalk_le_of_tendsto' hc hdeg 𝒬 (z := ⟨E', η⟩) hη hE hu hg hG hu0 hu1
    (Eventually.of_forall fun k => ⟨(hQ k).1, (hQ k).2.2.1⟩)

variable {cstar : ℝ} {c : Cond} {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin μ : ℝ} {qpol qstar qmax : ℕ}

/-- **The clauses of the stop give `stopQ`** at every upper solution (the hypothesis `hQ` of `hF_goodSet`), for `μ ≤ ε₂`. -/
theorem stopQ_of_clauses (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    {E' η ε₂ : ℝ} (hz : M8.param E ℓ j = ⟨E', η⟩) (hμ : μ ≤ ε₂) (hq : qstar ≤ qmax) (hL : 1 ≤ ℓin) :
    ∀ (u : ℝ) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ), 0 ≤ u → u ≤ 1 → A.IsHermitian →
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar A₀ g₀ u A qmax →
      ∀ g, IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g → stopQ c 𝒬 E' η ℓin qstar ε₂ u A A₀ g := by
  intro u A A₀ g₀ hu0 hu1 hA hcl g hg
  obtain ⟨g', hg', hd, -, -, -, hT, -, -⟩ := hcl j hj
  rw [hz] at hg' hd hT
  obtain rfl : g' = g := branch_unique hstab hc0 hc1 hbox hc hdeg hM hA hu0 hu1 (Or.inl hg') (Or.inl hg)
  have hband : BandClause ℓin qstar u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g') := by
    refine bandClause_of_tests hL (bJump_le_one hL) fun _ G' hG' i => ?_
    have hp : (QD.M3.jumpDenominators ℓin (heightLength (1 - u) 0) qstar, Pi.single i qstar) ∈
        QD.M4.jumpTested ℓin (heightLength (1 - u) 0) qstar qmax :=
      ⟨rfl, (multiIndexAbs_single i qstar).ge, (multiIndexAbs_single i qstar).le.trans hq⟩
    exact ((hT G' hG').2 _ hp).1
  refine ⟨hu1, fun G' hG' => ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => absurd hp (Set.notMem_empty p)⟩,
    fun p hp => absurd hp (Set.notMem_empty p)⟩, hd.le.trans (ENNReal.ofReal_le_ofReal hμ), hband⟩
  unfold M4.FourthPowerTest
  rw [one_mul]
  exact ((hT G' hG').1 x₀ ψ hψ).1.le

/-- The fourth-power hypothesis of Proposition 7.1 from the non-strict fourth-power test (`υ = L^{-0.04}`).
-/
lemma fourthPowerHyp_of_test {S : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L h : ℝ} (hL : 0 < L)
    (hh : 0 ≤ h) (hT : M4.OrbitalTestsAt 1 S 0 0 G h 0 0 (fun _ => M4.wJump L h) 1 ∅ ∅) :
    QD.M3.FourthPowerHyp (L ^ (-(4 / 100 : ℝ))) h G := by
  intro G' hG' x₀ ψ hψ
  have h1 : ∑ x, QD.M3.columnWeight G' x₀ ψ x ^ 2 ≤ 1 * M4.wJump L h := ((hT G' hG').1 x₀ ψ hψ).1
  rw [one_mul] at h1
  calc √(∑ x, QD.M3.columnWeight G' x₀ ψ x ^ 2) ≤ √(M4.wJump L h) := Real.sqrt_le_sqrt h1
    _ = L ^ (-(4 / 100 : ℝ)) * h := by
        rw [M4.wJump, Real.sqrt_mul (Real.rpow_nonneg hL.le _), sqrt_rpow_eight hL, Real.sqrt_sq hh]

/-- **The live hypotheses at a state of the good set of Step 3.** With `g` the selected branch: `g` is the upper solution,
`1 - (1 - u)X⁺⁺S` is invertible (bulk: `|E'| ≤ A' < 2`, `ℓ_in ≥ 1024/(4 - A'²)`, `s₀ ≤ u`, `ε₂ ≤ 1/4`), and `LiveAt`. -/
theorem liveAt_of_goodSet (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {A' E' η L R ε₂ : ℝ} {n n' : ℕ}
    {qs : ℕ} (hA : A' < 2) (hre : |E'| ≤ A') (hη : 0 < η) (hη1 : η ≤ 1) (hLℓ : 1024 / (4 - A' ^ 2) ≤ ℓin) (hε : ε₂ ≤ 1 / 4)
    (hL : 0 < L) (hlog : Real.log ((n' : ℝ) + M) ≤ R) {sa sb : ℝ≥0} (hs0 : M8.startTime ℓin ≤ sa)
    (hb1 : (sb : ℝ) ≤ 1) {u : ℝ} {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈
      goodSet c sa sb E' η n R ε₂ (stopQ c 𝒬 E' η L qs ε₂))
    (hLh : L / 2 ≤ heightLength (1 - u) η) :
    let S := walkMatrix c Λ
    let g := branchSel S u ⟨E', η⟩ A
    let G := shiftedResolvent A S u ⟨E', η⟩ g
    IsUpperSolution A S u ⟨E', η⟩ g ∧ IsUnit (1 - ((1 - u : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      LiveAt S 𝒬 n' L R ε₂ E' η u A g := by
  intro S g G
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hu0 : M8.startTime ℓin ≤ u := hs0.trans hp.1.1
  have hu1 : u ≤ 1 := hp.1.2.trans hb1
  have hpos : 0 < 1 - u + η := by linarith
  obtain ⟨-, hup, hev, -, hT, hd, -⟩ := liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hb1 hp
  have hs := distSame_le_of_evolutionCore hpos hev
  have hhalf := QD.Lib.BulkHalf.tau_twoRes_le_half (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc' hdeg)
    (by linarith : (0 : ℝ) ≤ 1 - u) hη.le (hs.trans hε)
    (QD.Lib.BulkHalf.tau_walkKernel_le (z := ⟨E', η⟩) hA hre hη hη1 hc' hdeg hLℓ hu0 hu1) le_rfl
  have hunit := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := (1 : ℂ)) hhalf (by norm_num)).1
  rw [one_smul] at hunit
  refine ⟨hup, hunit, isStabilityBranch_of_upper hup, fourthPowerHyp_of_test hL (heightLength_pos hpos).le hT,
    ⟨hlog, hLh, hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1⟩, ?_, hs⟩
  rw [← QD.Lib.Semicircle.scStieltjes_conj]
  exact hd

end QD.M8Distances
