module

public import QD.Statements.M1.Stability
public import QD.Proofs.M8PersistClaim.Frame
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.BranchRegularity.PathRight
public import QD.Proofs.M8PersistClaim.OpenBody

/-!
# Step 5: right-openness (§13.5)

"By continuity on each open interval these improvements preclude a first crossing." A time `t < s_fin` unstopped on both sides
is followed by a right neighbourhood of unstopped times, for every sample at which `Ŵ` is continuous (`P'`-almost every
sample). After the next correction time the path is `Ĥ_u + C` with `C` constant and the top order is that of `t⁺`
(`QD.Lib.M8Stretch`), so it suffices that the strict clauses are open along a right-continuous Hermitian path
(`stopClauses_eventually_right`).

`stopClauses_eventually_right`: at each of the finitely many parameters `z_j` the clauses are open to the right
(`OpenBody.body_eventually_right`, from `QD.Lib.ClauseSetOpen`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix NNReal ENNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The strict clauses of the stopping rule are open to the right along a right-continuous Hermitian path. -/
theorem stopClauses_eventually_right (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {n : ℕ} (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin μ : ℝ} {qpol qstar qm : ℕ} {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : ℕ → Λ → ℂ} {P : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} (hℓin : 1 ≤ ℓin) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hP : ∀ u, (P u).IsHermitian) (hcont : Tendsto P (𝓝[>] t) (𝓝 (P t)))
    (h : M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ t (P t) qm) :
    ∀ᶠ u in 𝓝[>] t, M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ u (P u) qm := by
  have hL : 0 < ℓin := by linarith
  have key : ∀ j ∈ Finset.Iic (M8.jFin ℓ ℓin), ∀ᶠ u in 𝓝[>] t, ∃ g,
      IsUpperSolution (P u) (walkMatrix c Λ) u (M8.param E ℓ j) g ∧
        QD.Lib.ClauseSetOpen.Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qm (M8.param E ℓ j) u g
          (shiftedResolvent (P u) (walkMatrix c Λ) u (M8.param E ℓ j) g)
          (shiftedResolvent H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) (g₀ j) :=
    fun j hj => body_eventually_right hstab hc0 hc1 hcube hc hdeg hM 𝒬 hL μ qpol qstar qm (z := M8.param E ℓ j) _ _
      ht0 ht1 hP hcont (h j (Finset.mem_Iic.1 hj))
  filter_upwards [(eventually_all_finset _).2 key] with u hu j hj
  exact hu j (Finset.mem_Iic.2 hj)

/-- Along a continuous Hermitian path `Ĥ` following the rule of the corrections, right-openness holds. -/
theorem not_badOpen (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin c₁ C₁ sF : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hrule : M8.IsCorrectionRule (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hhat Hdot Ytilde g₀)
    (hH : ∀ u, (Hhat u).IsHermitian) (hHc : Continuous Hhat) (hℓin : 1 ≤ ℓin) (hsF : sF < 1) :
    ¬ BadOpen (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF := by
  rintro ⟨t, ht0, htF, -, hUR, hno⟩
  apply hno
  set C := (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hℓin).toFinset with hC
  set K := M8.comparisonPath ℓ ℓin Hhat Ytilde t - Hhat t with hK
  have hY := fun s (hs : M8.IsCorrectionTime ℓ ℓin s) => QD.Lib.M8Stretch.isHermitian_Ytilde hrule hs
  have hKh : K.IsHermitian := (QD.Lib.M8Stretch.isHermitian_comparisonPath hℓin hH hY t).sub (hH t)
  have hPt : Hhat t + K = M8.comparisonPath ℓ ℓin Hhat Ytilde t := add_sub_cancel _ _
  have hcont : Tendsto (fun u => Hhat u + K) (𝓝[>] t) (𝓝 (Hhat t + K)) :=
    ((hHc.tendsto t).add_const K).mono_left nhdsWithin_le_nhds
  unfold M8.UnstoppedRight at hUR
  rw [← hPt] at hUR
  have ht0' : 0 ≤ t := (QD.Lib.M8Stretch.startTime_nonneg hℓin).trans ht0
  have hev1 := stopClauses_eventually_right hstab hc0 hc1 hcube hc hdeg hM hℓin ht0' (htF.trans hsF)
    (fun u => (hH u).add hKh) hcont hUR
  have hev2 : ∀ᶠ u in 𝓝[>] t, ∀ s ∈ C, t < s → u < s := by
    refine (eventually_all_finset C).2 fun s _ => ?_
    by_cases hts : t < s
    · exact ((gt_mem_nhds hts).filter_mono nhdsWithin_le_nhds).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h => absurd h hts
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hev1.and hev2))
  have hd : ∀ u, t < u → u < t + δ → dist u t < δ := fun u h1 h2 => by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (t < s' ∧ s' < t + δ) := by
    rintro s' hs' ⟨h1, h2⟩
    exact lt_irrefl s' ((hδu (hd s' h1 h2) h1).2 s' (Set.Finite.mem_toFinset _ |>.2 hs') h1)
  refine ⟨δ, hδ, fun u htu hut => ⟨?_, ?_⟩⟩
  · unfold M8.UnstoppedLeft
    rw [QD.Lib.M8Stretch.comparisonPathLeft_stretch hℓin hcons htu hut.le,
      QD.Lib.M8Stretch.correctionsFrom_stretch hcons htu hut.le]
    exact (hδu (hd u htu hut) htu).1
  · unfold M8.UnstoppedRight
    rw [QD.Lib.M8Stretch.comparisonPath_stretch hℓin hcons htu.le hut,
      QD.Lib.M8Stretch.correctionsAfter_stretch hcons htu.le hut]
    exact (hδu (hd u htu hut) htu).1

/-- Right-openness fails only on a `P'`-null event. -/
theorem open_step (hstab : QD.Stability.Stmt) : Shape badOpen := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨1 / 16, by norm_num, le_rfl, fun μ hμ _ => ⟨μ / 2, half_pos hμ, half_lt_self hμ,
    fun μ₀ _ _ b₁ b₂ _ _ Cvol _ qpol _ => ⟨0, fun qStar _ qin cbox _ Cgrid _ ε _ =>
      ⟨1, fun M hM Θ ℓ hset _ E _ Λ inst hΛ Λobs _ _ c hc hdeg 𝒢 _ _ => ?_⟩⟩⟩⟩
  intro S 𝒬 ℓin sFin Ω mΩ P ℱ W _ sF _ F _ _ ℱ' What Hdot hlaw g₀ Ytilde _ hrule
  have hM1 : 1 ≤ M := by exact_mod_cast hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  obtain ⟨h1, -, h3⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hℓin : 1 ≤ ℓin := le_trans (Real.one_le_rpow hMr (by positivity)) h1
  have hsF : sFin < 1 := by
    have : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    change 1 - ℓ ^ (-2 : ℝ) < 1
    linarith
  have hnull : P[|F] {ω | ¬ ∀ ι : CubeDirection Λ M, Continuous fun t => What ι.toLattice t ω} = 0 :=
    ae_iff.1 (ae_all_iff.2 fun ι => (hlaw.2.1.2.1 ι.toLattice).cont)
  have hsub : {ω | badOpen S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω)
      (Ytilde ω) (g₀ ω) sFin} ⊆ {ω | ¬ ∀ ι : CubeDirection Λ M, Continuous fun t => What ι.toLattice t ω} :=
    fun ω hω hW => not_badOpen hstab hc0 hc1 hΛ hc hdeg (by omega) (hrule ω)
      (fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω)
      ((QD.Lib.BranchRegularity.continuous_hermitianBM hW).comp continuous_real_toNNReal) hℓin hsF hω
  rw [measure_mono_null hsub hnull]
  exact zero_le

end QD.M8PersistClaim
