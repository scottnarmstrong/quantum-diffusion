module

public import QD.Proofs.M8PersistClaim.TestsSetup
public import QD.Proofs.M8PersistClaim.Weighted
public import QD.Lib.BranchRegularity.LeftLimit
public import QD.Lib.BranchRegularity.ClosedTests
public import QD.Lib.PersistShared2
public import QD.Lib.M8Shared

/-!
# Step 4 along one sample path (§13.5)

"Up to a first exit, (8.3) and (8.9) hold. Every quantity in the stopping rule stays strictly below its threshold ...
the estimates include both sides of a correction." `okAt_of_reached`: before a reached time `t`, both sides of every time are
unstopped, so `M8BasicClaim` (in the form `BasicFrom`) and the strict clauses give the bounds `ok` of Proposition 8.11 at every
`u ∈ [s₀, t)`; hence `t ≤ s_ex` (`le_exitTime`). `jumpTests_left`: the tests at the times before `t` pass to the left limit
at `t` (`tendsto_left_of_okAt`, `jumpTests_of_tendsto`), with the top order of the left side of `t` (`qmaxP_left`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- (8.3) and (8.9) (the conclusion of `M8BasicClaim`) at every time-side where the clauses hold strictly. -/
def BasicFrom (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar n : ℕ) (R : ℝ)
    (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) : Prop :=
  ∀ t : ℝ, M8.startTime ℓin ≤ t → t ≤ M8.finTime ℓ → ∀ (qm : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    H.IsHermitian → M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ t H qm →
    ∀ j ≤ M8.jFin ℓ ℓin, ∀ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g →
      M4.BasicBounds n ℓin R (heightLength (1 - t) (M8.eta ℓ j))
          (shiftedResolvent H₀ S (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
          (shiftedResolvent H S t (M8.param E ℓ j) g) ∧
        M4.EvolutionCore S t (M8.eta ℓ j) (scStieltjes (M8.param E ℓ j)) n R μ
          (shiftedResolvent H S t (M8.param E ℓ j) g) g

/-- **The bounds `ok` of Proposition 8.11 before a reached time.** -/
theorem okAt_of_reached {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar n : ℕ} {R : ℝ}
    {Hh Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} (hℓ : 0 < ℓ) (hs₀ : 0 ≤ M8.startTime ℓin)
    (hF1 : M8.finTime ℓ ≤ 1) (hHerm : ∀ u, (M8.comparisonPath ℓ ℓin Hh Y u).IsHermitian)
    (hB : BasicFrom (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar n R (Hh (M8.startTime ℓin)) g₀)
    {sIn sF : ℝ≥0} {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ M8.startTime ℓin < u)
    {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH' : ∀ u : ℝ≥0, H' u = M8.comparisonPath ℓ ℓin Hh Y u)
    {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {t : ℝ}
    (hRL : M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ t)
    (htF : t ≤ M8.finTime ℓ) {u : ℝ} (hu0 : M8.startTime ℓin ≤ u) (hut : u < t) :
    QD.Lib.BranchRegularity.okAt false n ℓin R μ (M8.param E ℓ j).im
      (if 0 < (M8.param E ℓ j).im then scStieltjes (M8.param E ℓ j) else mscBoundary (M8.param E ℓ j).re)
      (M8.param E ℓ j) (walkMatrix c Λ) 0 sIn sF qpol qstar 0 [] (qmaxP qstar T) (g₀ j)
      (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) H'
      (fun v => QD.Lib.BranchSel.branchSel (walkMatrix c Λ) v (M8.param E ℓ j) (H' v)) u := by
  have hu : 0 ≤ u := hs₀.trans hu0
  have e : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu
  have hR := (hRL.2.2 u hu0 hut).2 j hj
  obtain ⟨g', hg', -, -, -, -, htest, hw1, -⟩ := hR
  have key : H' u.toNNReal = M8.comparisonPath ℓ ℓin Hh Y u := by rw [hH', e]
  have hbs : QD.Lib.BranchSel.branchSel (walkMatrix c Λ) u (M8.param E ℓ j) (M8.comparisonPath ℓ ℓin Hh Y u) = g' :=
    branchSel_of_upper hc hdeg hM (hHerm u) hu (by linarith) hg'
  have hq : qmaxP qstar T u.toNNReal = M8.qMax qstar (M8.correctionsAfter ℓ ℓin u) := by
    rw [qmaxP_eq_qMax hT qstar (t := u.toNNReal) (by rw [e]; exact hu0), e]
  have hpos : 0 < (M8.param E ℓ j).im := by rw [param_im]; exact QD.Lib.PersistShared2.eta_pos hℓ j
  obtain ⟨hb1, hb2⟩ := hB u hu0 (by linarith) _ _ (hHerm u) (hRL.2.2 u hu0 hut).2 j hj g' hg'
  simp only [QD.Lib.BranchRegularity.okAt, key, e, hbs, hq, ite_eq_left hpos, Bool.false_eq_true, ite_false,
    false_implies, true_and, forall_const]
  rw [param_im] at htest hw1 ⊢
  exact ⟨Or.inl hg', hb1, hb2, jumpWeightedHyp_of_strict hw1, QD.Lib.M8Shared.jumpTests_of_strict htest⟩

/-- **The tests at the left limit**: the tests with factor `θ` at the times of `[s₀, t)` pass to the left limit at `t`, with
the top order of the left side of `t`. -/
theorem jumpTests_left (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {L R ε₂ E η δ θ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar : ℕ} {g₀ : Λ → ℂ}
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hR : 0 < R) (hη : 0 < η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) (hqpol : 0 < qpol) (hL : 0 < L)
    {ℓ ℓin s₀ : ℝ} {T : Finset ℝ≥0} (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ s₀ < u) (hs₀ : 0 ≤ s₀)
    {t : ℝ≥0} (ht0 : s₀ < t) (ht1 : (t : ℝ) < 1) {Hp : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : Tendsto H' (𝓝[<] t) (𝓝 Hp)) (hHerm : Hp.IsHermitian)
    (hok : ∀ u : ℝ≥0, s₀ ≤ u → u < t → QD.Lib.BranchRegularity.okAt false n L R ε₂ η
      (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩ (walkMatrix c Λ) 0 sIn sFin qpol qstar 0 []
      (qmaxP qstar T) g₀ G₀ H' (fun v => QD.Lib.BranchSel.branchSel (walkMatrix c Λ) v ⟨E, η⟩ (H' v)) (u : ℝ))
    (htests : ∀ u : ℝ≥0, s₀ ≤ u → u < t → M4.JumpTests θ (walkMatrix c Λ) g₀ G₀
      (shiftedResolvent (H' u) (walkMatrix c Λ) u ⟨E, η⟩ (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) u ⟨E, η⟩ (H' u)))
      L η u qpol qstar (qmaxP qstar T u)) :
    M4.JumpTests θ (walkMatrix c Λ) g₀ G₀
      (shiftedResolvent Hp (walkMatrix c Λ) t ⟨E, η⟩ (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t ⟨E, η⟩ Hp))
      L η t qpol qstar (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t)) := by
  have hev := qmaxP_left hT qstar ht0
  have hok' : ∀ᶠ u : ℝ≥0 in 𝓝[<] t, QD.Lib.BranchRegularity.okAt false n L R ε₂ η
      (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩ (walkMatrix c Λ) 0 sIn sFin qpol qstar 0 []
      (qmaxP qstar T) g₀ G₀ H' (fun v => QD.Lib.BranchSel.branchSel (walkMatrix c Λ) v ⟨E, η⟩ (H' v)) (u : ℝ) := by
    filter_upwards [hev, self_mem_nhdsWithin] with u hu hut
    exact hok u hu.1.le hut
  have ht0' : 0 < t := by
    have : (0 : ℝ) < t := lt_of_le_of_lt hs₀ ht0
    exact_mod_cast this
  obtain ⟨-, -, hG⟩ := QD.Lib.BranchRegularity.tendsto_left_of_okAt hstab hc0 hc1 hbox hc hdeg hM hR hη.le hE hδ hlam
    hε ht0' ht1.le (fun h => absurd h hη.ne') hH hHerm (fun h => QD.Lib.BranchSel.branchSel_spec h) hok'
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0'⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[<] t)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hev.and self_mem_nhdsWithin))
  have huN : Tendsto (fun k => u (k + N)) atTop (𝓝[<] t) := hu.comp (tendsto_add_atTop_nat N)
  have hs : Tendsto (fun k => ((u (k + N) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (NNReal.continuous_coe.tendsto t).comp (tendsto_nhdsWithin_iff.1 huN).1
  refine QD.Lib.BranchRegularity.jumpTests_of_tendsto (qk := fun k => qmaxP qstar T (u (k + N))) hqpol hL ht1 hη.le
    hs (Eventually.of_forall fun k => (hN (k + N) (Nat.le_add_left N k)).1.2) (hG.comp huN) tendsto_const_nhds
    tendsto_const_nhds fun k => ?_
  have h := hN (k + N) (Nat.le_add_left N k)
  exact htests _ h.1.1.le h.2

end QD.M8PersistClaim
