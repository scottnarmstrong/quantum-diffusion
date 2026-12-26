module

public import QD.Proofs.Persist.Part2Pair
public import QD.Proofs.Persist.PartBudget
public import QD.Proofs.Persist.Count

/-!
# Persistence, part 2: the block test

Proposition 8.11 (Steps 1-4 for the block test). **`QD.Persist.partsBound_two`**:
`QD.Persist.PartsBound 2` from Lemma 8.20 and `M2NetsClaim`. Constants: `ε₂₀`, `C_q` from Lemma 8.20 (`block_at`),
`Cfam₀ = 100`,
`q_*₀ = 1`, `L₀` from Lemma 8.20 and the numerics (`eventually_block_budget` with `C = C_q(q_*) + ∑ C_q(q_F)`,
`eventually_part_budget` for the deviation, `16V ≤ x²` and the count). If no path has `ok` at `s_in` the event is empty. Else
the event is covered by the events of `Setup.block_part` over the families `F` and the multi-indices `k` with `|k| ≤ B`
(`B = q_* + ∑ q_F` for the continuation, `q_max(s_in)` with jumps), each on the window `[s_in, w_{F,k}]` of the times at which
`k` is tested by `F` (`exists_window`; with jumps `q_max` decreases); the count is `exp(A M L^{10⁻⁶})` (`block_count_le`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- **Part 2 of the persistence: the block test.** -/
theorem partsBound_two (hblock : QD.Block.Stmt) (hnets : QD.M2NetsClaim.Stmt) : PartsBound 2 := by
  classical
  intro cstar hc0 hc1 a b ha hab hb
  obtain ⟨ε₂₀, Cq, hε, hCq, hBA⟩ := block_at hblock hc0 hc1 ha hab hb
  refine ⟨ε₂₀, hε, fun Cw hCw => ⟨fun _ => 100, fun _ => by norm_num, fun qpol => ⟨1, le_rfl,
    fun Ccor hCcor qstar hqstar Cd further => ?_⟩⟩⟩
  obtain ⟨L₁, hL₁, hB⟩ := hBA Cw hCw qpol qstar Cd further
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1
    ((eventually_block_budget (Cq qstar + (further.map fun F => Cq F.1).sum) Cd).and
      (eventually_part_budget 0 0 Ccor
        (((further.length + 1 : ℕ) : ℝ) + 3 * ((qstar + (further.map Prod.fst).sum : ℕ) : ℝ) + 813)))
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε2 hε2' δ n Λ c M hM hn E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P _ ℱ W H₀ g₀ H' g
    Hpre gpre S z R m G₀ G tests sEx hS hset hcs hjs hP1 hP2 hP3 hstart A hA
  set CQ := Cq qstar + (further.map fun F => Cq F.1).sum with hCQ
  set Qc : ℕ := qstar + (further.map Prod.fst).sum with hQc
  obtain ⟨hbud, hL2, hpb⟩ := hL₂ L ((le_max_right _ _).trans hL)
  obtain ⟨hbud1, hbud2⟩ := hbud ν₀ hν0 hν1
  obtain ⟨-, -, hdev, hxV, hcount, hRℓ, hR2ℓ, hlgℓ, hℓ⟩ := hpb ν₀ hν0 hν1
  have hL0 : 0 < L := by linarith
  let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω)
    (fun t => H' t ω) (fun t => g t ω) t
  by_cases hω : ∃ ωo, ok ωo sIn
  swap
  · push Not at hω
    have he := eq_empty_of_not_ok hS.hsIF hω (fun t ω => ¬ TestPart 2 (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L η t
      sIn sFin qpol qstar Cd further (qmax t))
    refine (measure_mono (Set.inter_subset_right.trans he.le)).trans ?_
    simp
  obtain ⟨ωo, hok₁⟩ := hω
  obtain ⟨hlogR, -, -⟩ := okAt_facts hok₁
  obtain ⟨hR1, -⟩ := lengthR_bounds (by linarith : (1 : ℝ) ≤ L) hν0 hν1
  -- the net of mesh `1/(100 R²)` and the counts
  have hεR0 : 0 < 1 / (100 * R ^ 2) := by positivity
  have hεR1 : 1 / (100 * R ^ 2) ≤ 1 / 100 := by
    gcongr
    nlinarith
  obtain ⟨N, hN, hNc⟩ := (hnets M (1 / (100 * R ^ 2)) hεR0 (by linarith)).1
  have hNe := net_card_le_exp hNc
  have hΛe : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * R) := by
    rw [Fintype.card_coe]
    exact card_le_exp_of_log hS.hcube hM hlogR
  have hlg0 : 0 ≤ Ccor * Real.log L := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hTc : (T.card : ℝ) ≤ Ccor * Real.log L := by
    rcases Bool.eq_false_or_eq_true cont with hc | hc
    · rw [((hcs hc).1 ωo).2.2.2.1]
      simpa using hlg0
    · exact (hP2 hc).1
  let B : ℕ := if cont then Qc else qmaxIn
  have hBr : (B : ℝ) ≤ (Qc : ℝ) + Ccor * Real.log L := by
    rcases Bool.eq_false_or_eq_true cont with hc | hc
    · have hB' : B = Qc := by simp only [B, hc, ite_true]
      rw [hB']
      linarith
    · have hB' : B = qmaxIn := by simp only [B, hc, Bool.false_eq_true, ite_false]
      have h1 := (hP2 hc).2.1
      have h2 : (qstar : ℝ) ≤ Qc := by exact_mod_cast Nat.le_add_right _ _
      rw [hB']
      linarith
  have hcnt := block_count_le (F := further.length + 1) (B := B) (Lc := Fintype.card Λ) (Nc := N.card)
    (Tc := T.card) hM hℓ hRℓ hR2ℓ hlg0 hlgℓ (Nat.cast_nonneg _) hΛe hNe hTc hBr
  have hfin := hcount M hM _ hcnt
  have hxT : 2 * budgetX L * (T.card + 1) ≤ 1 / 16 := by
    have hx0 := budgetX_pos hL0
    have : 2 * budgetX L * (T.card + 1) ≤ 2 * budgetX L * (Ccor * Real.log L + 1) := by gcongr
    linarith
  -- the windows of the pairs `(F, k)`
  let Q : Option (ℕ × ℝ) → (Fin 3 → ℕ) → ℝ≥0 → Prop := fun F k t =>
    (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) ∧ (cont = true → multiIndexAbs k = famOrd qstar F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t)
  have hQa : ∀ F k s t, s ≤ t → Q F k t → Q F k s := by
    rintro F k s t hst ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun hc => ⟨(h3 hc).1, (h3 hc).2.trans (qmax_antitone (hS.hjump hc).2.2.2 hst)⟩⟩
  choose w hwF hwQ hQw using fun F k => exists_window (hQa F k) sFin
  let bf : ℝ → ℝ := fun u => if cont then M4.bCont J (heightLength (1 - u) η) else M4.bJump L
  let Eb : Option (ℕ × ℝ) → (Fin 3 → ℕ) → Set Ω := fun F k => {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
    t ≤ w F k ∧ Q F k t ∧ ¬ BlockK (3 / 4) (bf t) (famGamma cont L J Cd η qstar F t) k (G t ω)}
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧ ¬ TestPart 2 (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L
      η t sIn sFin qpol qstar Cd further (qmax t)} ⊆ ⋃ F ∈ famFinset further, ⋃ k ∈ kSet B, A ∩ Eb F k := by
    rintro ω ⟨hωA, t, ht1, ht2, hbad⟩
    obtain ⟨F, k, hF, hk1, hk2, hb⟩ := exists_bad_of_not_testPart hbad
    have hQt : Q F k t := ⟨hF, hk1, hk2⟩
    have htF : t ≤ sFin := by
      have := ht2.trans QD.Lib.RegularStop.exitTime_le
      exact_mod_cast this
    have hkB : multiIndexAbs k ≤ B := by
      rcases Bool.eq_false_or_eq_true cont with hc | hc
      · have hB' : B = Qc := by simp only [B, hc, ite_true]
        rw [hB', hk1 hc]
        exact famOrd_le hF
      · have hB' : B = qmaxIn := by simp only [B, hc, Bool.false_eq_true, ite_false]
        rw [hB']
        exact (hk2 hc).2.trans (by rw [(hS.hjump hc).2.2.2 t]; exact Nat.sub_le _ _)
    simp only [Set.mem_iUnion]
    exact ⟨F, mem_famFinset hF, k, mem_kSet hkB, hωA, t, ht1, ht2, hQw F k t htF hQt, hQt, hb⟩
  -- the bound of one pair
  have hpair : ∀ F ∈ famFinset further, ∀ k ∈ kSet B, P (A ∩ Eb F k) ≤
      ((2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4 : ℕ) : ℝ≥0∞) *
        (((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A) := by
    intro F hF k _
    by_cases hw : sIn < w F k
    swap
    · have : A ∩ Eb F k = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨-, t, ht1, -, htw, -⟩ := hω
        exact hw (ht1.trans_le htw)
      rw [this, measure_empty]
      exact zero_le
    exact part2_pair hnets hCq hB (CQ := CQ) ν₀ hν0 hν1 L ((le_max_left _ _).trans hL) hL2 ε₂ hε2 hε2' δ n Λ c M hM
      E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P ℱ W H₀ g₀ H' g Hpre gpre hS hset (fun h => ⟨(hcs h).1, (hcs h).2.1⟩)
      hjs hP1 hP3 hstart A hA ωo hok₁ N hN hbud1 (hbud2 M hM) (hxV M hM) hxT F k (Cq_famOrd_le hCq (hwQ F k sIn hw).1) (w F k) hw
      (hwF F k) (hwQ F k)
  calc P (A ∩ _) ≤ P (⋃ F ∈ famFinset further, ⋃ k ∈ kSet B, A ∩ Eb F k) := measure_mono hsub
    _ ≤ ∑ F ∈ famFinset further, P (⋃ k ∈ kSet B, A ∩ Eb F k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ F ∈ famFinset further, ∑ k ∈ kSet B, P (A ∩ Eb F k) :=
        Finset.sum_le_sum fun F _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ F ∈ famFinset further, ∑ k ∈ kSet B,
        ((2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4 : ℕ) : ℝ≥0∞) *
          (((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A) :=
        Finset.sum_le_sum fun F hF => Finset.sum_le_sum fun k hk => hpair F hF k hk
    _ ≤ ((further.length + 1 : ℕ) : ℝ≥0∞) * ((((B + 1) ^ 3 : ℕ) : ℝ≥0∞) *
        (((2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4 : ℕ) : ℝ≥0∞) *
          (((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) *
            P A))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, card_kSet]
        gcongr
        exact_mod_cast card_famFinset further
    _ = ENNReal.ofReal ((((further.length + 1) * (B + 1) ^ 3 *
          (2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4) * (T.card + 1) : ℕ) : ℝ) *
            (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L))))) * P A := by
        rw [← mul_assoc, ← Nat.cast_mul, ennreal_count]
    _ ≤ ENNReal.ofReal (Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4) * P A := by
        gcongr

end QD.Persist
