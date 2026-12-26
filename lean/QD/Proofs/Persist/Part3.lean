module

public import QD.Proofs.Persist.Part3Jump
public import QD.Proofs.Persist.Part3Cont
public import QD.Proofs.Persist.Part2Aux
public import QD.Proofs.Persist.PartBudget

/-!
# Persistence, part 3: the Schatten test

Proposition 8.11 (Steps 1-5 for the Schatten test). **`QD.Persist.partsBound_three`**:
`QD.Persist.PartsBound 3` from Lemma 8.18, Lemma 6.7, the Schatten inequalities and the inputs of the window bounds.
Constants: `C_F = C` of Lemma 6.7 (`schatten_win`), `ε₂₀`, `C_q`, `C_S` from Lemma 8.18 (`schatten_at`), `Cfam₀ = 100`,
`q_*₀ = ⌈32·16⁶ (4 C_S max(q_pol, 10⁹)/3 + 2)⌉ + 1` (so that `c_f ≤ 16⁻⁶/32` for every tested `k`), `L₀` from Lemma 8.18 and
the numerics (`eventually_schatten_budget` with `C_Q = C_q(q_*) + ∑ C_q(q_F)`, `eventually_part_budget` for the deviation,
`16V ≤ x²` and the count). If no path has `ok` at `s_in` the event is empty. Else the event is covered by the events of
`schatten_jump_pair` (with jumps) or `schatten_cont_pair` (continuation) over the families `F` and the multi-indices `k` with
`|k| ≤ B`, each on the window of the times at which `k` is tested by `F`; the count is `exp(A M L^{10⁻⁶})` (`block_count_le`
with `⌊log₂ n⌋ + 1` doubling intervals in place of the net).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- `q_*₀` makes `c_f` small for every `q ≤ Q`. -/
lemma kbig_le {CS : ℝ} (hCS : 0 ≤ CS) {q Q k : ℕ} (hq : q ≤ Q) (hk : ⌈32 * 16 ^ 6 * (4 * CS * Q / 3 + 2)⌉₊ + 1 ≤ k) :
    32 * 16 ^ 6 * (4 * CS * q / 3 + 2) ≤ (k : ℝ) := by
  have h1 : (q : ℝ) ≤ Q := by exact_mod_cast hq
  have h2 : 32 * 16 ^ 6 * (4 * CS * q / 3 + 2) ≤ 32 * 16 ^ 6 * (4 * CS * Q / 3 + 2) := by gcongr
  have h3 := Nat.le_ceil (32 * 16 ^ 6 * (4 * CS * Q / 3 + 2) : ℝ)
  have h4 : ((⌈32 * 16 ^ 6 * (4 * CS * Q / 3 + 2)⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at h4
  linarith

/-- The number `⌊log₂ n⌋ + 1` of doubling intervals is at most `exp(400 M R²)`. -/
lemma doubling_count_le {n M : ℕ} {R : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hlog : Real.log n ≤ R) (hR : 1 ≤ R) :
    ((⌊Real.logb 2 n⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp (400 * M * R ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hfl : (⌊Real.logb 2 n⌋₊ : ℝ) ≤ 2 * R := by
    refine (Nat.floor_le (Real.logb_nonneg one_lt_two hn1)).trans ?_
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  push_cast
  calc (⌊Real.logb 2 n⌋₊ : ℝ) + 1 ≤ 2 * R + 1 := by linarith
    _ ≤ Real.exp (2 * R) := Real.add_one_le_exp _
    _ ≤ Real.exp (400 * M * R ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith

/-- **Part 3 of the persistence: the Schatten test.** -/
theorem partsBound_three (hsch : QD.Schatten.Stmt) (hS2 : QD.M2Schatten.Stmt) (hSI : QD.SchattenInequalities.Stmt)
    (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt) (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) :
    PartsBound 3 := by
  classical
  obtain ⟨C, hC, hWin⟩ := schatten_win hS2 hM2 hIto hMax hEx
  intro cstar hc0 hc1 a b ha hab hb
  obtain ⟨ε₂₀, Cq, hε, hCq, hSA⟩ := schatten_at hsch hc0 hc1 ha hab hb hC
  refine ⟨ε₂₀, hε, fun Cw hCw => ?_⟩
  obtain ⟨CS, hCS, hSA'⟩ := hSA Cw hCw
  refine ⟨fun _ => 100, fun _ => by norm_num, fun qpol =>
    ⟨⌈32 * 16 ^ 6 * (4 * CS * (max qpol (10 ^ 9) : ℕ) / 3 + 2)⌉₊ + 1, Nat.le_add_left _ _,
      fun Ccor hCcor qstar hqstar Cd further => ?_⟩⟩
  obtain ⟨L₁, hL₁, hSB⟩ := hSA' qpol qstar Cd further
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1
    ((eventually_schatten_budget (Cq qstar + (further.map fun F => Cq F.1).sum) Cd).and
      (eventually_part_budget 0 0 Ccor
        (((further.length + 1 : ℕ) : ℝ) + 3 * ((qstar + (further.map Prod.fst).sum : ℕ) : ℝ) + 813)))
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε2 hε2' δ n Λ c M hM hn E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P _ ℱ W H₀ g₀ H' g
    Hpre gpre S z R m G₀ G tests sEx hS hset hcs hjs hP1 hP2 hP3 hstart A hA
  set CQ := Cq qstar + (further.map fun F => Cq F.1).sum with hCQ
  set Qc : ℕ := qstar + (further.map Prod.fst).sum with hQc
  obtain ⟨hbud, hL2, hpb⟩ := hL₂ L ((le_max_right _ _).trans hL)
  obtain ⟨hbud1, hbud2, hbud3⟩ := hbud ν₀ hν0 hν1
  obtain ⟨-, -, hdev, hxV, hcount, hRℓ, hR2ℓ, hlgℓ, hℓ⟩ := hpb ν₀ hν0 hν1
  have hL0 : 0 < L := by linarith
  have hLL : max L₁ L₂ ≤ L := hL
  let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω)
    (fun t => H' t ω) (fun t => g t ω) t
  by_cases hω : ∃ ωo, ok ωo sIn
  swap
  · push Not at hω
    have he := eq_empty_of_not_ok hS.hsIF hω (fun t ω => ¬ TestPart 3 (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L η t
      sIn sFin qpol qstar Cd further (qmax t))
    refine (measure_mono (Set.inter_subset_right.trans he.le)).trans ?_
    simp
  obtain ⟨ωo, hok₁⟩ := hω
  obtain ⟨hlogR, -, -⟩ := okAt_facts hok₁
  obtain ⟨hR1, -⟩ := lengthR_bounds (by linarith : (1 : ℝ) ≤ L) hν0 hν1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : Real.log n ≤ R := by
    refine le_trans (Real.log_le_log hn0 ?_) hlogR
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hΛe : (Λ.card : ℝ) ≤ Real.exp (3 * R) := card_le_exp_of_log hS.hcube hM hlogR
  have hmce := doubling_count_le hn hM hlogn hR1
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
  set mc := ⌊Real.logb 2 n⌋₊ with hmc
  have hcnt := block_count_le (F := further.length + 1) (B := B) (Lc := Λ.card) (Nc := mc + 1)
    (Tc := T.card) hM hℓ hRℓ hR2ℓ hlg0 hlgℓ (Nat.cast_nonneg _) hΛe hmce hTc hBr
  have hcard : 1 ≤ Λ.card := by
    rw [QD.Lib.PersistShared.card_cube hS.hcube]
    exact Nat.one_le_pow _ _ hn
  have hnat : (further.length + 1) * (B + 1) ^ 3 * (8 * Λ.card * (mc + 1) * (T.card + 1)) ≤
      (further.length + 1) * (B + 1) ^ 3 * (2 * Λ.card * Λ.card * (mc + 1) * (mc + 1) * 4) * (T.card + 1) := by
    have h1 : 8 * Λ.card * (mc + 1) ≤ 2 * Λ.card * Λ.card * (mc + 1) * (mc + 1) * 4 := by
      have : 1 ≤ Λ.card * (mc + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      nlinarith
    calc (further.length + 1) * (B + 1) ^ 3 * (8 * Λ.card * (mc + 1) * (T.card + 1)) =
        (further.length + 1) * (B + 1) ^ 3 * (8 * Λ.card * (mc + 1)) * (T.card + 1) := by ring
      _ ≤ _ := by gcongr
  have hfin := hcount M hM _ ((Nat.cast_le.2 hnat).trans hcnt)
  -- the windows of the pairs `(F, k)`
  let Q : Option (ℕ × ℝ) → (Fin 3 → ℕ) → ℝ≥0 → Prop := fun F k t =>
    (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) ∧ (cont = true → multiIndexAbs k = famOrd qstar F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t)
  have hQa : ∀ F k s t, s ≤ t → Q F k t → Q F k s := by
    rintro F k s t hst ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun hc => ⟨(h3 hc).1, (h3 hc).2.trans (qmax_antitone (hS.hjump hc).2.2.2 hst)⟩⟩
  choose w hwF hwQ hQw using fun F k => exists_window (hQa F k) sFin
  let Eb : Option (ℕ × ℝ) → (Fin 3 → ℕ) → Set Ω := fun F k => {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
    t ≤ w F k ∧ Q F k t ∧ ∃ Λ', BoxAt cont Λ n η t sIn sFin Λ' ∧
      ¬ SchattenK (3 / 4) (if cont then M4.fCont (heightLength (1 - t) η) else M4.fJump L) (heightLength (1 - t) η)
        (if cont then 10 ^ 9 else qpol) S (g₀ ω) (famGamma cont L J Cd η qstar F t) k (G t ω) Λ'}
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧ ¬ TestPart 3 (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L
      η t sIn sFin qpol qstar Cd further (qmax t)} ⊆ ⋃ F ∈ famFinset further, ⋃ k ∈ kSet B, A ∩ Eb F k := by
    rintro ω ⟨hωA, t, ht1, ht2, hbad⟩
    obtain ⟨F, k, Λ', hF, hk1, hk2, hbox, hb⟩ := exists_bad_of_not_testPart3 hbad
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
    exact ⟨F, mem_famFinset hF, k, mem_kSet hkB, hωA, t, ht1, ht2, hQw F k t htF hQt, hQt, Λ', hbox, hb⟩
  -- the bound of one pair
  have hpair : ∀ F ∈ famFinset further, ∀ k ∈ kSet B, P (A ∩ Eb F k) ≤
      ((8 * Λ.card * (mc + 1) * (T.card + 1) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A := by
    intro F _ k _
    by_cases hw : sIn < w F k
    swap
    · have : A ∩ Eb F k = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨-, t, ht1, -, htw, -⟩ := hω
        exact hw (ht1.trans_le htw)
      rw [this, measure_empty]
      exact zero_le
    obtain ⟨hFv, hk1, hk2⟩ := hwQ F k sIn hw
    have hCQF : Cq (famOrd qstar F) ≤ CQ := Cq_famOrd_le hCq hFv
    have hstart' : ∀ ω, TestPart 3 (1 / 8) cont S (g₀ ω) (G₀ ω) (G sIn ω) n J L η sIn sIn sFin qpol qstar Cd further
        (qmax sIn) := fun ω => tests_iff_parts.1 (hstart ω) 3
    have hcs' : cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧ 100 ≤ Cd :=
      fun h => ⟨(hcs h).1, (hcs h).2.1⟩
    rcases Bool.eq_false_or_eq_true cont with hc | hc
    · have hqk : qstar ≤ multiIndexAbs k := by
        rw [hk1 hc]
        rcases hFv with rfl | ⟨-, F', hF', rfl⟩
        · exact le_rfl
        · exact (((hcs hc).1 ωo).2.2.2.2.2.2.2 F' hF').1
      exact schatten_cont_pair hSI hWin hCq hCS.le hSB hν0 hν1 ((le_max_left _ _).trans hLL) hL2 hε2 hε2' hM hn hc
        hS hset hcs' hjs hP1 hP3 hstart' hA hok₁ hCQF (kbig_le hCS.le (le_max_right _ _) (hqstar.trans hqk))
        hbud1 (budgetV_pos hM hL0) (budgetX_pos hL0) (hxV M hM) (hbud3 M hM) hbud2 hw le_rfl (hwQ F k)
    · have hqk : qstar ≤ multiIndexAbs k := (hk2 hc).1
      exact schatten_jump_pair hWin hCq hCS.le hSB hν0 hν1 ((le_max_left _ _).trans hLL) hL2 hε2 hε2' hM hn hc
        hS hset hcs' hjs hP1 hP3 hstart' hA hok₁ hCQF (kbig_le hCS.le (le_max_left _ _) (hqstar.trans hqk))
        (hbud1.trans (by norm_num)) (budgetV_pos hM hL0) (budgetX_pos hL0) (hxV M hM) (hbud3 M hM) hTc
        (by linarith) hw (hwF F k) mc (hwQ F k)
  calc P (A ∩ _) ≤ P (⋃ F ∈ famFinset further, ⋃ k ∈ kSet B, A ∩ Eb F k) := measure_mono hsub
    _ ≤ ∑ F ∈ famFinset further, P (⋃ k ∈ kSet B, A ∩ Eb F k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ F ∈ famFinset further, ∑ k ∈ kSet B, P (A ∩ Eb F k) :=
        Finset.sum_le_sum fun F _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ F ∈ famFinset further, ∑ k ∈ kSet B, ((8 * Λ.card * (mc + 1) * (T.card + 1) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A :=
        Finset.sum_le_sum fun F hF => Finset.sum_le_sum fun k hk => hpair F hF k hk
    _ ≤ ((further.length + 1 : ℕ) : ℝ≥0∞) * ((((B + 1) ^ 3 : ℕ) : ℝ≥0∞) *
        (((8 * Λ.card * (mc + 1) * (T.card + 1) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, card_kSet]
        gcongr
        exact_mod_cast card_famFinset further
    _ = ENNReal.ofReal ((((further.length + 1) * (B + 1) ^ 3 * (8 * Λ.card * (mc + 1) * (T.card + 1)) : ℕ) : ℝ) *
          (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L))))) * P A := ennreal_count _ _ _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4) * P A := by
        gcongr

end QD.Persist
