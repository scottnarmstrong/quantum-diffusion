module

public import QD.Proofs.Persist.Part1Rates
public import QD.Proofs.Persist.Part1Tests
public import QD.Proofs.Persist.SetupMeas
public import QD.Proofs.Persist.P3Jumps
public import QD.Proofs.Persist.OkStart
public import QD.Lib.ColumnWeight

/-!
# Persistence, part `1`: the column test

Proposition 8.11 (Steps 1-4 for the column test). **`partsBound_one`**:
`QD.Persist.PartsBound 1`, from Lemma 8.19 (`QD.Persist.column_ok`) and the nets of `M2NetsClaim`. Constants: `ε₂₀` that of
`column_ok`, `Cfam₀ q = max(100, C_{d,0}(q))` (`C_{d,0}` from `column_ok` after `C_w`), `q_*₀ = max(1, ⌈64C(1 + C_w)²/3⌉)`, and
`L₀` from `column_ok`, `QD.Persist.eventually_part_budget C_max (2√|C_d| + 2)² C_cor 412`, `eventually_col_var` and the number of
tested pairs of the continuation, `C_max = Cq(q_*) + ∑ Cq(q_F)`. The event is covered by the events of
`QD.Persist.Setup.column_good`, one for each tested pair `(F, k)` (`colIndex`), on the window of `k` (`colWindow`), with the drift
and bracket coefficients of `column_ok`, `K = C_max R^{201} Υ`, `Υ = (2√|C_d| + 2) L^{-1/50}`, and the variance cut
`v = C_max M⁻¹ R^{10} · 2L^{-0.0099} h² 𝟙_{h ≤ n}`; the jumps are those of (P3) (none for the continuation); the count is
`|colIndex| · 2|Λ||N|(|T| + 1) ≤ exp(412 M L^{10⁻⁶})`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- A sum of absolute values over a subset, termwise equal to a bounded one. -/
lemma sum_abs_le_of_eq {s s' : Finset ℝ≥0} {f g : ℝ≥0 → ℝ} {c : ℝ} (hfg : ∀ u ∈ s, f u = g u) (hss : s ⊆ s')
    (h : ∑ u ∈ s', |g u| ≤ c) : ∑ u ∈ s, |f u| ≤ c := by
  rw [Finset.sum_congr rfl fun u hu => by rw [hfg u hu]]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hss fun _ _ _ => abs_nonneg _).trans h

/-- **The number of tested pairs times the number of pieces**: at most `exp(7u)`. -/
lemma col_mcount {cont : Bool} {Ic Tc qstar qmaxIn : ℕ} {u X Kc : ℝ} (hu1 : 1 ≤ u)
    (hKc : Kc + ((qstar : ℝ) + 1) ^ 3 ≤ u) (hKc0 : 0 ≤ Kc) (hlogu : X + 1 ≤ u) (hX0 : 0 ≤ X)
    (hc : cont = true → (Ic : ℝ) ≤ Kc ∧ Tc = 0)
    (hj : cont = false → (Ic : ℝ) ≤ ((qmaxIn : ℝ) + 1) ^ 3 ∧ (qmaxIn : ℝ) - qstar ≤ X ∧ (Tc : ℝ) ≤ X) :
    (Ic : ℝ) * ((Tc : ℝ) + 1) ≤ Real.exp (7 * u) := by
  have hu7 : u ^ 7 ≤ Real.exp (7 * u) := by
    have : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc u ^ 7 ≤ Real.exp u ^ 7 := pow_le_pow_left₀ (by linarith) this 7
      _ = Real.exp (7 * u) := by rw [← Real.exp_nat_mul]; norm_num
  refine le_trans ?_ hu7
  have hq0 : (0 : ℝ) ≤ qstar := Nat.cast_nonneg _
  have hq3 : (qstar : ℝ) + 1 ≤ u :=
    (le_self_pow₀ (by linarith) (by norm_num : 3 ≠ 0)).trans ((le_add_of_nonneg_left hKc0).trans hKc)
  cases cont
  · obtain ⟨hI, e1, hT⟩ := hj rfl
    have hq1 : (qmaxIn : ℝ) + 1 ≤ u ^ 2 := by
      calc (qmaxIn : ℝ) + 1 ≤ ((qstar : ℝ) + 1) * (X + 1) := by nlinarith
        _ ≤ u * u := mul_le_mul hq3 hlogu (by positivity) (by linarith)
        _ = u ^ 2 := by ring
    have hT1 : (Tc : ℝ) + 1 ≤ u := by linarith
    calc (Ic : ℝ) * ((Tc : ℝ) + 1) ≤ (u ^ 2) ^ 3 * u :=
          mul_le_mul (hI.trans (pow_le_pow_left₀ (by positivity) hq1 3)) hT1 (by positivity) (by positivity)
      _ = u ^ 7 := by ring
  · obtain ⟨hI, hT⟩ := hc rfl
    rw [hT, Nat.cast_zero, zero_add, mul_one]
    calc (Ic : ℝ) ≤ Kc := hI
      _ ≤ Kc + ((qstar : ℝ) + 1) ^ 3 := le_add_of_nonneg_right (by positivity)
      _ ≤ u := hKc
      _ ≤ u ^ 7 := le_self_pow₀ hu1 (by norm_num)

/-- **The count of the column events** in `ℝ≥0∞`. -/
lemma col_final {Λ : Finset (Fin 3 → ℤ)} {n M Ic Nc Tc : ℕ} {R L : ℝ} {p : ℝ≥0∞} (hcube : IsCubeOfSide Λ n)
    (hM : 1 ≤ M) (hlogR : Real.log ((n : ℝ) + M) ≤ R) (hRu : R ≤ L ^ (1 / 10 ^ 6 : ℝ))
    (hR2u : R ^ 2 ≤ L ^ (1 / 10 ^ 6 : ℝ)) (h1u : 1 ≤ L ^ (1 / 10 ^ 6 : ℝ)) (hNc : (Nc : ℝ) ≤ Real.exp (400 * M * R ^ 2))
    (hm : (Ic : ℝ) * ((Tc : ℝ) + 1) ≤ Real.exp (7 * L ^ (1 / 10 ^ 6 : ℝ)))
    (hcount : ∀ cnt : ℝ, cnt ≤ Real.exp (412 * M * L ^ (1 / 10 ^ 6 : ℝ)) →
      cnt * (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) ≤ Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4) :
    ((Ic * (2 * Fintype.card Λ * Nc) : ℕ) : ℝ≥0∞) * (((Tc + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * p) ≤
      ENNReal.ofReal (Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4) * p := by
  refine ennreal_count_le ?_ p
  refine hcount _ ?_
  have hcnt := count_le hcube hM hlogR hRu hR2u h1u hNc hm (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  rw [show (405 + 7 : ℝ) = 412 by norm_num] at hcnt
  simp only [Fintype.card_coe]
  push_cast
  calc (Ic : ℝ) * (2 * Λ.card * Nc) * (Tc + 1) = 2 * (Λ.card : ℝ) * Nc * (Ic * ((Tc : ℝ) + 1)) := by ring
    _ ≤ _ := hcnt

/-- **Part `1` of the persistence: the column test.** -/
theorem partsBound_one (hcol : QD.Column.Stmt) (hnets : QD.M2NetsClaim.Stmt) : PartsBound 1 := by
  intro cstar hc0 hc1 a b ha hab hb
  obtain ⟨C, ε₀, Cq, hC, hε₀, hCq, hF⟩ := column_ok hcol hc0 hc1 ha hab hb
  refine ⟨ε₀, hε₀, fun Cw hCw => ?_⟩
  obtain ⟨Cd₀, hF⟩ := hF Cw hCw
  refine ⟨fun q => max 100 (Cd₀ q), fun _ => le_trans (by norm_num) (le_max_left _ _), fun qpol => ?_⟩
  refine ⟨max 1 ⌈64 * C * (1 + Cw) ^ 2 / 3⌉₊, le_max_left _ _, fun Ccor hCcor qstar hqstar Cd further => ?_⟩
  obtain ⟨L₁, hL₁, hF⟩ := hF qpol qstar Cd further
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.1
    ((eventually_part_budget (Cq qstar + (further.map fun F => Cq F.1).sum) ((2 * Real.sqrt |Cd| + 2) ^ 2) Ccor
      412).and ((eventually_col_var (Cq qstar + (further.map fun F => Cq F.1).sum)).and
        (eventually_rpow_ge (a := 1 / 10 ^ 6) (by norm_num)
          ((((further.length + 1) * (qstar + (further.map Prod.fst).sum + 1) ^ 3 : ℕ) : ℝ) + ((qstar : ℝ) + 1) ^ 3))))
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε2 hε2' δ n Λ c M hM hn E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P _ ℱ W H₀ g₀ H' g
    Hpre gpre S z R m G₀ G tests sEx hS hset hcs hjs hP1 hP2 hP3 hstart A hA
  obtain ⟨⟨hL2, hbud⟩, hcv, hKc⟩ := hL₂ L ((le_max_right _ _).trans hL)
  obtain ⟨hdrift, -, hdev, h16, hcount, hRu, hR2u, hlogu, h1u⟩ := hbud ν₀ hν0 hν1
  obtain ⟨⟨-, -, hc, hdeg⟩, hcube, -, hpar, -, hH₀, hpath⟩ := id hset
  obtain ⟨hE, hη, hη1, hs₀, hs₀', hsIF, hsF1, hsFη, -, -, -⟩ := hpar
  have hη0 : (0 : ℝ) ≤ η := hη
  have hFη : η = 0 → (sFin : ℝ) < 1 := hsFη
  have hsIF' : sIn < sFin := by exact_mod_cast hsIF
  have hposF : 0 < 1 - (sFin : ℝ) + η := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hFη h.symm]
  by_cases hex : ∃ ωo, okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax (g₀ ωo) (G₀ ωo)
      (fun t => H' t ωo) (fun t => g t ωo) sIn
  swap
  · calc P (A ∩ _) ≤ P ∅ := measure_mono ?_
      _ = 0 := measure_empty
      _ ≤ _ := by positivity
    rintro ω ⟨-, t, ht1, ht2, -⟩
    have he : sEx ω = sIn := exitTime_eq_of_not_ok hsIF.le fun h => hex ⟨ω, h⟩
    rw [he] at ht2
    exact absurd ht1 (not_lt.2 (by exact_mod_cast ht2))
  obtain ⟨ωo, hok₁⟩ := hex
  obtain ⟨hlogR, hLh, -⟩ := okAt_facts hok₁
  have hL0 : 0 < L := by linarith
  have hR1 : 1 ≤ R := (lengthR_bounds (by linarith) hν0 hν1).1
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨N, hN, hNc⟩ := exists_net hnets M hR1
  have hlogn : Real.log n ≤ R := by
    refine le_trans (Real.log_le_log (by exact_mod_cast hn) ?_) hlogR
    simp
  have h1 : 1 ≤ heightLength (1 - (sIn : ℝ)) η := by linarith
  have hfL : ∀ u : ℝ, sIn ≤ u → u ≤ sFin → L / 2 ≤ heightLength (1 - u) η := fun u hu1 hu2 =>
    hLh.trans (QD.Lib.Moment.heightLength_mono hu1 (by linarith))
  have hLJ : cont = true → L = J := fun h => ((hcs h).1 ωo).1
  have hsJ : cont = true → timeOf J ≤ sIn := fun h => ((hcs h).1 ωo).2.1
  have hCd1 : cont = true → 1 ≤ Cd := fun h => ((hcs h).1 ωo).2.2.2.2.2.2.1
  have hTcont : cont = true → T = ∅ := fun h => ((hcs h).1 ωo).2.2.2.1
  have hqm : cont = false → ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card :=
    fun h => (hjs h).2.2.2.2.2.1
  have hTin : ∀ u ∈ T, sIn < u ∧ u ≤ sFin := hpath.1
  have hTc : (T.card : ℝ) ≤ Ccor * Real.log L := by
    cases hcont : cont
    · exact (hP2 hcont).1
    · rw [hTcont hcont, Finset.card_empty, Nat.cast_zero]
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)
      positivity
  have hunit : ∀ ψ ∈ N, M3.IsUnitVec (WithLp.ofLp ψ) := fun ψ hψ =>
    (isUnitVec_iff_norm _).2 (by simpa using hN.1 ψ hψ)
  have hrates := fun (u : ℝ) (hu1 : (sIn : ℝ) ≤ u) (hu2 : u ≤ sFin) =>
    col_rates (cont := cont) (Cd := Cd) (J := J) (hJ := heightLength (1 - timeOf J) η) hL2 hν0 hν1 hLJ hCd1
      (hfL u hu1 hu2) (fun h => (hf_pos (by linarith [hsJ h])).le) (fun h => QD.Lib.Moment.heightLength_mono ((hsJ h).trans hu1) (by linarith))
  have hdr : (Cq qstar + (further.map fun F => Cq F.1).sum) * R ^ 201 *
      ((2 * Real.sqrt |Cd| + 2) * L ^ (-(1 / 50 : ℝ))) * (2 * R) ≤ 1 / 16 := by
    have h := hdrift 201 (by norm_num)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hsys := fun (ω : Ω) {t : ℝ≥0} (ht1 : sIn ≤ t) (ht2 : t ≤ sFin) =>
    sys_hyps (Cw := Cw) (qpol := qpol) (qmaxIn := qmaxIn) hset (fun h => (hcs h).1) hjs hP1
      (fun h => (le_max_left _ _).trans (hcs h).2.1) ω ht1 ht2
  have hCol := fun (ω : Ω) (t : ℝ≥0) (ht1 : sIn ≤ t) (ht2 : t ≤ sFin) =>
    hF ν₀ hν0 hν1 L ((le_max_left _ _).trans hL) ε₂ hε2 hε2' n Λ hcube c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin cont J
      qmax (H₀ ω) (g₀ ω) (fun t => H' t ω) (fun t => g t ω) t hs₀ hs₀' hsIF' hsF1 hFη ht1 ht2 (hH₀ ω).1
      ((hpath.2.1 t ht1 ht2).2 ω) (hH₀ ω).2 (hsys ω ht1 ht2).1 (hsys ω ht1 ht2).2
  have hCd₀F : ∀ F : Option (ℕ × ℝ), (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) → cont = true →
      Cd₀ (famOrd qstar F) ≤ famConst Cd F := by
    rintro F (rfl | ⟨-, F', hF', rfl⟩) h
    · exact (le_max_right _ _).trans (hcs h).2.1
    · exact (le_max_right _ _).trans ((hcs h).2.2 F' hF')
  have hqk : ∀ q : ℕ, qstar ≤ q → 64 * C * (1 + Cw) ^ 2 / 3 ≤ (q : ℝ) := fun q hq =>
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans (hqstar.trans hq))
  obtain ⟨x₁⟩ := QD.Lib.FContinuationShared.nonempty_of_cube hcube hn
  have hK0 : 0 ≤ (Cq qstar + (further.map fun F => Cq F.1).sum) * R ^ 201 *
      ((2 * Real.sqrt |Cd| + 2) * L ^ (-(1 / 50 : ℝ))) := by
    have := cq_le_sum hCq (cont := cont) (qstar := qstar) (further := further) (Or.inl rfl)
    have := (hCq (famOrd qstar none)).le
    have : 0 ≤ Cq qstar + (further.map fun F => Cq F.1).sum := by linarith
    positivity
  have hK'0 : 0 ≤ (Cq qstar + (further.map fun F => Cq F.1).sum) * (M : ℝ)⁻¹ * R ^ 10 *
      (2 * L ^ (-(99 / 10 ^ 4 : ℝ))) := by
    have := cq_le_sum hCq (cont := cont) (qstar := qstar) (further := further) (Or.inl rfl)
    have := (hCq (famOrd qstar none)).le
    have : 0 ≤ Cq qstar + (further.map fun F => Cq F.1).sum := by linarith
    positivity
  obtain ⟨I, hIdef⟩ : ∃ I, I = colIndex cont qstar qmaxIn
      (if cont then qstar + (further.map Prod.fst).sum else qmaxIn) further := ⟨_, rfl⟩
  -- one tested pair
  have hidx : ∀ i ∈ I, P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
      t ≤ colWindow T qmax (multiIndexAbs i.2) sFin ∧ (cont = false → multiIndexAbs i.2 ≤ qmax t) ∧
      ¬ ColumnK (3 / 4) (heightLength (1 - t) η) S (g₀ ω) (famGamma cont L J Cd η qstar i.1 t) i.2 (G₀ ω) (G t ω)}) ≤
      ((2 * Fintype.card Λ * N.card : ℕ) : ℝ≥0∞) * (((T.card + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A) := by
    rintro ⟨F, k⟩ hi
    rw [hIdef] at hi
    obtain ⟨hFam, hk1, hk2⟩ := of_mem_colIndex hi
    simp only at hFam hk1 hk2 ⊢
    have hkq : qstar ≤ multiIndexAbs k := by
      cases hcont : cont
      · exact (hk2 hcont).1
      · rw [hk1 hcont]
        exact le_famOrd (fun F hF => (((hcs hcont).1 ωo).2.2.2.2.2.2.2 F hF).1) hFam
    obtain ⟨hw1, hw2⟩ := colWindow_bounds (q := multiIndexAbs k) (qmax := qmax) hTin hsIF'
    have hw2' : (colWindow T qmax (multiIndexAbs k) sFin : ℝ) ≤ sFin := by exact_mod_cast hw2
    have hposw : 0 < 1 - (colWindow T qmax (multiIndexAbs k) sFin : ℝ) + η := by linarith
    have hktest : ∀ t : ℝ≥0, t < colWindow T qmax (multiIndexAbs k) sFin → cont = false →
        qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t := fun t ht h =>
      ⟨(hk2 h).1, le_qmax_of_lt (hqm h) (hk2 h).2 ht⟩
    obtain ⟨hpos₁, hrate₁, -, -⟩ := hCol ωo sIn le_rfl hsIF'.le hok₁ F hFam k hk1
      (fun h => ⟨(hk2 h).1, by rw [qmax_sIn (hqm h) hTin]; exact (hk2 h).2⟩) (hCd₀F F hFam) false x₁ _
      (QD.Lib.isUnitVec_single (M := M) ⟨0, hM⟩)
    have hU₁ := pos_of_mul_pos_right (hpos₁ sIn le_rfl hsIF.le) (by positivity)
    have hξr := pos_mono_of_rate
      (ξ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) ^ 2 * heightLength (1 - u) η ^ 2) hU₁
      (fun u _ _ => mul_comm _ _) hpos₁
      (r := fun u => 3 / 4 * (multiIndexAbs k : ℝ) * (if cont then heightLength (1 - u) η
        else heightLength (1 - u) 0) ^ 2 + heightLength (1 - u) η ^ 2) (fun u => by positivity)
      (fun t₁ t₂ ha hb hc => (hrate₁ t₁ t₂ ha hb hc).2)
    have hvf := varCut_facts (a := sIn) hn (by exact_mod_cast hw1.le) hposw hK'0 hlogn h1 (hcv ν₀ hν0 hν1 M hM)
    refine (hS.column_good hw1 hw2 hnets (ε := 1 / (100 * R ^ 2)) (by positivity) (mesh_mul_sq hR1) hR1 hN F k
      hS.measurable_weightField hA
      (B := fun u => C * (1 + Cw) ^ 2 * (if cont then heightLength (1 - u) η else heightLength (1 - u) 0) ^ 2 +
        Cq (famOrd qstar F) * R ^ 201 * (if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J
          (heightLength (1 - u) η) (heightLength (1 - timeOf J) η)) (heightLength (1 - u) η) else M4.upsilonJump L) *
          (if cont then M4.fCont (heightLength (1 - u) η) else M4.fJump L) * heightLength (1 - u) η ^ 2)
      (Bv := fun u => Cq (famOrd qstar F) * (M : ℝ)⁻¹ * R ^ 10 *
        (if cont then M4.bCont J (heightLength (1 - u) η) else M4.bJump L) *
        (if cont then M4.fCont (heightLength (1 - u) η) else M4.fJump L) * heightLength (1 - u) η ^ 2)
      (v := fun s => if heightLength (1 - s) η ≤ n then (Cq qstar + (further.map fun F => Cq F.1).sum) *
        (M : ℝ)⁻¹ * R ^ 10 * (2 * L ^ (-(99 / 10 ^ 4 : ℝ))) * heightLength (1 - s) η ^ 2 else 0)
      hK0 (budgetV_pos hM hL0) (budgetX_pos hL0) (h16 M hM) (fun t => cont = false → multiIndexAbs k ≤ qmax t)
      (fun x₀ ψ _ => hS.measurable_testU x₀ ψ.ofLp)
      (fun u hu1 hu2 => hξr.1 u (by exact_mod_cast hu1) (by exact_mod_cast hu2.trans hw2))
      (fun u u' hu1 hu2 hu3 => hξr.2 u u' (by exact_mod_cast hu1) (by exact_mod_cast hu2)
        (by exact_mod_cast hu3.trans hw2)) ?_ ?_ ?_ hvf.1 hvf.2.1 hvf.2.2 ?_ ?_ ?_).trans ?_
    · -- Lemma 8.19 where the bounds hold
      intro adj x₀ ψ hψ ω t ht1 ht2 hok
      obtain ⟨p1, p2, p3, p4⟩ := hCol ω t ht1 (ht2.le.trans hw2) hok F hFam k hk1 (hktest t ht2) (hCd₀F F hFam) adj x₀
        ψ.ofLp (hunit ψ hψ)
      exact ⟨fun u hu1 hu2 => p1 u hu1 (hu2.trans hw2'), fun t₁ t₂ h₁ h₂ h₃ => p2 t₁ t₂ h₁ h₂ (h₃.trans hw2'), p3, p4⟩
    · -- Step 1 ((8.31))
      intro u hu1 hu2
      have hr := hrates u hu1 (hu2.trans hw2')
      exact column_margin (hqk _ hkq) (hCq _).le (cq_le_sum hCq hFam) hR0 hr.1 hr.2.1
    · -- the variance where `h ≤ n`
      intro u hu1 hu2 hu3
      simp only [hu3, ↓reduceIte]
      have hr := hrates u hu1 (hu2.trans hw2')
      exact column_var_le (hCq _).le (cq_le_sum hCq hFam) (by positivity) hR0 hr.2.2.1 hr.2.2.2
    · -- the start
      intro ω _
      exact testPart_one_col (tests_iff_parts.1 (hstart ω) 1) F hFam k hk1
        (fun h => ⟨(hk2 h).1, by rw [qmax_sIn (hqm h) hTin]; exact (hk2 h).2⟩)
    · -- the jumps: (P3), none for the continuation
      intro ω t ht1 ht2 _ hQ adj x₀ ψ hψ
      cases hcont : cont
      · have hFn : F = none := by
          rcases hFam with h | ⟨h, -⟩
          · exact h
          · exact absurd (hcont ▸ h) (by decide)
        subst hFn
        have hU : 0 < M4.testU (G₀ ω) x₀ ψ.ofLp :=
          testU_pos_of_ok (QD.Lib.RegularStop.ok_of_lt_exitTime le_rfl (lt_of_lt_of_le (NNReal.coe_lt_coe.2 ht1) ht2)) (by linarith) x₀
            (hN.1 ψ hψ)
        refine sum_abs_le_of_eq (fun u _ => ?_) ?_ (hP3 hcont ω adj x₀ ψ.ofLp (hunit ψ hψ) k).2.1
        · simp only
          rw [normColumn_eq adj _ _ _ _ x₀ _ _ k _ hU, normColumn_eq adj _ _ _ _ x₀ _ _ k _ hU]
          rfl
        · intro u hu
          simp only [Finset.mem_filter] at hu ⊢
          exact ⟨⟨hu.1.1, le_trans (by exact_mod_cast hu.2) ht2⟩, (hk2 hcont).1,
            (hQ hcont).trans (qmax_anti (hqm hcont) hu.2)⟩
      · rw [hTcont hcont]
        simp
    · -- the error terms
      intro ω t ht1 ht2 _ _
      exact int_err_le hn (fun s hs => (okAt_facts hs).2.2) hlogn h1 hposF hK0 hdr (budgetX_pos hL0).le hdev
        ((Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hTc) (by exact_mod_cast ht1) ht2
    · gcongr
      exact Finset.filter_subset _ _
  -- the cover
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
      ¬ TestPart 1 (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L η t sIn sFin qpol qstar Cd further (qmax t)} ⊆
      ⋃ i ∈ I, A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
        t ≤ colWindow T qmax (multiIndexAbs i.2) sFin ∧ (cont = false → multiIndexAbs i.2 ≤ qmax t) ∧
        ¬ ColumnK (3 / 4) (heightLength (1 - t) η) S (g₀ ω) (famGamma cont L J Cd η qstar i.1 t) i.2 (G₀ ω)
          (G t ω)} := by
    rintro ω ⟨hωA, t, ht1, ht2, ht3⟩
    obtain ⟨F, k, hFam, hk1, hk2, hcolk⟩ := not_testPart_one ht3
    have htF : t ≤ sFin := by exact_mod_cast ht2.trans QD.Lib.RegularStop.exitTime_le
    have hQ : multiIndexAbs k ≤ (if cont then qstar + (further.map Prod.fst).sum else qmaxIn) := by
      cases hcont : cont
      · exact (hk2 hcont).2.trans (qmax_le_in (hqm hcont) t)
      · exact (hk1 hcont).le.trans (famOrd_le_sum hFam)
    have hwin : t ≤ colWindow T qmax (multiIndexAbs k) sFin := by
      cases hcont : cont
      · exact le_colWindow (hqm hcont) htF (hk2 hcont).2
      · rw [hTcont hcont, colWindow_empty]
        exact htF
    refine Set.mem_iUnion₂.2 ⟨(F, k), ?_, hωA, t, ht1, ht2, hwin, fun h => (hk2 h).2, hcolk⟩
    rw [hIdef]
    exact mem_colIndex hFam hk1 (fun h => ⟨(hk2 h).1, (hk2 h).2.trans (qmax_le_in (hqm h) t)⟩) hQ
  -- the count
  have hmcount : (I.card : ℝ) * ((T.card : ℝ) + 1) ≤ Real.exp (7 * L ^ (1 / 10 ^ 6 : ℝ)) := by
    refine col_mcount (cont := cont) (qmaxIn := qmaxIn) h1u hKc (by positivity) hlogu
      (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (fun h => ⟨?_, by rw [hTcont h, Finset.card_empty]⟩)
      (fun h => ⟨?_, (hP2 h).2.1, (hP2 h).1⟩)
    · rw [hIdef, h]
      exact_mod_cast colIndex_card_le true qstar qmaxIn (qstar + (further.map Prod.fst).sum) further
    · rw [hIdef, h]
      exact_mod_cast colIndex_card_le_jump qstar qmaxIn qmaxIn further
  calc P (A ∩ _) ≤ P (⋃ i ∈ I, A ∩ _) := measure_mono hsub
    _ ≤ ∑ i ∈ I, P (A ∩ _) := measure_biUnion_finset_le I _
    _ ≤ ∑ _i ∈ I, ((2 * Fintype.card Λ * N.card : ℕ) : ℝ≥0∞) * (((T.card + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A) := Finset.sum_le_sum hidx
    _ = ((I.card * (2 * Fintype.card Λ * N.card) : ℕ) : ℝ≥0∞) * (((T.card + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) * P A) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ ENNReal.ofReal (Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4) * P A :=
      col_final hcube hM hlogR hRu hR2u h1u hNc hmcount (hcount M hM)

end QD.Persist
