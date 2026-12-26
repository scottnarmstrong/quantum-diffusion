module

public import QD.Proofs.Persist.Part0Margin
public import QD.Proofs.Persist.SetupMeas
public import QD.Proofs.Persist.P3Jumps
public import QD.Lib.ColumnWeight
public import QD.Proofs.Persist.OkStart

/-!
# Persistence, part `0`: the fourth-power test

Proposition 8.11 (Steps 1-4 for the fourth-power test). **`partsBound_zero`**:
`QD.Persist.PartsBound 0`, from Lemma 8.17 (`QD.Persist.fourth_ok`) and the nets of `M2NetsClaim`. Constants:
`ε₂₀ = min(ε₂₀(fourth_ok), 3/(256C))`, `Cfam₀ q = max(100, (256C(1 + C_w)/3)^{5/2})`, `q_*₀ = 1`, and `L₀` from `fourth_ok` and
`QD.Persist.eventually_part_budget C (2|C_d| + 1) C_cor 406`. If no path has the bounds at `s_in`, the event is empty; otherwise a
path `ωo` gives `log(n + M) ≤ R` and `h(s_in) ≥ L/2`, and `QD.Persist.Setup.fourth_good` applies with the mesh `1/(100R²)`,
`x = budgetX L`, `V = budgetV M L`, the drift coefficient of `fourth_ok`, `K = C R^{155} Υ`, `Υ = √D L^{-1/50}`, the variance cut
`v = C R M⁻¹ Υ h² 𝟙_{h ≤ n}`; the normalization `ξ` is positive and nondecreasing by the rate of `fourth_ok` at `ωo`; the jumps
are those of (P3) (none for the continuation); the count is `2|Λ||N|(|T| + 1) ≤ exp(406 M L^{10⁻⁶})`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- **Part `0` of the persistence: the fourth-power test.** -/
theorem partsBound_zero (hfour : QD.Fourth.Stmt) (hnets : QD.M2NetsClaim.Stmt) : PartsBound 0 := by
  intro cstar hc0 hc1 a b ha hab hb
  obtain ⟨C, ε₀, hC, hε₀, hF⟩ := fourth_ok hfour hc0 hc1 ha hab hb
  refine ⟨min ε₀ (3 / (256 * C)), lt_min hε₀ (by positivity), fun Cw hCw => ?_⟩
  refine ⟨fun _ => max 100 ((256 * C * (1 + Cw) / 3) ^ (5 / 2 : ℝ)), fun _ => le_trans (by norm_num) (le_max_left _ _),
    fun qpol => ⟨1, le_rfl, fun Ccor hCcor qstar _ Cd further => ?_⟩⟩
  obtain ⟨L₁, hL₁, hF⟩ := hF Cw hCw qpol qstar Cd further
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.1 (eventually_part_budget C (2 * |Cd| + 1) Ccor 406)
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε2 hε2' δ n Λ c M hM hn E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P _ ℱ W H₀ g₀ H' g
    Hpre gpre S z R m G₀ G tests sEx hS hset hcs hjs hP1 hP2 hP3 hstart A hA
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
  obtain ⟨hL2, hbud⟩ := hL₂ L ((le_max_right _ _).trans hL)
  obtain ⟨hdrift, hvar, hdev, h16, hcount, hRu, hR2u, hlogu, h1u⟩ := hbud ν₀ hν0 hν1
  have hL0 : 0 < L := by linarith
  have hR1 : 1 ≤ R := (lengthR_bounds (by linarith) hν0 hν1).1
  obtain ⟨N, hN, hNc⟩ := exists_net hnets M hR1
  have hlogn : Real.log n ≤ R := by
    refine le_trans (Real.log_le_log (by exact_mod_cast hn) ?_) hlogR
    simp
  have h1 : 1 ≤ heightLength (1 - (sIn : ℝ)) η := by linarith
  have hfL : ∀ u : ℝ, sIn ≤ u → u ≤ sFin → L / 2 ≤ heightLength (1 - u) η := fun u hu1 hu2 =>
    hLh.trans (QD.Lib.Moment.heightLength_mono hu1 (by linarith))
  set Υ := Real.sqrt (2 * |Cd| + 1) * L ^ (-(1 / 50 : ℝ)) with hΥ
  have hυ : ∀ u : ℝ, sIn ≤ u → u ≤ sFin →
      let υ := if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - u) η)
        (heightLength (1 - timeOf J) η)) (heightLength (1 - u) η) else M4.upsilonJump L
      0 ≤ υ ∧ υ ^ (1 / 2 : ℝ) ≤ Υ := fun u hu1 hu2 =>
    upsilon_half_le hL2 hν0 hν1 (fun h => ((hcs h).1 ωo).1) (fun h => ((hcs h).1 ωo).2.2.2.2.2.2.1) (hfL u hu1 hu2)
      (fun h => (hf_pos (by linarith [((hcs h).1 ωo).2.1])).le)
      (fun h => QD.Lib.Moment.heightLength_mono (((hcs h).1 ωo).2.1.trans hu1) (by linarith))
  have hsys := fun (ω : Ω) {t : ℝ≥0} (ht1 : sIn ≤ t) (ht2 : t ≤ sFin) =>
    sys_hyps (Cw := Cw) (qpol := qpol) (qmaxIn := qmaxIn) hset (fun h => (hcs h).1) hjs hP1
      (fun h => (le_max_left _ _).trans (hcs h).2.1) ω ht1 ht2
  have hF4 := fun (ω : Ω) (t : ℝ≥0) (ht1 : sIn ≤ t) (ht2 : t ≤ sFin) =>
    hF ν₀ hν0 hν1 L ((le_max_left _ _).trans hL) ε₂ hε2 (hε2'.trans (min_le_left _ _)) n Λ hcube c hc hdeg M hM E η
      hE hη hη1 s₀ sIn sFin cont J qmax (H₀ ω) (g₀ ω) (fun t => H' t ω) (fun t => g t ω) t hs₀ hs₀' hsIF' hsF1 hFη
      ht1 ht2 (hH₀ ω).1 ((hpath.2.1 t ht1 ht2).2 ω) (hH₀ ω).2 (hsys ω ht1 ht2).1 (hsys ω ht1 ht2).2
  -- the normalization `ξ`, from the rate at `ωo`
  obtain ⟨x₁⟩ := QD.Lib.FContinuationShared.nonempty_of_cube hcube hn
  obtain ⟨hpos₁, hrate₁, -, -⟩ := hF4 ωo sIn le_rfl hsIF'.le hok₁ false x₁ _
    (QD.Lib.isUnitVec_single (M := M) ⟨0, hM⟩)
  have hξr := pos_mono_of_rate (fourthCn_pos cont _) (fun u hu1 hu2 => threshold_eq cont (hpos₁ u hu1 hu2)) hpos₁
    (r := fun u => 3 / 8 * heightLength (1 - u) η ^ 2) (fun u => by positivity)
    (fun t₁ t₂ ha hb hc => (hrate₁ t₁ t₂ ha hb hc).2)
  have hK0 : 0 ≤ C * R ^ 155 * Υ := by positivity
  have hK'0 : 0 ≤ C * R * (M : ℝ)⁻¹ * Υ := by positivity
  have hvf := varCut_facts hn hsIF.le hposF hK'0 hlogn h1 (hvar M hM)
  have hTc : (T.card : ℝ) ≤ Ccor * Real.log L := by
    cases hcont : cont
    · exact (hP2 hcont).1
    · rw [((hcs hcont).1 ωo).2.2.2.1, Finset.card_empty, Nat.cast_zero]
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)
      positivity
  have hunit : ∀ ψ ∈ N, M3.IsUnitVec (WithLp.ofLp ψ) := fun ψ hψ =>
    (isUnitVec_iff_norm _).2 (by simpa using hN.1 ψ hψ)
  refine (measure_mono (t := A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
      ¬ FourthAll (3 / 4) (fourthThr cont L (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - t) η)
        (heightLength (1 - timeOf J) η)) (heightLength (1 - t) η)) (G₀ ω) (G t ω)}) ?_).trans ?_
  · rintro ω ⟨hωA, t, ht1, ht2, ht3⟩
    exact ⟨hωA, t, ht1, ht2, fun h => ht3 (testPart_zero_iff.2 h)⟩
  refine (hS.fourth_good hsIF' hnets (ε := 1 / (100 * R ^ 2)) (by positivity) (mesh_mul_sq hR1) hR1 hN hA
    (B := fun u => C * ε₂ * heightLength (1 - u) η ^ 2 + (if cont then C * (1 + Cw) *
        (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - u) η) (heightLength (1 - timeOf J) η) /
          heightLength (1 - u) η) ^ (-(2 / 5 : ℝ)) * heightLength (1 - u) η ^ 2 else 0) +
      C * R ^ 155 * (if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - u) η)
        (heightLength (1 - timeOf J) η)) (heightLength (1 - u) η) else M4.upsilonJump L) ^ (1 / 2 : ℝ) *
          heightLength (1 - u) η ^ 2)
    (Bv := fun u => C * R * (M : ℝ)⁻¹ * (if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J
        (heightLength (1 - u) η) (heightLength (1 - timeOf J) η)) (heightLength (1 - u) η) else M4.upsilonJump L) ^
          (1 / 2 : ℝ) * heightLength (1 - u) η ^ 2)
    (v := fun s => if heightLength (1 - s) η ≤ n then C * R * (M : ℝ)⁻¹ * Υ * heightLength (1 - s) η ^ 2 else 0)
    hK0 (budgetV_pos hM hL0) (budgetX_pos hL0) (h16 M hM) (fun x₀ ψ _ => hS.measurable_testU x₀ ψ.ofLp)
    (fun u hu1 hu2 => hξr.1 u (by exact_mod_cast hu1) (by exact_mod_cast hu2))
    (fun u u' hu1 hu2 hu3 => hξr.2 u u' (by exact_mod_cast hu1) (by exact_mod_cast hu2) (by exact_mod_cast hu3))
    (fun adj x₀ ψ hψ ω t ht1 ht2 hok => hF4 ω t ht1 ht2 hok adj x₀ ψ.ofLp (hunit ψ hψ)) ?_ ?_ hvf.1 hvf.2.1 hvf.2.2
    (fun ω _ => testPart_zero_iff.1 (tests_iff_parts.1 (hstart ω) 0)) ?_ ?_).trans ?_
  · -- Step 1 ((8.31))
    intro u hu1 hu2
    exact fourth_margin cont hC (hε2'.trans (min_le_right _ _)) hCw (fun h => (le_max_right _ _).trans (hcs h).2.1)
      (fun _ => le_familyLength (hf_pos (by linarith)).le) (hf_pos (by linarith)) (by positivity) (hυ u hu1 hu2).2
  · -- the variance where `h ≤ n`
    intro u hu1 hu2 hu3
    simp only [hu3, ↓reduceIte]
    have := (hυ u hu1 hu2).2
    have : 0 ≤ C * R * (M : ℝ)⁻¹ := by positivity
    gcongr
  · -- the jumps: (P3), none for the continuation
    intro ω t _ ht2 adj x₀ ψ hψ
    cases hcont : cont
    · have hP := (hP3 hcont ω adj x₀ ψ.ofLp (hunit ψ hψ) (Pi.single 0 qstar)).1
      simp only [normFourth_eq]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _) hP
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      have hu' := (hpath.1 u hu.1)
      refine ⟨⟨hu.1, le_trans (by exact_mod_cast hu.2) ht2⟩, (multiIndexAbs_single qstar).ge, ?_⟩
      rw [multiIndexAbs_single]
      exact ((hsys ωo hu'.1.le hu'.2).2 hcont).2.2.2.2.2
    · rw [((hcs hcont).1 ωo).2.2.2.1]
      simp
  · -- the error terms
    intro ω t ht1 ht2
    exact int_err_le hn (fun s hs => (okAt_facts hs).2.2) hlogn h1 hposF hK0 (hdrift 155 (by norm_num))
      (budgetX_pos hL0).le hdev hTc (by exact_mod_cast ht1) ht2
  · -- the count
    refine ennreal_count_le ?_ (P A)
    refine hcount M hM _ ?_
    have hm : (T.card : ℝ) + 1 ≤ Real.exp (1 * L ^ (1 / 10 ^ 6 : ℝ)) := by
      rw [one_mul]
      have := Real.add_one_le_exp (L ^ (1 / 10 ^ 6 : ℝ))
      linarith only [hTc, hlogu, this]
    have hcnt := count_le hcube hM hlogR hRu hR2u h1u hNc hm zero_le_one
      (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
    have e : (405 + 1 : ℝ) = 406 := by norm_num
    rw [e] at hcnt
    simp only [Fintype.card_coe]
    push_cast
    exact hcnt

end QD.Persist
