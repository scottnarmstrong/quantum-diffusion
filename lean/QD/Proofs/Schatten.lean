module

public import QD.Proofs.Schatten.Bridge
public import QD.Proofs.Schatten.Final
public import QD.Proofs.Schatten.Rates
public import QD.Statements.M4.Schatten
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Drift
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.M4Columns
public import QD.Statements.M4.Operator
public import QD.Statements.M4.Weighted
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M4.M4InputsClaim
public import QD.Statements.M4.M4RankClaim
public import QD.Statements.M4.M4RatesClaim
public import QD.Statements.M4.M4WjClaim
public import QD.Statements.Background.ItoFormula
public import QD.Lib.ColumnWeight
public import QD.Lib.Walk
public import QD.Lib.ResolventDrift

/-!
# Lemma 8.18: the Schatten test

Proof.
-/

public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm QD.Lib.SiteFacts

/-- **Lemma 8.18** from its inputs. -/
theorem proof : QD.M2Bracket.Stmt → QD.M2Ito.Stmt → QD.M2Schatten.Stmt → QD.M3Drift.Stmt → QD.M4Coefficients.Stmt →
    QD.M4Columns.Stmt → QD.Operator.Stmt → QD.Weighted.Stmt → QD.Orbitalbounds.Stmt → QD.M4DriftClaim.Stmt →
    QD.M4InputsClaim.Stmt → QD.M4RankClaim.Stmt → QD.M4RatesClaim.Stmt → QD.M4WjClaim.Stmt →
    QD.SchattenInequalities.Stmt → QD.ItoFormula.Stmt → QD.Schatten.Stmt := by
  intro hBr _ hMS _ hCoef _ hOp _ hOrb hDr hIn hRk hRt hWj hSI _ cstar hcs hcs' a b ha hab hb
  obtain ⟨_, C₀, εin, _, hC₀, hεin, hInp⟩ := hIn cstar hcs hcs' a b ha hab hb
  obtain ⟨Cb, hCb, hBrk⟩ := hBr C₀ hC₀
  obtain ⟨cC, hcC, hOp1⟩ := hOp
  obtain ⟨Cop, hCop, hOpq⟩ := hOp1 cstar hcs hcs' a b ha hab hb
  obtain ⟨CqC, hCqC, hCoefB⟩ := hCoef
  obtain ⟨_, Ldr, εdr, _, hLdr, hεdr, hDrift⟩ := hDr cstar hcs hcs' a b ha hab hb
  choose Cq' hCq'0 hCq' using fun q : ℕ => hDrift (CqC q + 28) (by linarith [hCqC q])
  obtain ⟨Lrk, hLrk, hRank⟩ := hRk cstar hcs hcs' a b ha hab hb
  refine ⟨1, min εin εdr, fun q => 2 * Cq' q + 100 * Cb * (Cop q * CqC q + 1) ^ 2, one_pos, lt_min hεin hεdr,
    fun q => by have := hCq'0 q; positivity, ?_⟩
  intro CF hCF Cw hCw
  refine ⟨CF * (6 * √(24 * Cb * (1 + Cw)) + 1) ^ 2, by positivity, ?_⟩
  intro qpol qstar Cd fo fc
  obtain ⟨Lop, hLop, hOpL⟩ := hOpq qpol qstar fo
  obtain ⟨Lwj, hLwj, hWjL⟩ := hWj cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  obtain ⟨Lorb, hLorb, hOrbL⟩ := hOrb cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  set κ := √(24 * Cb * (1 + Cw)) with hκ
  set Ka : ℕ → ℝ := fun q => √(6 * Cb) * (6 * (Cop q + 1)) * CqC q with hKa
  set Kb : ℕ → ℝ := fun q => 4 * (2 * κ * (6 * Cop q) * CqC q) with hKb
  set Lq : ℕ → ℝ := fun q => 64 * Ka q ^ 2 + 2 * Kb q ^ ((q : ℝ) * 10 ^ 5 / 9) + farConst q Cb cC + 28 * CqC q
    with hLq
  have hKa0 : ∀ q, 0 ≤ Ka q := fun q => by have := hCop q; have := hCqC q; positivity
  have hKb0 : ∀ q, 0 ≤ Kb q := fun q => by have := hCop q; have := hCqC q; positivity
  have hfar0 : ∀ q : ℕ, 0 ≤ farConst q Cb cC := fun q => by
    unfold farConst
    have := le_max_left 0 (Real.log (16 * (567 * 4096 * 384 / cC ^ 4)))
    positivity
  have hLq0 : ∀ q, 0 ≤ Lq q := fun q => by
    have := hfar0 q
    have := hCqC q
    have := Real.rpow_nonneg (hKb0 q) ((q : ℝ) * 10 ^ 5 / 9)
    positivity
  have hsum0 : 0 ≤ ((qstar :: fo).map Lq).sum := List.sum_nonneg (by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
    exact hLq0 q)
  refine ⟨Lrk + Lop + Lwj + Lorb + Ldr + ((qstar :: fo).map Lq).sum, by linarith, ?_⟩
  intro ν₀ hν₀ hν₀' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2
    H₀ H' g₀ g hH₀ hH' hg₀ hg cont J qmax further hfc hcont hjump S z R G₀ G hf htf h ht hJ hdf hd ff fF υ Fams γf
    ordOf tk h₀ 𝒦 tests basic ε₂ hε₂ hε₂' m hP1 hbasic hev hmom hjw htests F hF k hk adj ori G' Nf Df Λ' hΛ' left Pl Pr
    B Ξ DΦ forcing
  -- the length `L`
  have hLrkL : Lrk ≤ L := by linarith
  have hLopL : Lop ≤ L := by linarith
  have hLwjL : Lwj ≤ L := by linarith
  have hLorbL : Lorb ≤ L := by linarith
  have hLdrL : Ldr ≤ L := by linarith
  have hLqL : ∀ q ∈ qstar :: fo, Lq q ≤ L := fun q hq => (le_sum_map_of_mem hLq0 hq).trans (by linarith)
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hR1, hR4, hR2⟩ := lengthR_facts hL1 hν₀ hν₀'
  change 1 ≤ R at hR1
  change R ^ 4 ≤ L at hR4
  change R ^ 2 ≤ L at hR2
  have hR0 : 0 < R := by linarith
  -- the walk
  have hS0 : ∀ x y, 0 ≤ S x y := fun x y => QD.Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg x y
  have hrow : ∀ x, ∑ y, S x y = 1 := fun x => QD.Lib.Walk.walkMatrix_row_sum x
  have hcol : ∀ y, ∑ x, S x y = 1 := fun y => by
    simp only [S, fun x => QD.Lib.Walk.walkMatrix_symm (cf := c) x y]
    exact QD.Lib.Walk.walkMatrix_row_sum y
  -- the lengths `h`, `h̃`
  have hpos : ∀ t, t ≤ sFin → 0 < (1 - t) + η := by
    intro t ht'
    rcases hη.eq_or_lt with h0 | h0
    · have := hη0 h0.symm
      linarith
    · linarith
  have hh0 : 0 < h := heightLength_pos (hpos s hs2)
  obtain ⟨hlogR, hLh, hG0b⟩ := hbasic.1
  have hh1 : 1 ≤ h := by linarith
  have hht : h ≤ ht := by
    change heightLength (1 - s) η ≤ (if cont then heightLength (1 - s) η else heightLength (1 - s) 0)
    split_ifs with hcc
    · exact le_rfl
    · have hsF' := (hjump (by simpa using hcc)).2.1
      exact heightLength_le_zero (by linarith) hη
  obtain ⟨hblk, hImg, htwo, hgap, hhn, _⟩ := hev
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := hh1.trans hhn
    exact_mod_cast this
  -- the weights
  have hg₀b : ∀ x, R⁻¹ ≤ (g₀ x).im ∧ (g₀ x).im ≤ R :=
    im_g_bounds hM (trace_field_eq hg₀) (fun x => ⟨(hG0b x).1, (hG0b x).2.1⟩)
  have hW := weight_bounds S hS0 hrow g₀ hg₀b
  -- the threshold `𝖿`
  have hfF : (L / 2) ^ (1 / 10 ^ 4 : ℝ) ≤ fF ∧ 1 ≤ fF ∧ (cont = false → fF ≤ L) := by
    change _ ≤ (if cont then M4.fCont h else M4.fJump L) ∧ 1 ≤ (if cont then M4.fCont h else M4.fJump L) ∧
      (cont = false → (if cont then M4.fCont h else M4.fJump L) ≤ L)
    split_ifs with hcc
    · exact ⟨Real.rpow_le_rpow (by positivity) hLh (by positivity), Real.one_le_rpow hh1 (by positivity),
        fun h' => by simp [h'] at hcc⟩
    · refine ⟨Real.rpow_le_rpow (by positivity) (by linarith) (by positivity), Real.one_le_rpow hL1 (by positivity),
        fun _ => ?_⟩
      calc M4.fJump L ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
  obtain ⟨hfL, hf1, hfLj⟩ := hfF
  have hf0 : 0 < fF := by linarith

  have hs01 : 0 ≤ s := by linarith
  have hs11 : s ≤ 1 := hs2.trans hsF1
  -- the orders
  have hqs : 1 ≤ qstar := by
    by_cases hcc : cont = true
    · exact (hcont hcc).2.2.2.2.2.1
    · exact (hjump (by simpa using hcc)).2.2.2.2.1
  have hqpol : 1 ≤ qpol := by
    by_cases hcc : cont = true
    · rw [(hcont hcc).2.2.2.1]
      norm_num
    · exact (hjump (by simpa using hcc)).2.2.1
  have hk' : (if cont then multiIndexAbs k = ordOf F else qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax) := hk
  have hFn : cont = false → F = none := by
    intro hcf
    rcases hF with h1 | ⟨hcc, _⟩
    · exact h1
    · simp [hcf] at hcc
  have hord : 1 ≤ ordOf F ∧ ordOf F ∈ qstar :: fo := by
    rcases hF with h1 | ⟨hcc, F', hF', h1⟩
    · subst h1
      exact ⟨hqs, List.mem_cons_self⟩
    · subst h1
      have h2 := (hcont hcc).2.2.2.2.2.2.2 F' hF'
      exact ⟨hqs.trans h2.1, List.mem_cons_of_mem _ (List.of_mem_zip hF').1⟩
  set q := ordOf F with hq
  have hqk : q ≤ multiIndexAbs k := by
    by_cases hcc : cont = true
    · simp only [hcc, ite_true] at hk'
      rw [hk']
    · have hcf : cont = false := by simpa using hcc
      simp only [hcf, Bool.false_eq_true, ite_false] at hk'
      rw [hq, hFn hcf]
      exact hk'.1
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mia_eq_zero.2 rfl] at hqk
    omega
  set top : ℕ := if cont then q else qmax with htop
  have hktop : multiIndexAbs k ≤ top := by
    by_cases hcc : cont = true
    · simp only [hcc, ite_true] at hk'
      simp only [htop, hcc, ite_true]
      exact hk'.le
    · have hcf : cont = false := by simpa using hcc
      simp only [hcf, Bool.false_eq_true, ite_false] at hk'
      simp only [htop, hcf, Bool.false_eq_true, ite_false]
      exact hk'.2
  have htopF : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ top →
      multiIndexAbs j ≤ (fun F' : Option (ℕ × ℝ) => match F' with | none => if cont then qstar else qmax | some F'' => F''.1) F := by
    intro j hj
    rcases hF with h1 | ⟨hcc, F', _, h1⟩
    · subst h1
      exact hj
    · subst h1
      simp only [htop, hcc, ite_true] at hj
      exact hj
  -- the denominators
  have hγform : (cont = true ∧ ∃ hd' : ℝ, h ≤ hd' ∧ γf F s = M3.familyDenominators hd') ∨
      (cont = false ∧ F = none ∧ γf F s = M3.jumpDenominators L ht qstar) := by
    rcases hF with h1 | ⟨hcc, F', hF', h1⟩
    · subst h1
      by_cases hcc : cont = true
      · refine Or.inl ⟨hcc, hdf s, QD.Lib.le_familyLength (hcont hcc).2.2.2.2.2.2.1 hh0.le, ?_⟩
        change (if cont then _ else _) = _
        simp [hcc]
      · have hcf : cont = false := by simpa using hcc
        refine Or.inr ⟨hcf, rfl, ?_⟩
        change (if cont then _ else _) = _
        simp [hcf]
        rfl
    · subst h1
      have h2 := (hcont hcc).2.2.2.2.2.2.2 F' hF'
      exact Or.inl ⟨hcc, _, QD.Lib.le_familyLength ((hcont hcc).2.2.2.2.2.2.1.trans h2.2) hh0.le, rfl⟩
  set γ := γf F s with hγdef
  have hγfacts : (∀ n, 1 ≤ γ n) ∧ γ 0 = 1 ∧ (∀ n, 1 ≤ n → h ≤ γ n) := by
    rcases hγform with ⟨_, hd', hhd, he⟩ | ⟨_, _, he⟩
    · rw [he]
      obtain ⟨h1, h2, _⟩ := QD.Lib.familyDenominators_facts hh1 hhd
      exact ⟨h1, h2, fun n hn => le_familyDenominators hh1 hhd hn⟩
    · rw [he]
      obtain ⟨h1, h2, _⟩ := QD.Lib.jumpDenominators_facts (qstar := qstar) hL1 hh1 hht
      exact ⟨h1, h2, fun n hn => hht.trans (le_jumpDenominators hL1 (hh1.trans hht) hn)⟩
  obtain ⟨hγ1, hγ0, hγh⟩ := hγfacts
  have hγpos : ∀ n, 0 < γ n := fun n => one_pos.trans_le (hγ1 n)
  have hcoef : (∀ k' : Fin 3 → ℕ, multiIndexAbs k' ≤ top → threeS γ k' ≤ CqC q) ∧
      (¬ multiIndexAbs k ≤ q → threeM γ k ≤ CqC q * L ^ (-10 : ℤ)) := by
    rcases hγform with ⟨hcc, hd', hhd, he⟩ | ⟨hcf, hFn', he⟩
    · rw [he]
      refine ⟨fun k' hk'' => ?_, fun hkq => ?_⟩
      · rw [threeS_eq]
        simp only [htop, hcc, ite_true] at hk''
        exact (hCoefB.1 hd' (by linarith) q k' hk'').1
      · simp only [hcc, ite_true] at hk'
        exact absurd hk'.le hkq
    · rw [he]
      have hqq : q = qstar := by rw [hq, hFn']
      simp only [hcf, Bool.false_eq_true, ite_false] at hk'
      refine ⟨fun k' hk'' => ?_, fun hkq => ?_⟩
      · rw [threeS_eq, hqq]
        simp only [htop, hcf, Bool.false_eq_true, ite_false] at hk''
        exact (hCoefB.2 L hL2 ht (by linarith) qstar qmax hqs k' hk'').1
      · rw [threeM_eq, hqq]
        rw [hqq] at hkq
        exact ((hCoefB.2 L hL2 ht (by linarith) qstar qmax hqs k hk'.2).2.2 (by omega)).1
  set W := M4.weightField S g₀ with hWdef

  -- the inputs at this time
  obtain ⟨_, hcard, hgapI⟩ := hInp n Λ hΛ c hc hdeg M hM s hs01 hs11 E η hE hη hη1 (hpos s hs2)
  obtain ⟨hunit, hC0b, hrange⟩ := hgapI H' g hH' hg ε₂ hε₂ (hε₂'.trans (min_le_left _ _)) htwo hgap
  obtain ⟨hbrk, hVn, _⟩ := hBrk cstar hcs hcs' n Λ hn1 hΛ c hc hdeg M hM s G hs01 hs11 hunit hC0b
  obtain ⟨_, hOp2⟩ := hOpL ν₀ hν₀ hν₀' L hLopL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1
    hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax Cd hfc hcont hjump
  obtain ⟨hOpF, _, hCombes⟩ := hOp2 hbasic htests
  obtain ⟨hOrb1, _⟩ := hOrbL ν₀ hν₀ hν₀' L hLorbL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hsF
    hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbasic htests
  have hψ₀ := QD.Lib.isUnitVec_single (⟨0, hM⟩ : Fin M)
  obtain ⟨a0, hΛa⟩ := id hΛ
  have hx₀ : (fun i => a0 i + 1) ∈ Λ := by
    rw [hΛa, cube, QD.Lib.Box.mem_box_iff]
    intro i
    constructor <;> omega
  set x₀ : Λ := ⟨fun i => a0 i + 1, hx₀⟩ with hx₀def
  have htop0 : multiIndexAbs (0 : Fin 3 → ℕ) ≤ top := by rw [mia_eq_zero.2 rfl]; exact Nat.zero_le _
  have hGmem : G ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := Set.mem_insert _ _
  have hAmem : G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    change (if adj then Gᴴ else G) ∈ _
    split_ifs
    · exact Set.mem_insert_of_mem _ rfl
    · exact Set.mem_insert _ _
  have hυf : υ * fF ≤ 1 := (hOrb1 F hF G hGmem x₀ _ hψ₀ 0 (htopF 0 htop0)).2.2.1
  have hop28 : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ top →
      ‖orbDisplaceNorm γ j G''‖ ≤ 28 * R * fF * h ^ 2 := fun G'' hG'' j hj =>
    (matOpNorm_eq _).symm.le.trans (hOrb1 F hF G'' hG'' x₀ _ hψ₀ j (htopF j hj)).2.2.2.1
  have hsite : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ top →
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ j G''‖ + ‖orbDisplaceNorm γ j G'' * siteProj M x‖ ≤ 5 * R ^ 2 * h :=
    fun G'' hG'' j hj x => by
      have := (hOrb1 F hF G'' hG'' x _ hψ₀ j (htopF j hj)).2.2.2.2
      rwa [matOpNorm_eq, matOpNorm_eq] at this
  -- the tests
  have hSch : ∀ G'' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ j : Fin 3 → ℕ,
      (cont = true → multiIndexAbs j = q) → (cont = false → qstar ≤ multiIndexAbs j ∧ multiIndexAbs j ≤ qmax) →
      ∀ Λ'' ∈ 𝒦, schattenNorm (2 * qpol) (orbProjSet M Λ'' * M4.weightedDisplaced S g₀ γ j G'') ≤ fF * h ^ 2 ∧
        schattenNorm (2 * qpol) (M4.weightedDisplaced S g₀ γ j G'' * orbProjSet M Λ'') ≤ fF * h ^ 2 := by
    intro G'' hG'' j hjc hjj Λ'' hΛ''
    have ht0 : (if cont then M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further
        else M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax) := htests
    have hΛ0 : Λ'' ∈ (if cont then {Λ' | M4.IsContinuationBox Λ n h₀ Λ'} else {Λ}) := hΛ''
    by_cases hcc : cont = true
    · simp only [hcc, ite_true] at ht0 hΛ0
      have hmem : (γ, j) ∈ M4.continuationTested J h hJ qstar Cd further := by
        rcases hF with h1 | ⟨_, F', hF', h1⟩
        · subst h1
          refine Or.inl ⟨?_, hjc hcc⟩
          change (if cont then M3.familyDenominators (hdf s) else M3.jumpDenominators L (htf s) qstar) = _
          simp only [hcc, ite_true]
          rfl
        · subst h1
          exact Or.inr ⟨F', hF', rfl, hjc hcc⟩
      have h1 := ((ht0 G'' hG'').2 _ hmem).2 Λ'' hΛ0
      have hq9 := (hcont hcc).2.2.2.1
      have hfc' : fF = M4.fCont h := by
        change (if cont then _ else _) = _
        simp only [hcc, ite_true]
        rfl
      unfold M4.SchattenTest at h1
      rw [one_mul, max_le_iff] at h1
      rw [hfc', hq9]
      exact h1
    · have hcf : cont = false := by simpa using hcc
      simp only [hcf, Bool.false_eq_true, ite_false] at ht0 hΛ0
      have hht' : ht = heightLength (1 - s) 0 := by
        change (if cont then _ else _) = _
        simp only [hcf, Bool.false_eq_true, ite_false]
      have hmem : (γ, j) ∈ M4.jumpTested L (heightLength (1 - s) 0) qstar qmax := by
        refine ⟨?_, (hjj hcf).1, (hjj hcf).2⟩
        rcases hγform with ⟨hcc', _⟩ | ⟨_, _, he⟩
        · simp [hcf] at hcc'
        · rw [← hht']
          exact he
      have h1 := ((ht0 G'' hG'').2 _ hmem).2 Λ'' hΛ0
      have hfj : fF = M4.fJump L := by
        change (if cont then _ else _) = _
        simp only [hcf, Bool.false_eq_true, ite_false]
      unfold M4.SchattenTest at h1
      rw [one_mul, max_le_iff] at h1
      rw [hfj]
      exact h1
  -- the bounds of the factors ((8.22) and the Schatten test)
  set A := G' with hAdef
  set Bnd : (Fin 3 → ℕ) → ℝ := bndF fF h (Cop q) q k with hBnd
  have hBnd6 := bndF_facts (h := h) hf1 (hCop q).le hqk
  have hBnd0 : ∀ j, 0 ≤ Bnd j := fun j => by
    have := (hBnd6 j).1
    rw [hBnd]
    linarith only [this]
  have hBndK : ∀ Λ'' ∈ 𝒦, ∀ j, j ≤ k →
      schattenNorm (2 * qpol) (orbProjSet M Λ'' * wdisp W γ j A) ≤ Bnd j ∧
        schattenNorm (2 * qpol) (wdisp W γ j A * orbProjSet M Λ'') ≤ Bnd j := by
    intro Λ'' hΛ'' j hj
    by_cases hjk : j = k
    · subst hjk
      simp only [hBnd, bndF, ite_true]
      refine hSch A hAmem j (fun hcc => ?_) (fun hcf => ?_) Λ'' hΛ''
      · simp only [hcc, ite_true] at hk'
        exact hk'
      · simp only [hcf, Bool.false_eq_true, ite_false] at hk'
        exact hk'
    · by_cases hjq : multiIndexAbs j ≤ q
      · simp only [hBnd, bndF, hjk, hjq, ite_true, ite_false]
        exact (hOpF F hF A hAmem j hjq).1 Λ'' hΛ''
      · simp only [hBnd, bndF, hjk, hjq, ite_false]
        have hjk' := mia_le hj
        by_cases hcc : cont = true
        · simp only [hcc, ite_true] at hk'
          omega
        · have hcf : cont = false := by simpa using hcc
          simp only [hcf, Bool.false_eq_true, ite_false] at hk'
          have hqq : q = qstar := by rw [hq, hFn hcf]
          refine hSch A hAmem j (fun h' => by simp [hcf] at h') (fun _ => ⟨by omega, by omega⟩) Λ'' hΛ''

  -- the weights `ŵ_j` ((8.21), (8.19))
  set Cw' : ℝ := if cont then (if η ≤ 1 - s then 0 else Cw) else 0 with hCw'
  have hCw'b : 0 ≤ Cw' ∧ Cw' ≤ Cw := by
    simp only [hCw']
    split_ifs <;> constructor <;> linarith
  have hsharp : if cont then M4.SharpCaseCont s η J Cd Cw' n S g₀ else Cw' = 0 := by
    by_cases hcc : cont = true
    · simp only [hcc, ite_true]
      obtain ⟨⟨hηJ, cw, hcw, hemp⟩, hCd⟩ := hP1 hcc
      by_cases hηs : η ≤ 1 - s
      · exact Or.inl ⟨hηs, by simp [hCw', hcc, hηs]⟩
      · have e : Cw' = Cw := by simp [hCw', hcc, hηs]
        rw [e]
        exact Or.inr ⟨by linarith, hηJ, hCd, cw, hcw, hemp⟩
    · have hcf : cont = false := by simpa using hcc
      simp [hCw', hcf]
  have hWj' := hWjL ν₀ hν₀ hν₀' L hLwjL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1
    hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump Cw' hbasic htests hsharp F hF
  set w : (Fin 3 → ℕ) → ℝ := fun j => min (M4.weightBound Cw' ht h q j) (6 * R ^ 2 * h ^ 2) with hw
  have hwfacts : ∀ j, 0 ≤ w j ∧ w j ≤ 24 * (1 + Cw) * ht ^ 2 ∧ w j ≤ 6 * R ^ 2 * h ^ 2 ∧
      (q ≤ multiIndexAbs j → w j ≤ 24 * (1 + Cw) * h ^ 2) := by
    intro j
    obtain ⟨h1, h2, h3⟩ := weightBound_le (Cw := Cw) (q := q) j hord.1 hCw'b.1 hCw'b.2 hh0 hht (ht := ht)
    refine ⟨le_min h1 (by positivity), (min_le_left _ _).trans h2, min_le_right _ _,
      fun hj => (min_le_left _ _).trans (h3 hj)⟩
  have hwb : ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ top → ∀ y : Λ, ∀ rev : Bool,
      ∑ x, W x * ((displacementMonomial j (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs j) ^ 2) *
        (if rev then twoRes G Gᴴ y x else twoRes G Gᴴ x y).re ≤ w j * (g₀ y).im := by
    intro j hj y rev
    have h1 := hWj' j (htopF j hj) y rev
    rw [hw, min_mul_of_nonneg _ _ ((inv_pos.2 hR0).le.trans (hg₀b y).1)]
    exact le_min h1.1 h1.2
  have hwr : ∀ j, j ≤ k → ∀ y : Λ, ∑ x, W x * ((displacementMonomial j (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ y x).re ≤ w j * (g₀ y).im := by
    intro j hj y
    have hjt : multiIndexAbs j ≤ top := (mia_le hj).trans hktop
    change ∑ x, W x * _ * (twoRes (if adj then Gᴴ else G) (if adj then Gᴴ else G)ᴴ y x).re ≤ _
    split_ifs
    · simp only [twoRes_conjTranspose_re_swap]
      have := hwb j hjt y false
      simpa only [Bool.false_eq_true, ite_false] using this
    · have := hwb j hjt y true
      simpa only [ite_true] using this
  have hwc : ∀ j, j ≤ k → ∀ y : Λ, ∑ x, W x * ((displacementMonomial j (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs j) ^ 2) *
      (twoRes A Aᴴ x y).re ≤ w j * (g₀ y).im := by
    intro j hj y
    have hjt : multiIndexAbs j ≤ top := (mia_le hj).trans hktop
    change ∑ x, W x * _ * (twoRes (if adj then Gᴴ else G) (if adj then Gᴴ else G)ᴴ x y).re ≤ _
    split_ifs
    · simp only [twoRes_conjTranspose_re_swap]
      have := hwb j hjt y true
      simpa only [ite_true] using this
    · have := hwb j hjt y false
      simpa only [Bool.false_eq_true, ite_false] using this
  -- the noise directions and the bracket ((6.18))
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i => modDirection S s G (direction S i) with hV
  set U : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i => if adj then (V i)ᴴ else V i with hU
  have hbr := bracket_ori adj S γ Cb V (fun j Z hZ => (hbrk γ ⟨hγpos, hγ0⟩ j Finset.univ).1 Z hZ)
  have hNf : ∀ i, Nf i = -(A * U i * A) := fun i => ori_neg_mul adj G (V i)

  -- Step 2: the cut at the far end
  have hLparts := parts_le (a := 64 * Ka q ^ 2) (b := 2 * Kb q ^ ((q : ℝ) * 10 ^ 5 / 9)) (c := farConst q Cb cC)
    (d := 28 * CqC q) (hLqL q hord.2) (by positivity) (mul_nonneg two_pos.le (Real.rpow_nonneg (hKb0 q) _)) (hfar0 q)
    (by have := hCqC q; positivity)
  have hq1 : (1 : ℝ) ≤ qpol := by exact_mod_cast hqpol
  have hWnn : ∀ x, 0 ≤ W x := fun x => (inv_pos.2 hR0).le.trans (hW x).1
  have hWf : ∀ x, W x = ∑ y, S x y * (g₀ y).im := fun x => rfl
  have hhF : h ≤ hf sFin := heightLength_mono (hpos sFin le_rfl) (by linarith)
  have hh₀ : h ≤ 2 * h₀ := le_two_doublingStart (heightLength_pos (hpos sIn hsF.le)) hh0 hhF
  have hN1 : ∀ j, j ≤ k → schattenNorm (2 * qpol) (orbProjSet M Λ' * wdisp W γ j A) ≤ 6 * Bnd j ∧
      schattenNorm (2 * qpol) (wdisp W γ j A * orbProjSet M Λ') ≤ 6 * Bnd j := by
    intro j hj
    have h1 := hBndK Λ' hΛ' j hj
    have h2 := le_mul_of_one_le_left (hBnd0 j) (by norm_num : (1 : ℝ) ≤ 6)
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  have hcut : ∃ Aset : Finset (Fin 3 → ℤ),
      (∀ j, j ≤ k → schattenNorm (2 * qpol) (orbProjSet M Aset * wdisp W γ j A) ≤ 6 * Bnd j ∧
        schattenNorm (2 * qpol) (wdisp W γ j A * orbProjSet M Aset) ≤ 6 * Bnd j) ∧
      (rnorm qpol (fun i => orbProjSet M (if left then Λ' else Λ \ Aset) * wdisp W γ k (-(A * U i * A)) *
        orbProjSet M (if left then Λ \ Aset else Λ')) ≤ 1 / 4 ∧
      cnorm qpol (fun i => orbProjSet M (if left then Λ' else Λ \ Aset) * wdisp W γ k (-(A * U i * A)) *
        orbProjSet M (if left then Λ \ Aset else Λ')) ≤ 1 / 4) := by
    by_cases hcc : cont = true
    · have hΛ'0 : M4.IsContinuationBox Λ n h₀ Λ' := by
        have h1 : Λ' ∈ (if cont then {Λ' | M4.IsContinuationBox Λ n h₀ Λ'} else {Λ}) := hΛ'
        simpa only [hcc, ite_true, Set.mem_ofPred_eq] using h1
      obtain ⟨hsub, lo, hi, hle, hΛ'eq, hside⟩ := hΛ'0
      have hsub' : box lo hi ⊆ cube a0 n := hΛa ▸ hΛ'eq ▸ hsub
      have hh₀0 : 0 < h₀ := by linarith only [hh₀, hh0]
      have hd1 : 1 ≤ min n ⌈h₀ ^ 4⌉₊ := le_min hn1 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne')
      have hlo : ∀ i, a0 i + 1 ≤ lo i ∧ lo i + (min n ⌈h₀ ^ 4⌉₊ : ℕ) - 1 ≤ a0 i + n := by
        intro i
        have h1 := box_bounds_of_subset hle hsub' i
        have h2 := hside i
        unfold boxSide at h2
        constructor <;> omega
      refine ⟨cunion a0 lo n (min n ⌈h₀ ^ 4⌉₊), fun j hj => ?_, ?_⟩
      · have hmem : ∀ e, cbox a0 lo n (min n ⌈h₀ ^ 4⌉₊) e ∈ 𝒦 := by
          intro e
          change _ ∈ (if cont then {Λ' | M4.IsContinuationBox Λ n h₀ Λ'} else {Λ})
          simp only [hcc, ite_true, Set.mem_ofPred_eq]
          rw [hΛa]
          exact cbox_isContinuationBox hd1 (fun i => (hlo i).1) (fun i => (hlo i).2) e
        exact ⟨schatten_cunion_left hSI hq1 _ fun e => (hBndK _ (hmem e) j hj).1,
          schatten_cunion_right hSI hq1 _ fun e => (hBndK _ (hmem e) j hj).2⟩
      · rw [hΛ'eq]
        have hcomb : ∀ x y : Λ, ‖block G x y‖ ≤
            3 * R * h ^ 2 * Real.exp (-(cC * supDist x.1 y.1 / (R ^ 3 * h ^ 2))) := fun x y => by
          rw [← matOpNorm_eq]
          exact hCombes hcc x y
        have hfar : farConst (multiIndexAbs k) Cb cC ≤ L := by
          simp only [hcc, ite_true] at hk'
          rw [hk']
          exact hLparts.2.2.1
        exact far_cont hq1 hΛa (hΛ'eq ▸ hsub) hside hWnn (fun x => (hW x).2) hγ1 k G adj hcomb V
          (fun i x y hne j hj => (hrange i j hj).2 x y hne)
          (fun i => (matOpNorm_eq _).symm.le.trans ((hVn i).1.trans (hVn i).2)) hlogR hM hR1 hR4 hLh hcC hCb.le hh₀
          hcard hfar left
    · have hcf : cont = false := by simpa using hcc
      have hΛmem : Λ ∈ 𝒦 := by
        change _ ∈ (if cont then {Λ' | M4.IsContinuationBox Λ n h₀ Λ'} else {Λ})
        simp only [hcf, Bool.false_eq_true, ite_false, Set.mem_singleton_iff]
      refine ⟨Λ, fun j hj => ?_, ?_⟩
      · have h1 := hBndK Λ hΛmem j hj
        have h2 := le_mul_of_one_le_left (hBnd0 j) (by norm_num : (1 : ℝ) ≤ 6)
        exact ⟨h1.1.trans h2, h1.2.trans h2⟩
      · have h1 := far_zero (by linarith : (0 : ℝ) < qpol) Λ' left fun i => wdisp W γ k (-(A * U i * A))
        rw [h1.1, h1.2]
        norm_num
  obtain ⟨Aset, hN2, hFar⟩ := hcut
  have hcutr := forcing_cut hSI hq1 S hS0 W (fun y => (g₀ y).im) hWnn hWf hγpos hγ0 hh0 hγh hCb.le A U
    (fun j Z hZ => by rw [hU]; exact hbr j Z hZ) hk0 w (fun j => (hwfacts j).1) hwr hwc (fun j => (hwfacts j).2.1)
    (fun j => (hwfacts j).2.2.1) (fun j hj => (hwfacts j).2.2.2 hj) hqk Λ' Aset left (fun j => 6 * Bnd j) hN1 hN2
    (Nt := 6 * fF * h ^ 2) (N0 := 6 * Cop q * fF ^ (1 - (9 / 10 : ℝ) / q) * h ^ 2)
    (Nall := 6 * (Cop q + 1) * fF * h ^ 2) (Nmix := 6 * Cop q * fF ^ (1 - (9 / 10 : ℝ) / q) * h ^ 2)
    (by rw [hBnd, bndF_self]; exact le_of_eq (by ring))
    ((hBnd6 0).2.2 (by rw [mia_eq_zero.2 rfl]; exact hord.1))
    (fun j _ => (hBnd6 j).2.1) (fun j _ hlt => (hBnd6 j).2.2 hlt) hFar
  -- Step 3: the sum of the splits
  have hstep := stepE_le (C := Cb) (Cw := Cw) (L := L) (Cop := Cop q) (CqC := CqC q) (q := q) (γ := γ) (k := k)
    hCb.le (le_trans zero_le_one hCw) hR0.le hh0 hht hf1 hL1 (hLh.trans hht) (hCop q).le (threeS_nonneg hγpos k)
    (hcoef.1 k hktop) hcoef.2 (ka_le hLparts.1 hR2)
    (kb_le hf0 (le_rpow_of_large hord.1 (hKb0 q) (lt_of_lt_of_le one_pos hL1) hfL hLparts.2.1))
  have hT1 : 1 ≤ ht * fF * h ^ 2 := one_le_T (hh1.trans hht) hf1 hh1
  have hr' := cut_total hcutr.1 hstep le_rfl hT1
  have hc' := cut_total hcutr.2 hstep le_rfl hT1
  -- the forcing
  have hγK : 0 < γ (multiIndexAbs k) := hγpos _
  have hBeq : ∀ i, B i = ((γ (multiIndexAbs k) : ℝ) : ℂ) • (Pl * wdisp W γ k (-(A * U i * A)) * Pr) := fun i => by
    change Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k (Nf i) * Pr = _
    rw [restrict_one S g₀ k hγK.ne', hNf i]
    rfl
  have hforce : forcing / Ξ s ≤ CF * (6 * κ + 1) ^ 2 * qpol * ht ^ 2 := by
    have e : forcing = CF * qpol * max ((γ (multiIndexAbs k) * cnorm qpol fun i => Pl * wdisp W γ k (-(A * U i * A)) * Pr) ^ 2)
        ((γ (multiIndexAbs k) * rnorm qpol fun i => Pl * wdisp W γ k (-(A * U i * A)) * Pr) ^ 2) := by
      change CF * qpol * max (schattenNorm qpol (∑ ι, (B ι)ᴴ * B ι)) (schattenNorm qpol (∑ ι, B ι * (B ι)ᴴ)) = _
      simp only [hBeq]
      rw [forcing_eq (lt_of_lt_of_le one_pos hq1) hγK.le]
    rw [e]
    exact forcing_div_le (rnorm_nonneg _ _) (cnorm_nonneg _ _) hr' hc' hγK hf0 hh0 hCF.le (Nat.cast_nonneg _)
  -- the linear term ((8.12))
  obtain ⟨Γ, hdiff, hder, hΓ1⟩ := deriv_restrict hMS hqpol Pl Pr S g₀ (fun _ => 1) k (Matrix.of.symm G')
  have hDΦ : ∀ X, DΦ X = (Γᴴ * (Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k (Matrix.of X) * Pr)).trace.re := hder
  rw [Equiv.apply_symm_apply] at hΓ1
  have hRankL := hRank qpol qstar Cd fo ν₀ hν₀ hν₀' L hLrkL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn
    hsF hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hLh Λ' hΛ'
  have hN : schattenNorm (2 * qpol) (Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k G' * Pr) ≤
      γ (multiIndexAbs k) * (fF * h ^ 2) := by
    refine restrict_one_schatten S g₀ k hγK Pl Pr G' (by positivity) ?_
    have h1 := hBndK Λ' hΛ' k le_rfl
    rw [hBnd, bndF_self] at h1
    exact restrict_schatten_le Λ' left _ h1.1 h1.2
  have hΓ : schattenNorm 1 Γ ≤ 2 * fF ^ (1 / 20 : ℝ) * (γ (multiIndexAbs k) * (fF * h ^ 2)) :=
    gamma1_le hΓ1 (Real.rpow_nonneg (Nat.cast_nonneg _) _) ((rank_rpow_le Λ' left _ qpol).trans hRankL)
      (schattenNorm_nonneg _ _) hN
  have hυ0 : 0 < υ := by
    change 0 < (if cont then M4.upsilonCont R hd h else M4.upsilonJump L)
    split_ifs with hcc
    · have hd0 : 0 < hd := hh0.trans_le (QD.Lib.le_familyLength (hcont hcc).2.2.2.2.2.2.1 hh0.le)
      unfold M4.upsilonCont
      exact mul_pos (mul_pos (pow_pos hR0 2) (Real.rpow_pos_of_pos hd0 _)) (inv_pos.2 hh0)
    · unfold M4.upsilonJump
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hL1) _
  have hDisp : M3.DisplacedHyp (CqC q + 28) R fF υ h γ top G := by
    refine ⟨⟨hγpos, hγ0⟩, fun _ => hγh 1 le_rfl, fun k' hk'' => ?_, hf1, hυf, fun G'' hG'' j hj => ⟨?_, fun x => ?_⟩⟩
    · rw [← threeS_eq]
      exact (hcoef.1 k' hk'').trans (le_add_of_nonneg_right (by norm_num))
    · exact disp_le (hCqC q).le hR1 hf0.le (hOrb1 F hF G'' hG'' x₀ _ hψ₀ j (htopF j hj)).2.2.2.1
    · exact site_le (hCqC q).le hR1 hh0.le (hOrb1 F hF G'' hG'' x _ hψ₀ j (htopF j hj)).2.2.2.2
  have hFourth : M3.FourthPowerHyp υ h G := fun G'' hG'' x ψ hψ =>
    (hOrb1 F hF G'' hG'' x ψ hψ 0 (htopF 0 htop0)).2.1
  have hdrift := ((hCq' q ν₀ hν₀ hν₀' L hLdrL ε₂ hε₂ (hε₂'.trans (min_le_right _ _)) n Λ hΛ c hc hdeg M hM E η hE hη
    hη1 s₀ s hs₀ (hsIn.trans hs1) hs11 (fun h0 => lt_of_le_of_lt hs2 (hη0 h0)) H₀ H' g₀ g hH₀ hH' hg₀ hg υ hυ0
    (le_one_of_mul_le hυf hf1 hυ0.le) hbasic.1 hblk hImg htwo hgap fF γ top hDisp hFourth G hGmem).2.2 k hktop).1
  have hX : ‖Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k Df * Pr‖ ≤
      γ (multiIndexAbs k) * (R * (Cq' q * R ^ 200 * υ * fF ^ 2 * h ^ 4)) := by
    refine restrict_one_norm S g₀ k hγK Pl Pr Df ?_
    refine (norm_restrict_le S g₀ hR0.le (fun x => (hW x).2) γ k Λ' left Df).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hR0.le
    have e : ‖orbDisplaceNorm γ k Df‖ = ‖orbDisplaceNorm γ k (resolventDrift S s G)‖ :=
      norm_displace_ori adj γ k (resolventDrift S s G)
    rw [e, QD.Lib.resolventDrift_eq, ← matOpNorm_eq]
    exact hdrift
  have hD : DΦ (Matrix.of.symm Df) / Ξ s ≤ 2 * Cq' q * R ^ 201 * υ * fF ^ (105 / 100 : ℝ) * h ^ 2 := by
    have hDle : DΦ (Matrix.of.symm Df) ≤ schattenNorm 1 Γ * ‖Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k Df * Pr‖ := by
      rw [hDΦ, Equiv.apply_symm_apply]
      exact re_trace_le hSI Γ _
    exact drift_div_le hDle (schattenNorm_nonneg _ _) hΓ (norm_nonneg _) hX hγK hf0 hh0
  -- the martingale
  have hσ : 0 ≤ 5 * R ^ 2 * h := mul_nonneg (by positivity) hh0.le
  have hs : ∀ j, j ≤ k → ∀ x, ‖orbDisplaceNorm γ j A * siteProj M x‖ ≤ 5 * R ^ 2 * h ∧
      ‖siteProj M x * orbDisplaceNorm γ j A‖ ≤ 5 * R ^ 2 * h := fun j hj x =>
    sum_le_both (hsite A hAmem j ((mia_le hj).trans hktop) x) (norm_nonneg _) (norm_nonneg _)
  set Kn := ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) *
    (√(Cb / M) * (5 * R ^ 2 * h) * R * min ‖wdisp W γ x.1 A‖ ‖wdisp W γ (k - x.1 - x.2) A‖) with hKn
  have hc0 : 0 ≤ √(Cb / M) * (5 * R ^ 2 * h) * R := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hσ) hR0.le
  have hKn0 : 0 ≤ Kn := Finset.sum_nonneg fun x _ =>
    mul_nonneg (splitCoeff_nonneg' hγpos x k) (mul_nonneg hc0 (le_min (norm_nonneg _) (norm_nonneg _)))
  have hcont' : ¬ multiIndexAbs k ≤ q → cont = false := by
    intro hP
    by_contra hc'
    have hcc : cont = true := by simpa using hc'
    simp only [hcc, ite_true] at hk'
    exact hP hk'.le
  have hhalf : ∀ j, j ≤ k → 2 * multiIndexAbs j ≤ q → ‖wdisp W γ j A‖ ≤ Cop q * fF ^ (55 / 100 : ℝ) * h ^ 2 := by
    intro j _ h2
    have hjq : multiIndexAbs j ≤ q := by omega
    have h3 := (hOpF F hF A hAmem j hjq).2.1
    rw [matOpNorm_eq] at h3
    exact half_le h3 hf1 (hCop q).le h2
  have hall : ∀ j, j ≤ k → ‖wdisp W γ j A‖ ≤ R * (28 * R * fF * h ^ 2) := fun j hj =>
    (norm_wdisp_le hR0.le (fun x => (hW x).2) γ j A).trans
      (mul_le_mul_of_nonneg_left (hop28 A hAmem j ((mia_le hj).trans hktop)) hR0.le)
  have hsum := mart_sum_le hγpos (op := fun j => ‖wdisp W γ j A‖) (fun j => norm_nonneg _) hhalf hall
  have hkm := km_le (P := multiIndexAbs k ≤ q) (h := h) (hCop q).le (hcoef.1 k hktop) hf1
    (fun hP => ⟨hcoef.2 hP, threeM_nonneg hγpos k, hfLj (hcont' hP)⟩) rfl hR0.le hR2 hLparts.2.2.2 hL1
  have hKnle : Kn ≤ √(Cb / M) * (5 * R ^ 2 * h) * R * ((Cop q * CqC q + 1) * fF ^ (55 / 100 : ℝ) * h ^ 2) :=
    kn_le (γ := γ) (k := k) (op := fun j => ‖wdisp W γ j A‖) hc0 (hsum.trans hkm)
  have hmn : ∀ u v, √(∑ ι, ‖star u ⬝ᵥ ((Pl * wdisp W γ k (-(A * U ι * A)) * Pr) *ᵥ v)‖ ^ 2) ≤
      Kn * QD.Lib.nv u * QD.Lib.nv v := by
    intro u v
    have e1 : Pl = orbProjSet M (if left then Λ' else Λ) := proj_left_eq Λ' left
    have e2 : Pr = orbProjSet M (if left then Λ else Λ') := proj_right_eq Λ' left
    rw [e1, e2]
    exact mart_noise_le S hS0 hrow hcol hR0 (fun x => (hW x).1) (fun x => (hW x).2) hγ1 hCb.le A U
      (fun j Z hZ => hbr j Z hZ) k hσ hs _ _ u v
  have hmart : (∑ ι, DΦ (Matrix.of.symm (Nf ι)) ^ 2) / Ξ s ^ 2 ≤
      100 * Cb * (Cop q * CqC q + 1) ^ 2 * (M : ℝ)⁻¹ * R ^ 6 * fF ^ (-(8 / 10 : ℝ)) * h ^ 2 := by
    have hS : √(∑ ι, DΦ (Matrix.of.symm (Nf ι)) ^ 2) ≤ schattenNorm 1 Γ * (γ (multiIndexAbs k) * Kn) := by
      have e : ∀ ι, DΦ (Matrix.of.symm (Nf ι)) =
          (Γᴴ * (((γ (multiIndexAbs k) : ℝ) : ℂ) • (Pl * wdisp W γ k (-(A * U ι * A)) * Pr))).trace.re := by
        intro ι
        rw [hDΦ, Equiv.apply_symm_apply, restrict_one S g₀ k hγK.ne', hNf ι]
        rfl
      simp only [e]
      exact sqrt_sum_sq_re_trace_le hSI Γ _ (mul_nonneg hγK.le hKn0) fun u v => noise_smul_le hγK.le _ u v (hmn u v)
    exact mart_div_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS (schattenNorm_nonneg _ _) hΓ hγK hKn0 hKnle hf0
      hh0 hCb.le (by exact_mod_cast hM)
  -- the rates
  have hrates := hRt cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν₀ hν₀' L hL2 n Λ hΛ c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin s hs₀ hsIn hsF hsF1 hη0 hs1 hs2 H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump
  have hhfpos : ∀ t, t ≤ sFin → 0 < hf t := fun t ht' => heightLength_pos (hpos t ht')
  have hffpos : ∀ t, t ≤ sFin → 0 < ff t := by
    intro t ht'
    change 0 < (if cont then M4.fCont (hf t) else M4.fJump L)
    split_ifs
    · exact Real.rpow_pos_of_pos (hhfpos t ht') _
    · exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hL1) _
  have hγt : ∀ t, sIn ≤ t → t ≤ sFin → 0 < γf F t (multiIndexAbs k) := fun t h1 h2 =>
    ((hrates sIn sIn le_rfl le_rfl hsF.le).2.2.2 F hF (multiIndexAbs k)).1 t h1 h2
  refine ⟨hdiff, fun t h1 h2 => ?_, fun t₁ t₂ h1 h2 h3 => ?_, ?_, ?_⟩
  · exact mul_pos (mul_pos (pow_pos (hγt t h1 h2) 2) (pow_pos (hffpos t h2) 2)) (pow_pos (hhfpos t h2) 4)
  · obtain ⟨hlog, _, _, hγr⟩ := hrates t₁ t₂ h1 h2 h3
    have hlog' : Real.log (hf t₂) - Real.log (hf t₁) = ∫ t in t₁..t₂, hf t ^ 2 / 2 := hlog
    have hhm := log_mono_of_eq_integral h2 hlog'
    have hfm : Real.log (ff t₁) ≤ Real.log (ff t₂) := by
      change Real.log (if cont then M4.fCont (hf t₁) else M4.fJump L) ≤
        Real.log (if cont then M4.fCont (hf t₂) else M4.fJump L)
      split_ifs
      · unfold M4.fCont
        rw [Real.log_rpow (hhfpos t₁ (h2.trans h3)), Real.log_rpow (hhfpos t₂ h3)]
        exact mul_le_mul_of_nonneg_left hhm (by norm_num)
      · exact le_rfl
    have hγr' := (hγr F hF (multiIndexAbs k)).2
    exact rate_Xi (γt := fun t => γf F t (multiIndexAbs k)) (ff := ff) (hf := hf) (htf := htf)
      (hγt t₁ h1 (h2.trans h3)) (hγt t₂ (h1.trans h2) h3) (hffpos t₁ (h2.trans h3)) (hffpos t₂ h3)
      (hhfpos t₁ (h2.trans h3)) (hhfpos t₂ h3) hγr'.1 hγr'.2 hfm hhm
  · exact final_add (hD.trans (drift_coef_le (le_add_of_nonneg_right (by have := hCb; positivity)) hR0.le hυ0.le
      hf0.le)) hforce
  · exact hmart.trans (mart_coef_le (le_add_of_nonneg_left (mul_pos two_pos (hCq'0 q)).le) (Nat.cast_nonneg _) hf0.le)

end QD.Schatten
