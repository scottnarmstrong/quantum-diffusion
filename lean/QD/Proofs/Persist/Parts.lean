module

public import QD.Proofs.Persist.TestsParts
public import QD.Proofs.Persist.SetupOf
public import QD.Proofs.Persist.Exit
public import QD.Statements.M4.Persist

/-!
# Persistence: the statement from four part bounds

Proposition 8.11 and. The skeleton of the main proof: the orbital tests are the four
parts (fourth-power, column, block, Schatten; `QD.Persist.OrbPart`), and `QD.Persist.PartsBound i` is the bound of the event
where part `i` fails at some time of `(s_in, s_ex]`, by `exp(-L^{4·10⁻⁵})/4` given `ℱ_{s_in}`, with the constants of the statement
in its order, under `QD.Persist.Setup` (so `n ≥ 1`). `stmt_of_parts`: the four bounds give `QD.Persist.Stmt` (the time `s_in` by
`TestsMono`, the case `n = 0` since then the bounds fail at `s_in` (`h ≤ n` fails) and `s_ex = s_in`, the union bound, and the
constants: minimum of the `ε₂₀`, maximum of `Cfam₀`, `q_*₀`, `L₀`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Part `i` of the orbital tests**: `0` fourth-power, `1` column, `2` block, `3` Schatten. -/
@[expose] def OrbPart (i : Fin 4) (θ : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h b f : ℝ) (w : ℝ → ℝ) (qpol : ℕ) (𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))) (𝒦 : Set (Finset (Fin 3 → ℤ))) : Prop :=
  if i = 0 then FourthAll θ w G₀ G
  else if i = 1 then ∀ p ∈ 𝒯, ColumnK θ h S g₀ p.1 p.2 G₀ G
  else if i = 2 then ∀ p ∈ 𝒯, BlockK θ b p.1 p.2 G
  else ∀ p ∈ 𝒯, ∀ Λ' ∈ 𝒦, SchattenK θ f h qpol S g₀ p.1 p.2 G Λ'

lemma orbitalTestsAt_iff_parts {θ : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {h b f : ℝ} {w : ℝ → ℝ} {qpol : ℕ} {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))} :
    M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦 ↔ ∀ i, OrbPart i θ S g₀ G₀ G h b f w qpol 𝒯 𝒦 := by
  rw [orbitalTestsAt_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · simpa [OrbPart] using h0
    · simpa [OrbPart] using h1
    · simpa [OrbPart] using h2
    · simpa [OrbPart] using h3
  · intro hi
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    have h3 := hi 3
    simp only [OrbPart, ite_true] at h0
    simp only [OrbPart, ite_true, ite_false, show (1 : Fin 4) ≠ 0 by decide] at h1
    simp only [OrbPart, ite_true, ite_false, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide] at h2
    simp only [OrbPart, ite_false, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide] at h3
    exact ⟨h0, h1, h2, h3⟩

/-- **Part `i` of the tests of the statement** at time `t` (`qm` the largest order at `t`, with jumps). -/
@[expose] def TestPart (i : Fin 4) (θ : ℝ) (cont : Bool) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ)
    (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (n : ℕ) (J L η t sIn sFin : ℝ) (qpol qstar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (qm : ℕ) : Prop :=
  if cont then
    OrbPart i θ S g₀ G₀ G (heightLength (1 - t) η) (M4.bCont J (heightLength (1 - t) η))
      (M4.fCont (heightLength (1 - t) η))
      (fun U => M4.wCont (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - t) η)
        (heightLength (1 - timeOf J) η)) U) (10 ^ 9)
      (M4.continuationTested J (heightLength (1 - t) η) (heightLength (1 - timeOf J) η) qstar Cd further)
      {Λ' | M4.IsContinuationBox Λ n
        (M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - t) η)) Λ'}
  else
    OrbPart i θ S g₀ G₀ G (heightLength (1 - t) η) (M4.bJump L) (M4.fJump L) (fun _ => M4.wJump L (heightLength (1 - t) η))
      qpol (M4.jumpTested L (heightLength (1 - t) 0) qstar qm) {Λ}

lemma tests_iff_parts {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} :
    (if cont then M4.ContinuationTests θ S g₀ G₀ G n J η t sIn sFin qstar Cd further
      else M4.JumpTests θ S g₀ G₀ G L η t qpol qstar qm) ↔
      ∀ i, TestPart i θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm := by
  cases cont
  · simp only [TestPart, Bool.false_eq_true, ite_false]
    exact orbitalTestsAt_iff_parts
  · simp only [TestPart, ite_true]
    exact orbitalTestsAt_iff_parts

/-- **The bound of part `i`** after `s_in`, with the constants of `QD.Persist.Stmt` in its order, under `QD.Persist.Setup`. -/
@[expose] def PartsBound (i : Fin 4) : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧
  ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ Cfam₀ : ℕ → ℝ, (∀ q, 1 ≤ Cfam₀ q) ∧
  ∀ qpol : ℕ, ∃ qstar₀ : ℕ, 1 ≤ qstar₀ ∧
  ∀ Ccor : ℝ, 1 ≤ Ccor →
  ∀ qstar : ℕ, qstar₀ ≤ qstar → ∀ (Cd : ℝ) (further : List (ℕ × ℝ)),
  ∃ L₀ : ℝ, 2 ≤ L₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (δ : ℝ) (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) (c : Cond) (M : ℕ), 1 ≤ M → 1 ≤ n →
  ∀ (E η s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (qmaxIn : ℕ),
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ)
    (Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gpre : ℝ≥0 → Ω → Λ → ℂ),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let tests : ℝ → ℝ≥0 → Ω → Prop := fun θ t ω => if cont then
        M4.ContinuationTests θ S (g₀ ω) (G₀ ω) (G t ω) n J η t sIn sFin qstar Cd further
      else M4.JumpTests θ S (g₀ ω) (G₀ ω) (G t ω) L η t qpol qstar (qmax t)
    let sEx : Ω → ℝ := fun ω => M4.exitTime sIn sFin (okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax
      (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω))
    Setup cstar a b n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W H₀ g₀ H' Hpre g gpre →
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L z s₀ sIn sFin H₀ g₀ H' T →
    (cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧
      Cfam₀ qstar ≤ Cd ∧ ∀ F ∈ further, Cfam₀ F.1 ≤ F.2) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    (cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n S (g₀ ω)) →
    (cont = false → M4.PersistP2 Ccor L η sIn sFin T qstar qmaxIn) →
    (cont = false → ∀ ω, M4.PersistP3 S (g₀ ω) (G₀ ω) L η qpol qstar qmax (T.filter fun t => (t : ℝ) ≤ sEx ω)
      (fun t => shiftedResolvent (Hpre t ω) S t z (gpre t ω)) (fun t => G t ω)) →
    (∀ ω, tests (1 / 8) sIn ω) →
    ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
      P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
          ¬ TestPart i (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L η t sIn sFin qpol qstar Cd further (qmax t)}) ≤
        ENNReal.ofReal (Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4) * P A

lemma four_mul_ofReal_quarter (e : ℝ) (hA : ℝ≥0∞) :
    ∑ _j : Fin 4, ENNReal.ofReal (e / 4) * hA = ENNReal.ofReal e * hA := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rcases le_or_gt e 0 with he | he
  · rw [ENNReal.ofReal_of_nonpos he, ENNReal.ofReal_of_nonpos (by linarith), mul_zero]
  · rw [show ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

/-- **The statement from the four part bounds.** -/
theorem stmt_of_parts (hstab : QD.Stability.Stmt) (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt)
    (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) (hBRC : QD.BrownianRightCont.Stmt)
    (hIn : QD.M4InputsClaim.Stmt) (hP : ∀ i, PartsBound i) : QD.Persist.Stmt := by
  intro cstar hc0 hc1 a b ha hab hb
  obtain ⟨ε₀, δ, hε₀, hδ, hset⟩ := exists_setup hstab hM2 hIto hMax hEx hBRC hIn hc0 hc1 ha hab hb
  choose ε hε hP1 using fun i => hP i cstar hc0 hc1 a b ha hab hb
  refine ⟨min ε₀ (Finset.univ.inf' Finset.univ_nonempty ε),
    lt_min hε₀ ((Finset.lt_inf'_iff _).2 fun i _ => hε i), fun Cw hCw => ?_⟩
  choose Cf hCf hP2 using fun i => hP1 i Cw hCw
  refine ⟨fun q => Finset.univ.sup' Finset.univ_nonempty (fun i => Cf i q),
    fun q => (hCf 0 q).trans (Finset.le_sup' (fun i => Cf i q) (Finset.mem_univ 0)), fun qpol => ?_⟩
  choose q₀ hq₀ hP3 using fun i => hP2 i qpol
  refine ⟨Finset.univ.sup' Finset.univ_nonempty q₀, (hq₀ 0).trans (Finset.le_sup' q₀ (Finset.mem_univ 0)),
    fun Ccor hCcor qstar hqstar Cd further => ?_⟩
  choose L₀ hL₀ hP4 using fun i => hP3 i Ccor hCcor qstar ((Finset.le_sup' q₀ (Finset.mem_univ i)).trans hqstar) Cd
    further
  refine ⟨Finset.univ.sup' Finset.univ_nonempty L₀, (hL₀ 0).trans (Finset.le_sup' L₀ (Finset.mem_univ 0)), ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε2 hε2' n Λ c M hM E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P _ ℱ W H₀ g₀ H' g Hpre gpre
    S z R hset' hcs hjs hg hpre hgpre hf m G₀ G tests ok sEx hP1' hP2' hP3' hstart A hA
  have hLi : ∀ i, L₀ i ≤ L := fun i => (Finset.le_sup' L₀ (Finset.mem_univ i)).trans hL
  have hεi : ∀ i, ε₂ ≤ ε i := fun i => (hε2'.trans (min_le_right _ _)).trans (Finset.inf'_le ε (Finset.mem_univ i))
  have hcsi : ∀ i, cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧
      Cf i qstar ≤ Cd ∧ ∀ F ∈ further, Cf i F.1 ≤ F.2 := by
    intro i h
    obtain ⟨h1, h2, h3⟩ := hcs h
    exact ⟨h1, (Finset.le_sup' (fun i => Cf i qstar) (Finset.mem_univ i)).trans h2,
      fun F hF => (Finset.le_sup' (fun i => Cf i F.1) (Finset.mem_univ i)).trans (h3 F hF)⟩
  have hset0 := hset'
  obtain ⟨⟨-, -, hc, hdeg⟩, -, -, hpar, -, hH₀, hpath⟩ := hset'
  obtain ⟨-, hη, -, -, -, hsIF, hsF1, hsFη, -⟩ := hpar
  have hsIF' : (sIn : ℝ) ≤ sFin := hsIF.le
  -- the time `s_in`: the tests with `1/8` give those with `3/4`
  have hw : ∀ ω x, 0 ≤ M4.weightField S (g₀ ω) x := fun ω =>
    weightField_nonneg_of_branch (QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg) (hH₀ ω).2
  have hmono : ∀ ω, tests (3 / 4) sIn ω := by
    intro ω
    have h := hstart ω
    cases cont
    · exact jumpTests_mono (by norm_num) (by norm_num) (hw ω) h
    · exact continuationTests_mono (by norm_num) (by norm_num) (hw ω) h
  let Eb : Fin 4 → Set Ω := fun i => {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ sEx ω ∧
    ¬ TestPart i (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L η t sIn sFin qpol qstar Cd further (qmax t)}
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ (t : ℝ) ≤ sEx ω ∧ ¬ tests (3 / 4) t ω} ⊆ ⋃ i, A ∩ Eb i := by
    rintro ω ⟨hωA, t, ht1, ht2, hbad⟩
    have hlt : sIn < t := by
      refine lt_of_le_of_ne ht1 fun h => hbad ?_
      rw [← h]
      exact hmono ω
    have hbad' : ¬ ∀ i, TestPart i (3 / 4) cont S (g₀ ω) (G₀ ω) (G t ω) n J L η t sIn sFin qpol qstar Cd further
        (qmax t) := fun h => hbad (tests_iff_parts.2 h)
    push Not at hbad'
    obtain ⟨i, hi⟩ := hbad'
    exact mem_iUnion.2 ⟨i, hωA, t, hlt, ht2, hi⟩
  refine (measure_mono hsub).trans ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`: the bounds fail at `s_in`, so `s_ex = s_in` and every `Eb i` is empty
    have hempty : ∀ i, A ∩ Eb i = ∅ := by
      intro i
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨-, t, ht1, ht2, -⟩ := hω
      have hnot : ¬ ok ω sIn := by
        intro hok
        have hh := hok.2.2.2.1.2.2.2.2.1
        rw [hn] at hh
        have hpos : 0 < 1 - (sIn : ℝ) + η := by
          rcases hη.lt_or_eq with h | h
          · have : (sIn : ℝ) ≤ 1 := hsIF'.trans hsF1
            linarith
          · have := hsFη h.symm
            linarith
        have : 0 < heightLength (1 - (sIn : ℝ)) η := Real.rpow_pos_of_pos (by linarith) _
        simp only [Nat.cast_zero] at hh
        linarith
      have hex : sEx ω = sIn := exitTime_eq_of_not_ok hsIF' hnot
      have : (t : ℝ) ≤ sIn := hex ▸ ht2
      exact (not_lt.2 (by exact_mod_cast this)) ht1
    simp only [hempty, iUnion_empty, measure_empty, zero_le]
  · have hS := hset ε₂ hε2 (hε2'.trans (min_le_left _ _)) ν₀ L n Λ c M hM hn E η s₀ sIn sFin cont J T qmax qmaxIn qpol
      qstar Cd further Ω mΩ P ℱ W H₀ g₀ H' g Hpre gpre hset0 (fun h => (hcs h).1) hjs hg hpre hgpre
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [← four_mul_ofReal_quarter]
    refine Finset.sum_le_sum fun i _ => ?_
    exact hP4 i ν₀ hν0 hν1 L (hLi i) ε₂ hε2 (hεi i) δ n Λ c M hM hn E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P ℱ W
      H₀ g₀ H' g Hpre gpre hS hset0 (hcsi i) hjs hP1' hP2' hP3' hstart A hA

end QD.Persist
