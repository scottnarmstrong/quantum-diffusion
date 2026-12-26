module

public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M6.M6Group
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6EntriesClaim
public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Statements.M6.M6Repeated
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Lib.RangeOne
public import QD.Proofs.M6Repeated.Setting

/-!
# Proof of Lemma 10.6

The forcing ((10.25)) along the stopped path of `QD.Lib.M6Path` with `M6MaximumClaim` on each doubling interval
(`forcing_run`), and the repeated parameter ((10.24)) from the forcing by `pathwise`; the constants are chosen here and
the bound for one choice of the data is `setting_bound`. The plan is in `QD/Proofs/M6Repeated/Plan.lean`.
-/

public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace QD.M6Repeated

open QD.Lib.M6Path

theorem proof : QD.M2Continuation.Stmt → QD.M2Ito.Stmt → QD.M2Maximal.Stmt → QD.M6Group.Stmt → QD.M6Profiles.Stmt →
    QD.M6EntriesClaim.Stmt → QD.M6MaximumClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.M6TraceClaim.Stmt →
    QD.ExitStopping.Stmt → QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.M6Repeated.Stmt := by
  intro hCont _ _ _ hProf hEnt hMax hStop hTr _ hRC _ a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprE, hCprE, hE1⟩ := hEnt a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprT, hCprT, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max CprE CprT, hCprE.trans (le_max_left _ _), fun Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCprE.trans (le_max_left _ _)).trans hCpr
  obtain ⟨CqE, hCqE, M₀E, hE2⟩ := hE1 Cpr ((le_max_left _ _).trans hCpr) CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨C, c, hC, hc, hT2⟩ := hT1 Cpr ((le_max_right _ _).trans hCpr)
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨M₀C, hC3⟩ := hStop.2 a b' ha hab hb' cstar hcs hcs' A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq
    b hb
  obtain ⟨Cb, hCb, hcount⟩ := hTr.2.1 b hb
  set A₀ : ℝ := max |a| |b'| with hA₀
  have hA₀2 : A₀ < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA₀0 : 0 ≤ A₀ := (abs_nonneg a).trans (le_max_left _ _)
  have hδ : 0 < (4 - A₀ ^ 2) / 32 := by nlinarith
  obtain ⟨Cpw, hCpw, hpw⟩ := pathwise hProf hCpr1 hq hδ hb
  obtain ⟨M₁, hM₁⟩ := small_eventually C c
  set Cf : ℝ := 4 * (Cb + 1) * 2 ^ q * CqE + CqE * (1 + 2 * b) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨8 + Cf + Cpw * (Cf + 1), 1 / 2, by positivity, by norm_num,
    max M₀E (max M₀T (max M₀C (max M₁ (max ⌈4 * (Cb + 1)⌉₊ 1)))),
    fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  intro S z m H G h Live f X
  have hME : M₀E ≤ M := le_trans (le_max_left _ _) hM
  have hMT : M₀T ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMC : M₀C ≤ M := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM' : max M₁ (max ⌈4 * (Cb + 1)⌉₊ 1) ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) hM'
  have hM4 : ⌈4 * (Cb + 1)⌉₊ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM'
  have hM0 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM'
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · exact h0.ge
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]; norm_num
    · exact h0.2
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hEA : |E| ≤ A₀ := (abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b'|],
    by linarith [le_abs_self b', le_max_right |a| |b'|]⟩)
  obtain ⟨hm1, hm0, hmsc⟩ := msc_parameter hA₀2 hEA hη0 hη1 (m := m) rfl
  have hin0 : input S (0 : CubeDirection Λ M → ℝ) = 0 := by simp [input]
  obtain ⟨⟨hB0, hR0, hSB0⟩, -⟩ := hC3 M hMC n hn Λ hΛ cd hcd hdeg E hEa hEb η hη
  have hok0 : OkAt S Cpr q CH Cpos Cmom Cop z m 0 (0 : CubeDirection Λ M → ℝ) (fun _ => m) := by
    unfold OkAt
    rw [hin0]
    exact ⟨hB0, hSB0⟩
  have hpt : ∀ t, 0 ≤ t → t ≤ 1 → (z.im = 0 → t < 1) → heightLength (1 - t) z.im ≤ min ((M : ℝ) ^ b) (A * n) →
      ∀ (v : CubeDirection Λ M → ℝ) g, OkAt S Cpr q CH Cpos Cmom Cop z m t v g →
      PointBounds S Cpr q CqE C c z t (input S v) g := by
    intro t ht0 ht1 htη hth v g hok
    have hH' := isHermitian_input S v
    have hR := QD.Lib.RangeOne.isRangeOne_sum_direction S v
    obtain ⟨hDb, -, -, hGn, -, -, hU, -, hJn, -⟩ :=
      hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hth (input S v) hH' hR g hok.1 hok.2
    have hEn := hE2 M hME n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hth (input S v) hH' hR g hok.1 hok.2
    refine ⟨⟨fun x => (hDb x).1, hGn, hU, hJn⟩, fun l x y => ?_⟩
    have hl : secondRes l (shiftedResolvent (input S v) S t z g) = shiftedResolvent (input S v) S t z g ∨
        secondRes l (shiftedResolvent (input S v) S t z g) = (shiftedResolvent (input S v) S t z g)ᴴ := by
      cases l
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h4 := (hEn _ hl).1 x y
    exact ⟨h4.2.2.1, h4.2.2.2⟩
  have hsub : {ω | ¬ ∀ s : ℝ≥0, Live s ω →
        (∀ x y, ‖(twoRes (G s ω) (G s ω) - walkKernel S s m m) x y‖ ≤
          (8 + Cf + Cpw * (Cf + 1)) * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * f s x y) ∧
        ∀ sa : ℝ≥0, sa ≤ s → ∀ cj : Bool, ∀ x y,
          IntervalIntegrable (fun u : ℝ => (X cj u.toNNReal ω * cplx S * X cj u.toNNReal ω) x y) volume sa s ∧
          ‖(X cj s ω - X cj sa ω) x y - timeIntegral (fun u => (X cj u ω * cplx S * X cj u ω) x y) sa s‖ ≤
            (8 + Cf + Cpw * (Cf + 1)) * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * f s x y} ⊆
      {ω | ¬ ∀ s, Live s ω → GoodAt S z m W gp (fun x y => (8 + Cf + Cpw * (Cf + 1)) *
          (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * prof z.im Cpr q x y s) s ω} := by
    intro ω hω hgood
    refine hω fun s hs => ⟨(hgood s hs).1, fun sa hsa cj x y => ?_⟩
    cases cj
    · exact (hgood s hs).2 sa hsa false x y
    · exact (hgood s hs).2 sa hsa true x y
  refine (measure_mono hsub).trans (setting_bound hCont hMax hTr hcs hcs' ha hab hb' hΛ cd hcd hdeg hM0
    (z := z) ⟨hEa, hEb⟩ hη0 hη1 hm1 (min_le_left _ _) hb hCpr1 (by linarith) hc hC hCqE hCb.le hCpw.le (hM₁ M hM1)
    (le_trans (Nat.le_ceil _) (by exact_mod_cast hM4)) (fun k hk => hcount M hM0 η hη0 hη1 k hk) hpt hok0
    (by rw [hin0]; exact hR0)
    (fun s hs0 hs1 hsη hHs Y hY hY0 ε hε hf hst => hpw Λ S (walkFacts_walkMatrix hcd0 hdeg) η hη0 hη1 m hm0 hm1 s hs0
      hs1 hsη (fun u hu => hmsc u hu.1 (hu.2.trans hs1)) M hM0 hHs Y hY hY0 ε hε hf hst)
    hW (hRC Ω mΩ P ℱ _ W hW) gp Live fun ω s hs => hs)

end QD.M6Repeated
