module

public import QD.Statements.M6.M6DistanceClaim
public import QD.Statements.M1.M1RealChain
public import QD.Statements.M6.M6Relative
public import QD.Statements.M1.Continuation
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Proofs.M6DistanceClaim.Second
public import QD.Proofs.M6DistanceClaim.First
public import QD.Proofs.M6DistanceClaim.Inst
public import QD.Proofs.M6DistanceClaim.Consts

/-!
# Text claim `M6DistanceClaim` (§10.4)

The distance and relative error bounds (first conjunct) and the displacement errors (second conjunct,
`QD.M6DistanceClaim.displacement_core`).
-/

public section

open MeasureTheory
open scoped ComplexConjugate Matrix

/-- **Text claim `M6DistanceClaim`** (§10.4). -/
theorem QD.M6DistanceClaim.proof : QD.M1RealChain.Stmt → QD.M1Walk.Stmt → QD.M2Interp.Stmt → QD.M6Relative.Stmt →
    QD.Continuation.Stmt → QD.M6ToStopClaim.Stmt → QD.M6TraceClaim.Stmt → QD.M6DistanceClaim.Stmt := by
  intro hRC hW hI hRel hCont hTo hTr
  refine ⟨?_, ?_⟩
  · intro a b' ha hab hb cstar hc hc' A hA
    obtain ⟨CprR, hCprR, hR⟩ := hRel a b' ha hab hb cstar hc hc' A hA
    obtain ⟨CprT, -, hT⟩ := hTo.1 a b' ha hab hb cstar hc hc' A hA
    obtain ⟨R₀, Cc, hR₀, hCc, hchain⟩ := QD.M6DistanceClaim.chain_inst hCont hc hc' ha hab hb
    obtain ⟨c₀, Crc, hc₀, hCrc, hreal⟩ := QD.M6DistanceClaim.real_inst hRC hc hc'
    have hA2 : max |a| |b'| < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hκ : 0 < (4 - max |a| |b'| ^ 2) / 64 := by
      have : 0 ≤ max |a| |b'| := le_max_of_le_left (abs_nonneg a)
      have : max |a| |b'| ^ 2 < 4 := by nlinarith
      linarith
    refine ⟨max CprR CprT, le_max_of_le_left hCprR, fun Cpr hCpr CH Cpos hCH hCpos b hb0 => ?_⟩
    obtain ⟨q₀, hq₀, hR2⟩ := hR Cpr (le_of_max_le_left hCpr) CH Cpos hCH hCpos b hb0
    refine ⟨q₀, hq₀, fun q hq Cmom Cop hCmom hCop => ?_⟩
    obtain ⟨CqR, cR, hCqR, hcR, MR, hR3⟩ := hR2 q hq Cmom Cop hCmom hCop
    obtain ⟨CT, cT, hCT, hcT, hT2⟩ := hT Cpr (le_of_max_le_right hCpr)
    obtain ⟨CqT, -, MT, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q (by linarith) b hb0
    obtain ⟨MS, hS⟩ := hTo.2 a b' ha hab hb cstar hc hc' A hA Cpr (hCprR.trans (le_of_max_le_left hCpr)) CH Cpos
      Cmom Cop hCH hCpos hCmom hCop q (by linarith) b hb0
    obtain ⟨Cb, hCb0, hCb⟩ := hTr.2.1 b hb0
    obtain ⟨M₁, hM₁, hsm⟩ := QD.M6DistanceClaim.small_conds (CT := CT) hR₀ hCqR.le hκ hc₀ hcT
    have hX : 0 ≤ Cc * (Cb + 1) * CqR := by positivity
    have hY : 0 ≤ Crc * (Cb + 1) * (CqR * (1 + 1 / ((4 - max |a| |b'| ^ 2) / 64))) := by positivity
    refine ⟨CqR + Cc * (Cb + 1) * CqR + Crc * (Cb + 1) * (CqR * (1 + 1 / ((4 - max |a| |b'| ^ 2) / 64))), cR,
      by positivity, hcR, max (max MR MT) (max MS M₁),
      fun M hM n hn Λ hcube cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
    obtain ⟨hθ1, hR₀', hθκ, hc₀', hsmall⟩ := hsm M (le_of_max_le_right (le_of_max_le_right hM))
    have hMpos : 0 < M := by
      have := le_of_max_le_right (le_of_max_le_right hM)
      omega
    have hη0 : 0 ≤ η := by
      rcases hη with h0 | ⟨h1, -⟩
      · exact h0.ge
      · exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
    have hη1 : η ≤ 1 := by
      rcases hη with h0 | ⟨-, h2⟩
      · rw [h0]; exact zero_le_one
      · exact h2
    have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hc.le.trans (hcd x j)
    obtain ⟨B, -, -, hSnorm, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcd0 hdeg
    obtain ⟨-, hmim, hm1, hmsq, hmκ⟩ := QD.Lib.Moment.mval_facts (abs_le_max_abs_abs haE hEb) hA2 hη0 hη1
    rw [QD.Lib.Moment.mval_eq] at hmim hm1 hmsq hmκ
    have hκm : (4 - max |a| |b'| ^ 2) / 64 ≤ (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E).im := by
      have h1 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hm1)
      nlinarith
    have hRset := hR3 M (le_of_max_le_left (le_of_max_le_left hM)) n hn Λ hcube cd hcd hdeg E haE hEb η hη Ω mΩ P
      ℱ W hW gp
    rcases QD.M6DistanceClaim.cube_box_or_empty hcube with hΛ | hΛ
    · intro S z m H G h Live
      refine (QD.M6DistanceClaim.box_case hMpos hSnorm (QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg)
        QD.Lib.Walk.walkMatrix_row_sum hη0 hm1 (by intro h0; rw [h0] at hmim; simp at hmim) hcT
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) hθ1 hsmall le_rfl hR₀' hCqR.le hCc.le
        (fun k hk => hCb M hMpos η hη0 hη1 k hk) (by linarith) (hchain Λ hΛ cd hcd hdeg E η ⟨haE, hEb⟩ hη0 hη1)
        hκ hθκ hc₀' hCrc.le (by linarith) ?_ ?_
        (hS M (le_of_max_le_left (le_of_max_le_right hM)) n hn Λ hcube cd hcd hdeg E haE hEb η hη).1 W
        (QD.M6DistanceClaim.ae_hermitianBM_zero hW _) gp hRset).trans ?_
      · intro h0
        have hE1 : -2 < E := by linarith
        have hE2 : E < 2 := by linarith
        have hif : (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) = mscBoundary E := by
          simp [h0]
        refine ⟨hif, ?_, hκm, hreal Λ hΛ cd hcd hdeg E hE1 hE2,
          QD.M6DistanceClaim.e_inst hCont hc hc' hΛ hcd hdeg hE1 hE2⟩
        have h1 : (‖(if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)‖ ^ 2)⁻¹ = 1 := by
          rw [hmsq, h0, zero_div, add_zero]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, inv_eq_one.1 h1, Complex.ofReal_one]
      · intro u H' g a1 a2 a3 a4 a5 a6 a7 a8
        have := hT3 M (le_of_max_le_right (le_of_max_le_left hM)) n hn Λ hcube cd hcd hdeg E haE hEb η hη u a1 a2 a3
          a4 H' a5 a6 g a7 a8
        exact ⟨fun x => (this.1 x).1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1⟩
      · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
        have : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro S z m H G h Live
      exact QD.M6DistanceClaim.empty_case hΛ P S _ E η m Live gp (fun s ω => twoRes (G s ω) (G s ω)ᴴ) _ _
  · intro a b' ha hab hb cstar hc hc' A hA
    refine ⟨1, le_rfl, fun Cpr hCpr CH Cpos Cmom Cop _ hCpos _ _ q hq b _ => ?_⟩
    obtain ⟨M₀, hM₀⟩ := QD.M6DistanceClaim.displacement_core (CH := CH) (Cmom := Cmom) (Cop := Cop) hW hI ha hab hb
      hc hc' hA hCpr (by linarith : (0 : ℝ) ≤ Cpos) hq
    refine ⟨1, 1, one_pos, one_pos, M₀, fun M hM n _ Λ hcube cd hcd hdeg E haE hEb η hη Ω _ P _ W _ gp => ?_⟩
    have hη0 : 0 ≤ η := by
      rcases hη with h0 | ⟨h1, -⟩
      · exact h0.ge
      · exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
    have hη1 : η ≤ 1 := by
      rcases hη with h0 | ⟨-, h2⟩
      · rw [h0]; exact zero_le_one
      · exact h2
    refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans zero_le
    intro ω hω
    refine hω fun s hLive i => ?_
    obtain ⟨hs1, hs0, hhs, -, hSB⟩ := hLive s le_rfl
    have hpos : 0 < 1 - (s : ℝ) + η := by
      rcases hη0.eq_or_lt with h0 | h0
      · have := hs0 h0.symm
        linarith
      · linarith
    exact hM₀ M hM Λ n hcube cd hcd hdeg E η s haE hEb hη0 hη1 s.2 hs1 hpos (le_min_iff.1 hhs).2 _ _ hSB i
