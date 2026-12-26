module

public import QD.Statements.M6.Short
public import QD.Statements.M6.Initial
public import QD.Statements.M1.M1RealChain
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2Interp
public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M6.M6Moment
public import QD.Statements.M6.M6Pole
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6Relative
public import QD.Statements.M6.M6Repeated
public import QD.Statements.M6.M6Rows
public import QD.Statements.M5.M5Directions
public import QD.Statements.M1.Continuation
public import QD.Statements.M1.Stability
public import QD.Statements.M6.M6DistanceClaim
public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6MonotoneClaim
public import QD.Statements.M6.M6RefboundClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Lib.DiagonalEvent
public import QD.Lib.DiagonalTail
public import QD.Lib.ProfileBounds

/-!
# Proposition 10.1 (The short lengths) 

The joint continuity argument of the proof of Proposition 10.3 gives the first paragraphs of Proposition 10.1 and Proposition
10.3 at once, so both
conclusions are read from Proposition 10.3:
* (10.2) is contained in the event of the first conjunct of `QD.Initial.Stmt`;
* (10.3) (proof of Lemma 10.11) is the diagonal argument `QD.Lib.DiagonalEvent.diagonal_event` (which uses Proposition 9.2)
  applied at `s_L`, on the path estimates of the same event at confidence `D + 1`. `L₀` is large enough that a cube of side
  `n ≥ h(s_L)/A ≥ L/(2A)` contains the local cubes of the diagonal argument.
-/

public section

open MeasureTheory Filter
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Topology

namespace QD.Short

/-- At the time `s_L = 1 - L^{-2}` with `η ≤ 2 L^{-10}` and `L ≥ 2`: `s_L ∈ [1/2, 1)`, `η ≤ 1` and `h(s_L) ≥ L/2`. -/
private lemma time_facts {L η : ℝ} {s : ℝ≥0} (hL : 2 ≤ L) (hs : (s : ℝ) = 1 - L ^ (-2 : ℝ)) (hη0 : 0 ≤ η)
    (hη : η ≤ 2 * L ^ (-10 : ℝ)) :
    1 / 2 ≤ (s : ℝ) ∧ (s : ℝ) < 1 ∧ η ≤ 1 ∧ L / 2 ≤ heightLength (1 - s) η := by
  have hL0 : 0 < L := by linarith
  have h2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
    rw [Real.rpow_neg hL0.le, Real.rpow_two]
  have h10 : L ^ (-10 : ℝ) = (L ^ 2)⁻¹ * (L ^ 8)⁻¹ := by
    rw [Real.rpow_neg hL0.le, ← mul_inv, ← pow_add, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have h8 : (4 : ℝ) ≤ L ^ 8 := h4.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have ha : (L ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have hb : (L ^ 8)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h8
  have ha0 : 0 < (L ^ 2)⁻¹ := by positivity
  have hη2 : η ≤ (L ^ 2)⁻¹ / 2 := by
    rw [h10] at hη
    have := mul_le_mul_of_nonneg_left hb ha0.le
    linarith
  rw [h2] at hs
  have hτ : 1 - (s : ℝ) = (L ^ 2)⁻¹ := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hsum0 : 0 < (L ^ 2)⁻¹ + η := by linarith
  have hsum : (L ^ 2)⁻¹ + η ≤ (L / 2)⁻¹ ^ (2 : ℕ) := by
    have e : (L / 2)⁻¹ ^ (2 : ℕ) = 4 * (L ^ 2)⁻¹ := by
      field_simp
      ring
    rw [e]
    linarith
  have hr := Real.rpow_le_rpow_of_nonpos hsum0 hsum (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have e : ((L / 2)⁻¹ ^ (2 : ℕ)) ^ (-(1 / 2 : ℝ)) = L / 2 := by
    have hx : 0 ≤ (L / 2)⁻¹ := by positivity
    rw [Real.rpow_neg (pow_nonneg hx 2), ← Real.sqrt_eq_rpow, Real.sqrt_sq hx, inv_inv]
  rw [e] at hr
  rwa [hτ]

/-- **Proposition 10.1**. -/
theorem proof : QD.M1RealChain.Stmt → QD.M1Walk.Stmt → QD.M2Interp.Stmt → QD.M2Ito.Stmt → QD.M2Maximal.Stmt →
    QD.M6Moment.Stmt → QD.M6Pole.Stmt → QD.M6Profiles.Stmt → QD.M6Relative.Stmt → QD.M6Repeated.Stmt → QD.M6Rows.Stmt →
    QD.M5Directions.Stmt → QD.Continuation.Stmt → QD.Initial.Stmt → QD.Stability.Stmt → QD.M6DistanceClaim.Stmt →
    QD.M6MaximumClaim.Stmt → QD.M6MonotoneClaim.Stmt → QD.M6RefboundClaim.Stmt → QD.M6ToStopClaim.Stmt →
    QD.M6TraceClaim.Stmt → QD.Short.Stmt := by
  intro _ _ _ _ _ _ _ _ _ _ _ h5 _ hI _ _ _ _ _ _ _ a b' ha hab hb cstar hcs hcs' A hA
  obtain ⟨Cpr₀, hCpr₀, hF⟩ := hI.1 a b' ha hab hb cstar hcs hcs' A hA
  refine ⟨Cpr₀, hCpr₀, fun Cpr hCpr => ?_⟩
  obtain ⟨C₂, hC₂, hF2⟩ := hF Cpr hCpr
  obtain ⟨c₁, C₁, ε₀, hc₁, hC₁, hε₀, l, Md, hDg⟩ :=
    QD.Lib.DiagonalEvent.diagonal_event h5 ha hab hb hcs hcs' hC₂.le
  refine ⟨c₁, C₁, max 2 (2 * A * l), hc₁, hC₁, le_trans one_le_two (le_max_left _ _), ?_⟩
  intro b hb0 q hq
  obtain ⟨Cq, hCq, hF3⟩ := hF2 b hb0 q hq
  refine ⟨Cq, hCq, fun D hD => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hF3 D hD
  obtain ⟨M₁', hM₁'⟩ := hF3 (D + 1) (by linarith)
  -- `M` large: `ε = C_q M^{-0.50}` with `ε, C_q ε ≤ ε₀`, and the two exceptions add up
  have hsmall : Tendsto (fun M : ℕ => Cq * (M : ℝ) ^ (-0.5 : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul Cq
  have hsmall' : Tendsto (fun M : ℕ => Cq * (Cq * (M : ℝ) ^ (-0.5 : ℝ))) atTop (𝓝 0) := by
    simpa using hsmall.const_mul Cq
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 ((hsmall.eventually (Iic_mem_nhds hε₀)).and
    ((hsmall'.eventually (Iic_mem_nhds hε₀)).and (QD.Lib.DiagonalTail.eventually_tail_add 3 hD.le)))
  refine ⟨max (max M₁ M₁') (max M₂ Md), fun M hM n hlog Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW => ?_⟩
  obtain ⟨hMa, hMb⟩ := max_le_iff.1 hM
  obtain ⟨hM1, hM1'⟩ := max_le_iff.1 hMa
  obtain ⟨hM2, hMd⟩ := max_le_iff.1 hMb
  obtain ⟨hε, hKε, htail⟩ := hM₂ M hM2
  dsimp only
  constructor
  · -- (10.2)
    have hB := hM₁ M hM1 n hlog Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW
    dsimp only at hB
    refine (measure_mono fun ω hω => ?_).trans hB
    rw [Set.mem_ofPred_eq] at hω ⊢
    refine fun h => hω fun s hs => ?_
    obtain ⟨hex, hall⟩ := h s hs
    exact ⟨hex, fun g hg => ⟨(hall g hg).1, (hall g hg).2.1, (hall g hg).2.2.1⟩⟩
  · -- (10.3)
    intro L hL sL hsL hηL hrange
    have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
    have hη0 : 0 ≤ η := by
      rcases hη with h | h
      · exact h.ge
      · exact (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans h.1
    obtain ⟨hs12, hs1, hη1, hh⟩ := time_facts hL2 hsL hη0 hηL
    have hln : l ≤ n := by
      have h1 : 2 * A * l ≤ L := (le_max_right _ _).trans hL
      have h2 : L / 2 ≤ A * n := hh.trans (hrange.trans (min_le_right _ _))
      have h3 : (l : ℝ) ≤ n := le_of_mul_le_mul_left (by linarith : A * (l : ℝ) ≤ A * n) hA
      exact_mod_cast h3
    have hB := hM₁' M hM1' n hlog Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW
    have hDD := hDg M hMd n hln Λ hΛ c hc hdeg E hE1 hE2 η hη0 hη1 sL hs12 hs1 (Cq * (M : ℝ) ^ (-0.5 : ℝ)) Cq
      (mul_nonneg hCq.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hε hKε Ω mΩ P ℱ W hW
    dsimp only at hB hDD
    refine (measure_mono (fun ω hω => ?_)).trans
      ((measure_union_le _ _).trans ((add_le_add hB hDD).trans (htail n hlog)))
    refine or_iff_not_imp_left.2 fun hgood => ?_
    rw [Set.mem_ofPred_eq, not_not] at hgood
    obtain ⟨-, hall⟩ := hgood sL ⟨hs1.le, fun _ => hs1, hrange⟩
    rw [Set.mem_ofPred_eq] at hω
    obtain ⟨g, hg⟩ := not_forall.1 hω
    obtain ⟨hg, hnot⟩ := Classical.not_imp.1 hg
    obtain ⟨hG, hgm, -, -, hX, -⟩ := hall g hg
    have hsolve : SolvesShifted (hermitianBM (walkMatrix c Λ) W sL ω) (walkMatrix c Λ) sL ⟨E, η⟩ g := by
      by_cases h : 0 < η
      · rw [ite_eq_left h] at hg
        exact hg.2.1
      · rw [ite_eq_right h] at hg
        have hz : (⟨E, η⟩ : ℂ) = (E : ℂ) := Complex.ext rfl (le_antisymm (not_lt.1 h) hη0)
        rw [hz]
        exact hg.2.1
    refine ⟨g, hsolve, fun x => ?_, fun x => ?_, fun x y => ?_, hnot⟩
    · rw [QD.Lib.Moment.mval_eq]
      exact hgm x
    · have hh0 : 0 ≤ heightLength (1 - sL) η := le_trans (by linarith) hh
      exact (hG x x).trans (mul_le_of_le_one_right hCq.le
        (QD.Lib.ProfileBounds.profile_le_one (by linarith) (by linarith) hh0 _ _))
    · have hdist : 0 ≤ Cpr * q * heightLength (1 - sL) η :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_trans (by linarith) hh)
      exact (hX x y).trans (mul_le_mul_of_nonneg_left
        (QD.Lib.DiagonalTail.sqProfile_le_inv (by linarith) hdist _ _) hC₂.le)

end QD.Short
