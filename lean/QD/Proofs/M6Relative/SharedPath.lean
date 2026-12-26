module

public import QD.Statements.M6.M6ToStopClaim
public import QD.Lib.RangeOne
public import QD.Lib.Walk
public import QD.Lib.ContinuationInverses
public import QD.Lib.HeightLength
public import QD.Proofs.M6Relative.Path

/-!
# Lemma 10.7: the stopped path shared by the parts (§10.2, "up to the stopping time")

For the constants of the statement (`C_pr ≥ C_pr⁰`, then `C_H, C_pos, C_mom, C_op, q, b`) and `M` large, every configuration with
a good start `h(0) ≤ min(M^b, An)` carries the path of `QD.Lib.M6Path`: the closed set `F = closure (okSet …)` of the unknowns at
which the branch and the stopping bounds hold (`okPred`), the exit time `σ` (an `ℱ₊`-stopping time) from the good inputs and
the chosen solution `gs`. A time `s` up to which the target's `Live` holds is at most `σ`, and there `gs = gp` on `[0, s]`
(uniqueness, `Setup.Base.unique`). Every closed consequence of `okPred` holds on `F` (`closure_okSet_subset`), hence at all
times up to `σ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch and the stopping bounds at a time `t`, an input `H'` and a trace field `g` (the predicate of `Live`). -/
def okPred (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop E η : ℝ) (z m : ℂ) :
    ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
  fun t H' g => (if 0 < η then IsUpperSolution H' S t z g else IsPositiveBranch H' S t E g) ∧
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t η z m H' g

/-- The stopped path of one configuration: the exit time `σ`, the chosen solution `gs`, and their properties. -/
structure PathData {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (gp : ℝ≥0 → Ω → Λ → ℂ) (Live : ℝ≥0 → Ω → Prop) (D : Setup Λ M)
    (F : Set (Unknowns Λ M)) where
  /-- The exit time. -/
  σ : Ω → ℝ≥0
  /-- The chosen solution. -/
  gs : ℝ≥0 → Ω → Λ → ℂ
  isStop : IsStoppingTime ℱ.rightCont (fun ω => (σ ω : WithTop ℝ≥0))
  live : ∀ ω (s : ℝ≥0), Live s ω → s ≤ σ ω ∧ ∀ u ≤ s, gs u ω = gp u ω
  sol : ∀ (u : ℝ≥0) (ω : Ω), ((u : ℝ), coords W u ω) ∈ D.good F → ∃ G J,
    D.Base u (hermitianBM D.S W u ω) (gs u ω) G J ∧ ((u : ℝ), coords W u ω, gs u ω, G, J) ∈ F
  ae : ∀ᵐ ω ∂P, (∀ ι : CubeDirection Λ M, Continuous fun u => W ι.toLattice u ω) ∧
    (∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0) ∧ ∀ u ≤ σ ω, ((u : ℝ), coords W u ω) ∈ D.good F

/-- **The shared path.** After the constants, for `M` large and a good start, the stopped path exists, with
`F = closure (okSet S z T okPred)` and `T = min 1 (1 + η - min(M^b, An)^{-2})`. -/
theorem shared_path (hStop : QD.M6ToStopClaim.Stmt) {a b' : ℝ} (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {cstar : ℝ}
    (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) {A : ℝ} (hA : 0 < A) :
    ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
    ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
    heightLength 1 η ≤ min ((M : ℝ) ^ b) (A * n) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ gp : ℝ≥0 → Ω → Λ → ℂ,
      let S := walkMatrix cd Λ
      let z : ℂ := ⟨E, η⟩
      let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
      let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
      let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
      let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
        (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
        (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
        M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
      let T : ℝ := min 1 (1 + η - (min ((M : ℝ) ^ b) (A * n) ^ 2)⁻¹)
      let F : Set (Unknowns Λ M) := closure (okSet S z T (okPred S Cpr q CH Cpos Cmom Cop E η z m))
      ∃ D : Setup Λ M, D.S = S ∧ D.z = z ∧ D.m = m ∧ D.T = T ∧ D.ε = (M : ℝ) ^ (-0.49 : ℝ) ∧ 0 < D.c ∧
        0 ≤ T ∧ T ≤ 1 ∧ (η = 0 → T < 1) ∧ 0 < 1 - T + η ∧ Nonempty (PathData P ℱ W gp Live D F) := by
  obtain ⟨CprT, hCprT, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨CprT, hCprT, fun Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := hCprT.trans hCpr
  obtain ⟨C, c, hC, hc, hT2⟩ := hT1 Cpr hCpr
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨M₀C, hC3⟩ := hStop.2 a b' ha hab hb' cstar hcs hcs' A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq
    b hb
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1 := by
    have h1 : Filter.Tendsto (fun M : ℕ => 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ)) Filter.atTop (nhds 0) := by
      have h2 := ((tendsto_rpow_neg_atTop (y := 0.49) (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4 * C ^ 2 / c)
      rw [mul_zero] at h2
      exact h2
    exact Filter.eventually_atTop.1 (h1.eventually_lt_const one_pos)
  refine ⟨max M₀T (max M₀C (max M₁ 256)), fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη hstart Ω mΩ P ℱ W hW gp => ?_⟩
  intro S z m H h Live T F
  have hMT : M₀T ≤ M := le_trans (le_max_left _ _) hM
  have hM' : max M₀C (max M₁ 256) ≤ M := le_trans (le_max_right _ _) hM
  have hMC : M₀C ≤ M := le_trans (le_max_left _ _) hM'
  have hM1' : M₁ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM')
  have hM256 : 256 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM')
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · rw [h0]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]; norm_num
    · exact h0.2
  set Hs : ℝ := min ((M : ℝ) ^ b) (A * n) with hHs
  have hHs0 : 0 < Hs := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hstart
  have hiff : ∀ x : ℝ, 0 < x → (x ^ (-(1 / 2 : ℝ)) ≤ Hs ↔ (Hs ^ 2)⁻¹ ≤ x) := by
    intro x hx
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 hx) hHs0,
      Real.le_sqrt (inv_nonneg.2 hHs0.le) hx.le, inv_pow]
  have hinv0 : 0 < (Hs ^ 2)⁻¹ := inv_pos.2 (pow_pos hHs0 2)
  have hTdef : T = min 1 (1 + η - (Hs ^ 2)⁻¹) := rfl
  have hT0 : 0 ≤ T := by
    have h1 := (hiff (1 + η) (by linarith)).1 hstart
    exact le_min zero_le_one (by linarith)
  have hT1' : T ≤ 1 := min_le_left _ _
  have hTlow : (Hs ^ 2)⁻¹ ≤ 1 - T + η := by
    have := min_le_right 1 (1 + η - (Hs ^ 2)⁻¹)
    rw [hTdef]
    linarith
  have hTbase : 0 < 1 - T + η := hinv0.trans_le hTlow
  have hTη : η = 0 → T < 1 := fun h0 => by linarith
  -- the walk and the semicircle value
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hS0 : ∀ x y, 0 ≤ S x y := fun x y => QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg x y
  have hS1 : ∀ x, ∑ y, S x y = 1 := fun x => QD.Lib.Walk.walkMatrix_row_sum x
  have hSnorm : ‖cplx S‖ ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S
    (fun x y => QD.Lib.Walk.walkMatrix_symm x y) hS0 hS1
  set A' : ℝ := max |a| |b'| with hA'
  have hA2 : A' < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb'⟩) (abs_lt.2 ⟨ha.trans_le hab, hb'⟩)
  have hEA : |E| ≤ A' := by
    rcases le_total 0 E with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (hEb.trans (le_abs_self b')).trans (le_max_right _ _)
    · rw [abs_of_nonpos h0]
      exact (neg_le_neg hEa).trans ((neg_le_abs a).trans (le_max_left _ _))
  have hm1 : ‖m‖ ≤ 1 := (QD.Lib.ContinuationInverses.msc_facts hA2 hEA hη0 hη1 rfl).1
  -- the closed set
  set ε : ℝ := (M : ℝ) ^ (-0.49 : ℝ) with hε
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1r (by norm_num)
  set D : Setup Λ M := ⟨S, z, m, T, ε, c, C⟩ with hD
  have hzim : D.z.im = η := rfl
  have hlenEq : ∀ t : ℝ, t ≤ T → D.len t = heightLength (1 - t) η := fun t ht => D.len_eq ht
  have hbase : ∀ t : ℝ, t ≤ T → 0 < 1 - t + η := fun t ht => by linarith
  have hlenSq : ∀ t : ℝ, t ≤ T → D.len t ^ 2 = (1 - t + η)⁻¹ := fun t ht => by
    rw [hlenEq t ht]
    exact QD.Lib.HeightLength.heightLength_sq (hbase t ht)
  have hlenB : ∀ t, D.len t ≤ Hs := by
    intro t
    have h1 : (Hs ^ 2)⁻¹ ≤ 1 - min t T + η := by
      have := min_le_right t T
      linarith
    exact (hiff _ (hinv0.trans_le h1)).2 h1
  have hm2 : ∀ g : Λ → ℂ, (∀ x, ‖g x - D.m‖ ≤ D.ε) → ‖g‖ ≤ 2 := by
    intro g hg
    refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun x => ?_
    have h1 := norm_le_norm_add_norm_sub' (g x) m
    have h2 : ‖g x - m‖ ≤ ε := hg x
    linarith
  have hFc : IsClosed F := isClosed_closure
  have hclosed : IsClosed (D.good F) := D.isClosed_good hTbase hC.le Hs hlenB hm2 F hFc
  -- a solution with the stopping bounds satisfies the basic conditions
  have hcond : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ v : CubeDirection Λ M → ℝ, ∀ g : Λ → ℂ,
      okPred S Cpr q CH Cpos Cmom Cop E η z m t (input S v) g →
      D.Base t (input S v) g (shiftedResolvent (input S v) S t z g)
        (traceSolve S t (shiftedResolvent (input S v) S t z g)) := by
    intro t ht0 htT v g ⟨hbr, hstop⟩
    have ht1 : t ≤ 1 := htT.trans hT1'
    have htη : η = 0 → t < 1 := fun h0 => lt_of_le_of_lt htT (hTη h0)
    have hheight : heightLength (1 - t) η ≤ min ((M : ℝ) ^ b) (A * n) := hlenEq t htT ▸ hlenB t
    have hsol : SolvesShifted (input S v) S t z g := by
      by_cases hpos : 0 < η
      · rw [ite_eq_left hpos] at hbr
        exact hbr.2.1
      · rw [ite_eq_right hpos] at hbr
        have hz : z = (E : ℂ) := Complex.ext rfl (le_antisymm (not_lt.1 hpos) hη0)
        exact hz ▸ hbr.2.1
    obtain ⟨hDb, -, -, hGn, -, -, hU, -, hJn, -⟩ := hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη
      hheight (input S v) (isHermitian_input S v) (QD.Lib.RangeOne.isRangeOne_sum_direction S v) g hbr hstop
    have hlen0 : 0 < heightLength (1 - t) η := Real.rpow_pos_of_pos (hbase t htT) _
    refine base_of_bounds D htT ht1 hsol (fun hpos x => ?_) hlen0 (fun x => (hDb x).1) hGn hstop.2.2.2.1 hU hJn
    change 0 < η at hpos
    rw [ite_eq_left hpos] at hbr
    exact hbr.2.2 x
  -- the start
  obtain ⟨⟨hB0, -, hSb0⟩, -⟩ := hC3 M hMC n hn Λ hΛ cd hcd hdeg E hEa hEb η hη
  have hinput0 : input S (0 : CubeDirection Λ M → ℝ) = (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    simp [input]
  have hok0 : okPred (M := M) S Cpr q CH Cpos Cmom Cop E η z m 0 (input S 0) (fun _ => m) := by
    rw [hinput0]
    exact ⟨hB0, hSb0⟩
  have hgood0 : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good F :=
    mem_good_of_ok D le_rfl hT0 hok0 (hcond 0 le_rfl hT0 0 _ hok0)
  obtain ⟨σ, gs, hσ, hσle, hgs, hae⟩ := D.exists_path F hclosed hgood0 hW
  -- the live times
  have hlive : ∀ ω (s : ℝ≥0), Live s ω → (s : ℝ) ≤ T ∧ ∀ u ≤ s, okPred S Cpr q CH Cpos Cmom Cop E η z m u
      (input S (coords W u ω)) (gp u ω) := by
    intro ω s hs
    refine ⟨?_, fun u hu => ?_⟩
    · obtain ⟨h1, h2, h3, -⟩ := hs s le_rfl
      have hb0 : 0 < 1 - (s : ℝ) + η := by
        rcases hη0.lt_or_eq with h0 | h0
        · linarith
        · have := h2 h0.symm
          linarith
      have h4 := (hiff _ hb0).1 h3
      exact le_min h1 (by linarith)
    · obtain ⟨-, -, -, h4, h5⟩ := hs u hu
      exact ⟨h4, h5⟩
  refine ⟨D, rfl, rfl, rfl, rfl, rfl, hc, hT0, hT1', hTη, hTbase, ⟨⟨σ, gs, hσ, fun ω s hs => ?_, hgs, hae⟩⟩⟩
  obtain ⟨hsT, hok⟩ := hlive ω s hs
  have hgood : ∀ u ≤ s, ((u : ℝ), coords W u ω) ∈ D.good F := fun u hu =>
    mem_good_of_ok D u.coe_nonneg ((NNReal.coe_le_coe.2 hu).trans hsT) (hok u hu)
      (hcond u u.coe_nonneg ((NNReal.coe_le_coe.2 hu).trans hsT) _ _ (hok u hu))
  refine ⟨hσle ω s hsT hgood, fun u hu => ?_⟩
  have huT : (u : ℝ) ≤ T := (NNReal.coe_le_coe.2 hu).trans hsT
  obtain ⟨G, J, hB, -⟩ := hgs u ω (hgood u hu)
  have hB' := hcond u u.coe_nonneg huT _ _ (hok u hu)
  exact Setup.Base.unique D hM0 hSnorm hS0 hS1 hη0 hc (Real.rpow_nonneg hMr.le _) (hM₁ M hM1') hm2
    (huT.trans hT1') (fun h0 => lt_of_le_of_lt huT (hTη h0)) (hlenSq u huT) (hbase u huT)
    (isHermitian_input S _) hB hB'

end QD.M6Relative
