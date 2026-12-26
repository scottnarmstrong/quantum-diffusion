module

public import QD.Statements.M2.M2Ito
public import QD.Statements.M6.M6EntriesClaim
public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.BrownianRightCont
public import QD.Lib.Semicircle
public import QD.Lib.RangeOne
public import QD.Proofs.M6TraceClaim.Basic
public import QD.Proofs.M6TraceClaim.Run

/-!
# Proof of `M6TraceClaim` ((10.23) and the doubling partition), §10.4

The trace field follows Itô's formula up to the exit of the input from the closed set of the inputs with a nearby solution and
the two coefficient bounds of (10.20); the maximal bound controls the noise and the drift is integrated.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6TraceClaim

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The union bound is polynomially many events. -/
lemma union_numeric (n M : ℕ) (hM : 2 ≤ M) (Cq : ℝ) (hCq : 0 ≤ Cq) :
    ((n ^ 3 : ℕ) : ℝ) * (2 * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) ≤
      ((n : ℝ) + M) ^ (4 * √Cq + 8 * Cq + 4) * Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le two_pos hM
  have hexp : Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2) =
      Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
    rw [← Real.rpow_mul_natCast hMr.le, show (0.48 : ℝ) * ((2 : ℕ) : ℝ) = 0.96 by norm_num]
    ring_nf
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hpow : ((n ^ 3 : ℕ) : ℝ) * 2 ≤ ((n : ℝ) + M) ^ (4 * √Cq + 8 * Cq + 4) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + M := by linarith
    have h2 : ((n : ℝ) + M) ^ (4 : ℝ) ≤ ((n : ℝ) + M) ^ (4 * √Cq + 8 * Cq + 4) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by
        have := Real.sqrt_nonneg Cq
        linarith)
    refine le_trans ?_ h2
    have h3 : ((n : ℝ) + M) ^ (4 : ℝ) = ((n : ℝ) + M) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [h3, Nat.cast_pow, pow_succ ((n : ℝ) + M) 3]
    exact mul_le_mul (pow_le_pow_left₀ hn0 (by linarith) 3) (by linarith) zero_le_two (by positivity)
  rw [← mul_assoc, hexp]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

theorem proof : QD.M2Ito.Stmt → QD.M6EntriesClaim.Stmt → QD.M6MaximumClaim.Stmt → QD.M6ToStopClaim.Stmt →
    QD.ExitStopping.Stmt → QD.BrownianRightCont.Stmt → QD.M6TraceClaim.Stmt := by
  intro hIto hEnt hMax hStop _ hRC
  -- the exit stopping claim is not needed: the exit time is built in `exists_exit`
  refine ⟨?_, doubling_count, fun η sa u s h1 h2 h3 h4 h5 => doubling_interval η sa u s h1 h2 h3 h4 h5⟩
  intro a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprE, hCprE, hE1⟩ := hEnt a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprT, hCprT, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max CprE CprT, hCprE.trans (le_max_left _ _), fun Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCprE.trans (le_max_left _ _)).trans hCpr
  obtain ⟨Cq, hCq, M₀E, hE2⟩ := hE1 Cpr ((le_max_left _ _).trans hCpr) CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨C, c, hC, hc, hT2⟩ := hT1 Cpr ((le_max_right _ _).trans hCpr)
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨M₀C, hC3⟩ := hStop.2 a b' ha hab hb' cstar hcs hcs' A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq
    b hb
  have hsmallM : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1 := by
    have h1 : Filter.Tendsto (fun M : ℕ => 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ)) Filter.atTop (nhds 0) := by
      have h2 := ((tendsto_rpow_neg_atTop (y := 0.49) (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4 * C ^ 2 / c)
      rw [mul_zero] at h2
      exact h2
    exact Filter.eventually_atTop.1 (h1.eventually_lt_const one_pos)
  obtain ⟨M₁, hM₁⟩ := hsmallM
  refine ⟨4 * √Cq + 8 * Cq + 4, 1 / 2, by positivity, by norm_num, max M₀E (max M₀T (max M₀C (max M₁ 2))),
    fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  intro S z m H h Live
  have hME : M₀E ≤ M := le_trans (le_max_left _ _) hM
  have hM' : max M₀T (max M₀C (max M₁ 2)) ≤ M := le_trans (le_max_right _ _) hM
  have hMT : M₀T ≤ M := le_trans (le_max_left _ _) hM'
  have hM'' : max M₀C (max M₁ 2) ≤ M := le_trans (le_max_right _ _) hM'
  have hMC : M₀C ≤ M := le_trans (le_max_left _ _) hM''
  have hM''' : max M₁ 2 ≤ M := le_trans (le_max_right _ _) hM''
  have hM1' : M₁ ≤ M := le_trans (le_max_left _ _) hM'''
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM'''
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
  have hcoe0 : h 0 = heightLength 1 η := by
    change heightLength (1 - ((0 : ℝ≥0) : ℝ)) η = _
    rw [NNReal.coe_zero, sub_zero]
  by_cases hstart : heightLength 1 η ≤ Hs
  swap
  · have e : {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ x, ‖gp s ω x - m‖ ≤ (4 * √Cq + 8 * Cq + 4) * (M : ℝ) ^ (-0.52 : ℝ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun s hs => absurd ?_ hstart
      have h1 := (hs 0 (zero_le)).2.2.1
      rwa [hcoe0] at h1
    rw [e, measure_empty]
    exact zero_le
  have hHs0 : 0 < Hs := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hstart
  have hiff : ∀ x : ℝ, 0 < x → (x ^ (-(1 / 2 : ℝ)) ≤ Hs ↔ (Hs ^ 2)⁻¹ ≤ x) := by
    intro x hx
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 hx) hHs0,
      Real.le_sqrt (inv_nonneg.2 hHs0.le) hx.le, inv_pow]
  have hinv0 : 0 < (Hs ^ 2)⁻¹ := inv_pos.2 (pow_pos hHs0 2)
  set T : ℝ := min 1 (1 + η - (Hs ^ 2)⁻¹) with hTdef
  have hT0 : 0 ≤ T := by
    have h1 := (hiff (1 + η) (by linarith)).1 hstart
    exact le_min zero_le_one (by linarith)
  have hT1' : T ≤ 1 := min_le_left _ _
  have hTlow : (Hs ^ 2)⁻¹ ≤ 1 - T + η := by
    have := min_le_right 1 (1 + η - (Hs ^ 2)⁻¹)
    linarith
  have hTbase : 0 < 1 - T + η := hinv0.trans_le hTlow
  have hTη : η = 0 → T < 1 := fun h0 => by linarith
  have hTlt : T < 1 + η := by linarith
  -- the walk
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hS0 : ∀ x y, 0 ≤ S x y := fun x y => QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg x y
  have hS1 : ∀ x, ∑ y, S x y = 1 := fun x => QD.Lib.Walk.walkMatrix_row_sum x
  have hSnorm : ‖cplx S‖ ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S
    (fun x y => QD.Lib.Walk.walkMatrix_symm x y) hS0 hS1
  -- the semicircle value
  have hm1 : ‖m‖ ≤ 1 := by
    have hE : |E| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨hroot, hsign, hm0, -⟩ := QD.Lib.Semicircle.param_root hE hη0 true z m rfl rfl
    have hzim : |z.im| ≤ 1 := by
      change |η| ≤ 1
      rw [abs_of_nonneg hη0]
      exact hη1
    exact (QD.Lib.Semicircle.root_bounds (A := |E|) hroot le_rfl hE hzim hsign hm0).1
  -- the closed set
  set D : Data Λ M := ⟨S, z, m, T, (M : ℝ) ^ (-0.49 : ℝ), c, C, Cq⟩ with hD
  have hε1 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1r (by norm_num)
  have hlenEq : ∀ t : ℝ, t ≤ T → D.len t = heightLength (1 - t) η := by
    intro t ht
    change heightLength (1 - min t T) η = _
    rw [min_eq_left ht]
  have hbase : ∀ t : ℝ, t ≤ T → 0 < 1 - t + η := fun t ht => by linarith
  have hlenSq : ∀ t : ℝ, t ≤ T → D.len t ^ 2 = (1 - t + η)⁻¹ := by
    intro t ht
    rw [hlenEq t ht, heightLength, ← Real.rpow_mul_natCast (hbase t ht).le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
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
    have h2 : ‖g x - m‖ ≤ (M : ℝ) ^ (-0.49 : ℝ) := hg x
    linarith
  have hclosed : IsClosed D.good := D.isClosed_good hTbase hC.le Hs hlenB hm2
  -- a solution of the paper satisfies the conditions
  have hcond : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → IsRangeOne H' →
      ∀ g : Λ → ℂ, (if 0 < η then IsUpperSolution H' S t z g else IsPositiveBranch H' S t E g) →
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t η z m H' g →
      D.Cond t H' g (shiftedResolvent H' S t z g) (traceSolve S t (shiftedResolvent H' S t z g)) := by
    intro t ht0 htT H' hH' hR g hbr hstop
    have ht1 : t ≤ 1 := htT.trans hT1'
    have htη : η = 0 → t < 1 := fun h0 => lt_of_le_of_lt htT (hTη h0)
    have hheight : heightLength (1 - t) η ≤ min ((M : ℝ) ^ b) (A * n) := hlenEq t htT ▸ hlenB t
    have hsol : SolvesShifted H' S t z g := by
      by_cases hpos : 0 < η
      · rw [ite_eq_left hpos] at hbr
        exact hbr.2.1
      · rw [ite_eq_right hpos] at hbr
        have hz : z = (E : ℂ) := Complex.ext rfl (le_antisymm (not_lt.1 hpos) hη0)
        exact hz ▸ hbr.2.1
    have hTS := hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight H' hH' hR g hbr hstop
    obtain ⟨hDb, -, -, hGn, -, -, hU, -, hJn, -⟩ := hTS
    have hEn := hE2 M hME n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight H' hH' hR g hbr hstop
      (shiftedResolvent H' S t z g) (Or.inl rfl)
    have hlen0 : 0 < heightLength (1 - t) η := Real.rpow_pos_of_pos (hbase t htT) _
    refine ⟨?_, hsol.2, fun hpos x => ?_, fun x => ?_, ?_, hstop.2.2.2.1, ?_, ?_, fun x => ?_, fun x => ?_⟩
    · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hsol.1)
    · change 0 < η at hpos
      rw [ite_eq_left hpos] at hbr
      exact hbr.2.2 x
    · have h1 := (hDb x).1
      rw [Real.rpow_neg hlen0.le, Real.rpow_two] at h1
      rw [hlenEq t htT]
      exact h1
    · rw [hlenEq t htT]
      exact hGn
    · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
    · refine le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ht1) ?_)) hJn
      exact norm_nonneg
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (twoRes (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g)ᴴ))
    · rw [hlenEq t htT]
      exact (hEn.1 x x).1
    · rw [hlenEq t htT]
      exact (hEn.1 x x).2.1
  have huniq : ∀ t : ℝ, t ≤ T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Cond t H' g G J → D.Cond t H' g' G' J' → g = g' := by
    intro t htT H' hH' g g' G G' J J' h1 h2
    exact h1.unique D hM0 hSnorm hS0 hS1 hη0 hc (Real.rpow_nonneg hMr.le _) (hM₁ M hM1') hm2 (htT.trans hT1')
      (fun h0 => lt_of_le_of_lt htT (hTη h0)) (hlenSq t htT) (hbase t htT) hH' h2
  -- the start
  obtain ⟨⟨hB0, -, hSb0⟩, -⟩ := hC3 M hMC n hn Λ hΛ cd hcd hdeg E hEa hEb η hη
  have hm0 := hcond 0 le_rfl hT0 0 Matrix.isHermitian_zero (fun x y _ _ => by ext i j; rfl) (fun _ => m) hB0 hSb0
  have hinput0 : input S (0 : CubeDirection Λ M → ℝ) = (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    simp [input]
  have hrun := trace_run hIto hMax hcs hcs' ha hab hb' hΛ cd hcd hdeg hM0 z m ⟨hEa, hEb⟩ hη0 hη1 T
    ((M : ℝ) ^ (-0.49 : ℝ)) c C Cq hT0 hT1' hTlt hTη hc hCq D hD (ℱ := ℱ) (W := W) hW (hRC Ω mΩ P ℱ _ W hW)
    (fun u ω ι => W ι.toLattice u ω) rfl gp Live hclosed
    ⟨_, _, show D.Cond 0 (input S 0) (fun _ => m) _ _ by rw [hinput0]; exact hm0⟩ huniq (fun ω s hs => by
      have hsT' : (s : ℝ) ≤ T := by
        obtain ⟨h1, h2, h3, -⟩ := hs s le_rfl
        have hb0 : 0 < 1 - (s : ℝ) + η := by
          rcases hη0.lt_or_eq with h0 | h0
          · linarith
          · have := h2 h0.symm
            linarith
        have h4 := (hiff _ hb0).1 h3
        exact le_min h1 (by linarith)
      refine ⟨hsT', fun v hv => ?_⟩
      obtain ⟨-, -, -, h4, h5⟩ := hs v hv
      have hvT : (v : ℝ) ≤ T := (NNReal.coe_le_coe.2 hv).trans hsT'
      exact ⟨_, _, hcond v v.coe_nonneg hvT (input S fun ι => W ι.toLattice v ω) (isHermitian_input _ _)
        (QD.Lib.RangeOne.isRangeOne_sum_direction _ _) (gp v ω) h4 h5⟩)
  have hmono : {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ x, ‖gp s ω x - m‖ ≤ (4 * √Cq + 8 * Cq + 4) * (M : ℝ) ^ (-0.52 : ℝ)} ⊆
      {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ x, ‖gp s ω x - m‖ ≤ (4 * √Cq + 8 * Cq) * (M : ℝ) ^ (-0.52 : ℝ)} :=
    fun ω h1 h2 => h1 fun s hs x => (h2 s hs x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hMr.le _))
  refine (measure_mono hmono).trans (hrun.trans (ENNReal.ofReal_le_ofReal ?_))
  have hcard : Fintype.card Λ = n ^ 3 := by
    obtain ⟨a0, ha0⟩ := hΛ
    rw [Fintype.card_coe, ha0, cube, box, Pi.card_Icc]
    have e : ∀ i : Fin 3, (Finset.Icc (a0 i + 1) (a0 i + (n : ℤ))).card = n := fun i => by
      rw [Int.card_Icc]
      omega
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  exact union_numeric n M hM2 Cq hCq.le

end QD.M6TraceClaim
