module

public import QD.Statements.M12.M12rangeClaim
public import QD.Statements.M11.PHomog
public import QD.Statements.P1.MscEquationClaim
public import QD.Statements.Background.AhomExists
public import QD.Lib.QuadOpNorm

/-!
# Proof of Claim `M12rangeClaim`, the range (17.13) of the coefficients

Source: §17.2. `v_*(E) = √(4-E²)/2` (`MscEquationClaim`) has a positive minimum on the compact
`I`. For large `M` one has `CM^{-0.38} ≤ c_*/2` in (16.4) (Proposition 16.1), applied to the homogenized matrix `ā`, which
exists
by `AhomExists`; with `c_* Id ⪯ ā ⪯ ¼ Id` and `6c_* ≤ ½` this gives (17.13).
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix

namespace QD.M12rangeClaim

theorem mem_intervalSym_Icc {lo hi E : ℝ} (hlo : -2 < lo) (hhi : hi < 2) (hE : E ∈ Set.Icc lo hi) :
    E ∈ intervalSym (Set.Icc lo hi) := by
  have hbdd : BddAbove ((fun E : ℝ => |E|) '' Set.Icc lo hi) := (isCompact_Icc.image continuous_abs).bddAbove
  have hle : |E| ≤ sSup ((fun E : ℝ => |E|) '' Set.Icc lo hi) := le_csSup hbdd ⟨E, hE, rfl⟩
  have h2 : |E| ≤ 2 := abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
  refine abs_le.1 ?_
  unfold bBulk
  linarith

theorem exists_vStar (hmsc : QD.MscEquationClaim.Stmt) {lo hi : ℝ} (hlo : -2 < lo) (hle : lo ≤ hi) (hhi : hi < 2) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ E ∈ Set.Icc lo hi, v₀ ≤ vStarReal E ∧ vStarReal E ≤ 1 := by
  have hb : ∀ E ∈ Set.Icc lo hi, -2 < E ∧ E < 2 := fun E hE =>
    ⟨hlo.trans_le hE.1, hE.2.trans_lt hhi⟩
  have hv : ∀ E ∈ Set.Icc lo hi, vStarReal E = Real.sqrt (4 - E ^ 2) / 2 ∧ 0 < vStarReal E := fun E hE =>
    (hmsc.2 E (hb E hE).1 (hb E hE).2).2.2
  have hcont : ContinuousOn (fun E : ℝ => Real.sqrt (4 - E ^ 2) / 2) (Set.Icc lo hi) := by fun_prop
  obtain ⟨E₀, hE₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hle) hcont
  refine ⟨vStarReal E₀, (hv E₀ hE₀).2, fun E hE => ⟨?_, ?_⟩⟩
  · rw [(hv E₀ hE₀).1, (hv E hE).1]
    exact isMinOn_iff.1 hmin E hE
  · rw [(hv E hE).1]
    have : Real.sqrt (4 - E ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg E]⟩
    linarith

theorem proof : QD.PHomog.Stmt → QD.MscEquationClaim.Stmt → QD.AhomExists.Stmt → QD.M12rangeClaim.Stmt := by
  intro hP hmsc hA cstar hc hc12 lo hi hlo hle hhi
  refine ⟨exists_vStar hmsc hlo hle hhi, ?_⟩
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, H⟩ := hP cstar hc hc12 lo hi hlo hle hhi
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp k1 k2 k3 k4 hν' hγ' Cemp h1 h2 h3 h4 => ?_⟩
  obtain ⟨C, HC⟩ := H p hp k1 k2 k3 k4 hν' hγ' Cemp h1 h2 h3 h4
  intro B μ Rdep hμ
  obtain ⟨M₀, HM⟩ := HC Rdep
  have hlim : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-(0.38 : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.38 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
    simpa using this
  obtain ⟨M₁, HM₁⟩ := eventually_atTop.1 (hlim.eventually_le_const (half_pos hc))
  refine ⟨max M₀ M₁, fun M hM E hE j => ?_⟩
  intro J sol hsol A hAmat
  obtain ⟨-, -, hcoef, -⟩ :=
    HM μ hμ M (le_trans (le_max_left _ _) hM) E (mem_intervalSym_Icc hlo hhi hE) j sol hsol
  obtain ⟨hpos, -, hhom⟩ := hcoef A hAmat
  obtain ⟨ahom, hahom⟩ := (hA μ cstar Rdep hμ).1
  obtain ⟨herr, hloew⟩ := hhom ahom hahom
  have hsmall := herr.trans (HM₁ M (le_trans (le_max_right _ _) hM))
  have hnorm : 0 ≤ matOpNorm (A - ahom) := norm_nonneg _
  have hmass := abs_le.1 (show |massJ (inputLaw μ) sol E J - 1| ≤ cstar / 2 by
    exact le_trans (le_add_of_nonneg_left hnorm) hsmall)
  have hmat : matOpNorm (A - ahom) ≤ cstar / 2 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hsmall
  refine ⟨by linarith [hmass.1], by linarith [hmass.2], hAmat.1, fun ξ => ?_⟩
  have hξ : 0 ≤ dotProduct ξ ξ := Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
  have hq := abs_le.1 ((QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm (A - ahom) ξ).trans
    (mul_le_mul_of_nonneg_right hmat hξ))
  rw [sub_mulVec, dotProduct_sub] at hq
  have hl := hloew ξ
  constructor
  · nlinarith [hq.1, hl.1]
  · nlinarith [hq.2, hl.2]

end QD.M12rangeClaim
