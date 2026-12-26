module

public import QD.Proofs.Propagation.ClauseTStrict

/-!
# Proposition 11.1: the kernel bounds of Definition 8.9 are strict along a tracked path

proof of Proposition 11.1. At every time `s` of `[s_J, T]` of a tracked path, for `z ∈ U` and `ε₂ ≤ 3` strictly
above Step 1's bound `C_dist μ + C J^{-0.1}` (`C = cBig`; the common stop is taken at `ε₂ = min εStop (2C'(μ + J^{-0.1}))`):
`‖X⁺ - K⁺‖ ≤ (C_dist μ + C J^{-0.1}) h² < ε₂ h²`, the same for `X⁺⁺` (`clause_dist`), and `‖X⁺‖ < 4h²` (`‖K⁺‖ ≤ h²`).
With `clauseT_block`, `clauseT_im` (`ClauseTCore.lean`) and `h ≤ n` (monotone in the time up to `s_fin`), these are all the
bounds of `M4.EvolutionCore` at a contact time, strict.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ}
  {J ν₀ R' ε₂ εd μ : ℝ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {sJ sF T : ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- `(τ + η) ‖Y‖ < e` gives `‖Y‖ < e h²`. -/
lemma norm_lt_mul_sq {s e : ℝ} (hpos : 0 < 1 - s + η) {Y : Matrix Λ Λ ℂ} (h : (1 - s + η) * matOpNorm Y < e) :
    matOpNorm Y < e * heightLength (1 - s) η ^ 2 := by
  rw [QD.Lib.Moment.heightLength_sq hpos, ← div_eq_mul_inv, lt_div_iff₀ hpos]
  linarith only [h]

/-- **The kernel bounds of Definition 8.9 are strict** along a tracked path, below any `ε₂` above Step 1's
bound
`C_dist μ + C J^{-0.1}` (`clause_dist` with `C = cBig`). -/
theorem clauseT_evol (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {q₀ : ℕ} (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    (hεd : εd ≤ εDist hy B qStar Cd) (hμ0 : 0 ≤ μ)
    (hε₂ : cDist hy B * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) < ε₂) (hε₃ : ε₂ ≤ 3) {s : ℝ≥0} (h1 : sJ ≤ s)
    (h2 : s ≤ T) {z : ℂ} (hz : z ∈ U) :
    matOpNorm (twoRes (resOf (walkMatrix c Λ) (H s) s z) (resOf (walkMatrix c Λ) (H s) s z)ᴴ -
        walkKernel (walkMatrix c Λ) s (mscOf z) (conj (mscOf z))) < ε₂ * heightLength (1 - (s : ℝ)) η ^ 2 ∧
      matOpNorm (twoRes (resOf (walkMatrix c Λ) (H s) s z) (resOf (walkMatrix c Λ) (H s) s z) -
        walkKernel (walkMatrix c Λ) s (mscOf z) (mscOf z)) < ε₂ * heightLength (1 - (s : ℝ)) η ^ 2 ∧
      matOpNorm (twoRes (resOf (walkMatrix c Λ) (H s) s z) (resOf (walkMatrix c Λ) (H s) s z)ᴴ) <
        4 * heightLength (1 - (s : ℝ)) η ^ 2 := by
  obtain ⟨-, -, g, -, eg, -, hcore, -, -⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hbr : ∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (branchOf (walkMatrix c Λ) (H s) s z) :=
    fun z hz => eg z hz ▸ (hcore z hz).1
  obtain ⟨hdo, hds⟩ := clause_dist hy hward hst hM le_rfl hI hTF hT hεR hβ hεd s h1 h2 _ hbr z hz z hz
  have hpos : 0 < 1 - (s : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 (h2.trans hTF))
  have hJ0 : 0 ≤ J ^ (-0.1 : ℝ) := Real.rpow_nonneg (by linarith only [hst.two_le]) _
  have he0 : 0 ≤ cDist hy B * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) :=
    add_nonneg (mul_nonneg (cDist_pos hy B).le hμ0) (mul_nonneg (cBig_pos hy B qStar Cd ν₀).le hJ0)
  -- the conjugate pair
  have k1 := mul_norm_le_of_distOpp he0 hdo
  rw [norm_specGap_conj, hst.im_eq z hz, abs_of_nonneg hst.eta_nonneg, mscLowOf_eq_conj] at k1
  have ha := norm_lt_mul_sq hpos (k1.trans_lt hε₂)
  -- the repeated pair
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (height_ratio_sq_le hst h1 (h2.trans hTF))
    (cDist_pos hy B).le) hμ0
  rw [mul_one] at hr
  have hb := norm_lt_mul_sq hpos (show (1 - (s : ℝ) + η) * _ < ε₂ from
    hds.trans_lt (by linarith only [hr, hε₂]))
  refine ⟨ha, hb, ?_⟩
  -- `‖X⁺‖ ≤ ‖K⁺‖ + ‖X⁺ - K⁺‖`, `‖K⁺‖ ≤ h²`
  have hK : matOpNorm (walkKernel (walkMatrix c Λ) s (mscOf z) (conj (mscOf z))) ≤ heightLength (1 - (s : ℝ)) η ^ 2 := by
    rw [mscOf_eq_mval (hst.im_eq z hz), QD.Lib.Moment.matOpNorm_eq_norm]
    exact (QD.Lib.Moment.walkKernel_norm_le (hst.re_abs_le z hz) (Standing.max_abs_lt_two (B := B)) hst.eta_nonneg
      hst.eta_le_one (fun x j => B.hc0.le.trans (hst.hc x j)) hst.hdeg s.2 hpos).2
  have hh : 0 ≤ heightLength (1 - (s : ℝ)) η ^ 2 := sq_nonneg _
  have h3 : ε₂ * heightLength (1 - (s : ℝ)) η ^ 2 ≤ 3 * heightLength (1 - (s : ℝ)) η ^ 2 :=
    mul_le_mul_of_nonneg_right hε₃ hh
  have ht := norm_sub_norm_le (twoRes (resOf (walkMatrix c Λ) (H s) s z) (resOf (walkMatrix c Λ) (H s) s z)ᴴ)
    (walkKernel (walkMatrix c Λ) s (mscOf z) (conj (mscOf z)))
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at ha hK ⊢
  simp only [resOf] at ht ⊢
  linarith only [ht, ha, hK, h3]

end QD.Propagation
