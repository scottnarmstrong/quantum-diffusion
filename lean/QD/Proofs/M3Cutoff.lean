module

public import QD.Proofs.M3Cutoff.Point
public import QD.Proofs.M3Cutoff.Live
public import QD.Proofs.M3Cutoff.Prob
public import QD.Proofs.M3Cutoff.Facts
public import QD.Proofs.M3Cutoff.Constants
public import QD.Statements.M3.M3Cutoff
public import QD.Statements.M2.M2Interp
public import QD.Statements.Exist.ExistDampedMoment
public import QD.Statements.Exist.ExitStopping
public import QD.Lib.ItoTools
public import QD.Lib.Ito
public import QD.Lib.Lattice
public import QD.Lib.M6Path
public import QD.Lib.PersistShared
public import QD.Lib.BranchMeasurable

/-!
# Proof of Lemma 7.13, `QD.M3Cutoff.Stmt`

 .

1. Constants. `QD.M3Noise.Stmt`, `QD.M3Residual.Stmt`, `QD.M3Ward.Stmt` at one live time (`point_bounds`):
   `𝒱(X') ≤ C_N R^{12} υ h⁶`, `‖X_res‖ ≤ C_R R^{1000} υ h⁴`, and the solves at `G`, `G^*` invertible. The smooth multiplier bound
   (the input `M7aFourierCutoffClaim`; it is the bound cited from Lemma 6.4 at the proof of Lemma 7.13) with one constant
   `K` for the three directions; `C₂₀₀ = K(2√C_N + C_R)`, `C = 4`, `c = 1`.
2. At a live time (`h₀ ≤ h ≤ 2h₀`, `υ ≤ υ_*`): the cut-off part of the noise has `𝒱 ≤ 4K²(n'/h₀)^{400} C_N R^{12} υ_* h₀²`, so the
   full displaced noise has `𝒱 ≤ 2 · that + 2β` (`variance_at`, triangle inequality for the concatenations); the cut-off part of
   the drift has norm `≤ 4K(n'/h₀)^{200} C_R R^{1000} υ_* h₀²` (`drift_at`). The time is at most `h₀^{-2}` (`height_facts`).
3. Lemma 6.6 for the martingale `Mart` of `QD.M3.IsDampedMoment` with `b = 2 · 4K²q²C_N R^{12}υ_*h₀² + 2β ≥ 0` on
   `[s_in, s_end]` (zero integrand off the live times; `β ≥ 0`), `v₀ = 8K²q²C_N R^{12}υ_* + 2u₁² > 0`, `u = √(2wv₀)`: tail
   `2|Λ|e^{-w} P(A)` (`maximal_tail`), `|Λ| = n³`.
4. On the almost sure event where the Brownian paths and `Mart` are continuous and `Mart(s_in) = 0` (`ae_eq_zero_of_vanish`), and
   off the tail event: `‖Mart‖ ≤ u` on `[s_in, σ]`; the residual drift is continuous there (`continuousOn_residual`); the Duhamel
   identity (`QD.Lib.MomentDuhamel`) gives `Δᵢ ≤ 2u + ∫‖full drift‖ ≤ 2u + 4Kq C_R R^{1000}υ_* + u₂` (`omega_bound`), and
   `final_arith` bounds this by the right side of (7.51).

Unused inputs: Lemma 6.4 (its Lean statement does not contain the smooth multiplier bound), `ExistDampedMoment`,
`ExitStopping`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M3Cutoff

theorem proof : QD.M2Interp.Stmt → QD.M2Maximal.Stmt → QD.M3Noise.Stmt → QD.M3Residual.Stmt → QD.M3Ward.Stmt →
    QD.M7aFourierCutoffClaim.Stmt → QD.ExistDampedMoment.Stmt → QD.ExitStopping.Stmt → QD.ExistResidualDrift.Stmt →
    QD.ItoIntegralExists.Stmt → QD.M3Cutoff.Stmt := by
  intro _ hmax hN hRes hWard hF _ _ hResD hEx cstar hc0 hc1 a b ha hab hb
  obtain ⟨Kn, Kr, L₀, ε₂₀, hKn, hKr, hL₀, hε₂₀, hpt⟩ := point_bounds hN hRes hWard hc0 hc1 ha hab hb
  refine ⟨4, 1, L₀, ε₂₀, by norm_num, one_pos, hL₀, hε₂₀, fun χ hχ => ?_⟩
  obtain ⟨Cf, hCf, hK⟩ := exists_multBound_all hF hχ
  refine ⟨Cf * (2 * √Kn + Kr), by positivity, ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε0 hε n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 Ω mΩ P ℱ W hW sIn sEnd σ hσ hsσ hEnd hηEnd
    H' g υ υstar n' S Wc z m R h h₀ G Gc live hHm hHh hHf hgad hgc hυad hυsm h1 h2 h3 h4 hlive i cut Nc Dc β u₁ u₂
    hβm hβ0 hu₁m hu hβlive hβint hDcint Yi hYi w hw A hA
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · rw [Set.eq_empty_of_isEmpty (A ∩ _), measure_empty]
    exact zero_le
  have hse : sIn ≤ sEnd := (hsσ ω₀).1.trans (hsσ ω₀).2
  obtain ⟨hpos, hhb, hlen⟩ := height_facts hη0 hEnd hηEnd hse h2
  have hh₀ : 0 < h₀ := by linarith
  have hn'0 : 0 < n' := by linarith
  have hR1 : 1 ≤ M3.lengthR L ν₀ := Real.one_le_rpow (by linarith) hν0.le
  have hR0 : 0 < M3.lengthR L ν₀ := by linarith
  have hq0 : 0 < (n' / h₀) ^ 200 := by positivity
  have hle1 : ∀ t ω, t ≤ σ ω → (t : ℝ) ≤ 1 := fun t ω ht => (NNReal.coe_le_coe.2 (ht.trans (hsσ ω).2)).trans hEnd
  have hHherm : ∀ t ω, sIn ≤ t → (H' t ω).IsHermitian := fun t ω ht => by
    rw [hHf t ω ht]
    exact (hHh ω).add (QD.Lib.M6Path.isHermitian_input S fun ι => Wc ι t ω - Wc ι sIn ω)
  have hP := fun t ω (hl : live t ω) => hpt ν₀ hν0 hν1 L hL ε₂ hε0 hε n Λ hΛ c hc hdeg M hM (H' t ω) (hHherm t ω hl.1) t
    t.2 (hle1 t ω hl.2) E η hE hη0 hη1 (g t ω) (hlive t ω hl).1 (υ t ω) (hlive t ω hl).2.1
    ((hlive t ω hl).2.2.1.trans (hlive t ω hl).2.2.2.1) (hlive t ω hl).2.2.2.2.1 (hlive t ω hl).2.2.2.2.2
  have hυs : ∀ ω, 0 < υstar ω := fun ω =>
    (hlive sIn ω ⟨le_rfl, (hsσ ω).1⟩).2.1.trans_le (hlive sIn ω ⟨le_rfl, (hsσ ω).1⟩).2.2.1
  have hWc : IsBrownianFamily P ℱ Wc := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨Mart, hMart, hYeq⟩ := hYi
  set q := (n' / h₀) ^ 200 with hqdef
  set v₀ : Ω → ℝ := fun ω => 8 * Cf ^ 2 * q ^ 2 * Kn * M3.lengthR L ν₀ ^ 12 * υstar ω + 2 * u₁ ω ^ 2 with hv₀
  set bb : ℝ≥0 → Ω → ℝ := fun s ω =>
    2 * (4 * Cf ^ 2 * q ^ 2 * Kn * M3.lengthR L ν₀ ^ 12 * υstar ω * h₀ ^ 2) + 2 * β s ω with hbb
  -- the bracket bound on `[s_in, s_end]`
  have hcond : ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ => bb s.toNNReal ω) volume sIn sEnd ∧
      timeIntegral (fun s => bb s ω) sIn sEnd ≤ v₀ ω ∧
      ∀ s, sIn ≤ s → s ≤ sEnd → familyVariance (fun ι => if sIn < s ∧ s ≤ σ ω then
        (((heightLength (1 - s) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S s (G s ω) (Gc s ω) ι)
        else 0) ≤ bb s ω := by
    refine ae_of_all _ fun ω => ⟨intervalIntegrable_const.add ((hβint ω).1.const_mul 2), ?_, fun s hs1 hs2 => ?_⟩
    · have hX0 : 0 ≤ Cf ^ 2 * q ^ 2 * Kn * M3.lengthR L ν₀ ^ 12 * υstar ω := by
        have := hυs ω
        positivity
      have hβi := (hβint ω).2
      unfold timeIntegral at hβi ⊢
      rw [intervalIntegral.integral_add intervalIntegrable_const ((hβint ω).1.const_mul 2), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul]
      have hl := mul_le_mul_of_nonneg_left hlen hX0
      simp only [hv₀]
      nlinarith
    · have hbb0 : 0 ≤ bb s ω := by
        have := hυs ω
        have := hβ0 s ω
        simp only [hbb]
        positivity
      by_cases hl : sIn < s ∧ s ≤ σ ω
      · simp only [hl.1, hl.2, and_self, ↓reduceIte]
        have hlv : live s ω := ⟨hl.1.le, hl.2⟩
        have hb := hhb s hs1 hs2
        refine (variance_at (hK i) hCf.le hn'0 hh₀ hb.1 hb.2 (hlive s ω hlv).2.1.le (hlive s ω hlv).2.2.1 hKn.le _
          (hP s ω hlv).1 (hβlive s ω hlv)).trans (le_of_eq ?_)
        simp only [hbb, hqdef]
        ring
      · simp only [hl, ↓reduceIte]
        refine le_of_eq_of_le ?_ hbb0
        simp [familyVariance, matOpNorm]
  have hbm : ∀ s, Measurable[ℱ sIn] (bb s) := fun s =>
    (((measurable_const.mul hυsm).mul measurable_const).const_mul 2).add ((hβm s).const_mul 2)
  have hvm : Measurable[ℱ sIn] v₀ := (measurable_const.mul hυsm).add ((hu₁m.pow_const 2).const_mul 2)
  have hv0 : ∀ ω, 0 < v₀ ω := fun ω => by
    have h8 : 0 < 8 * Cf ^ 2 * q ^ 2 * Kn * M3.lengthR L ν₀ ^ 12 * υstar ω :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hCf 2)) (pow_pos hq0 2)) hKn)
        (pow_pos hR0 12)) (hυs ω)
    exact add_pos_of_pos_of_nonneg h8 (by positivity)
  have htail := maximal_tail hmax hWc hMart hse hbm hvm hv0 hcond (by linarith : (0 : ℝ) < w) hA
  -- the almost sure event
  have hvan : ∀ ι (t : ℝ≥0) ω, t ≤ sIn → (if sIn < t ∧ t ≤ σ ω then
      (((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G t ω) (Gc t ω) ι)
      else 0) = 0 := fun ι t ω ht => by
    simp only [not_lt.2 ht, false_and, ↓reduceIte]
  have hgood : ∀ᵐ ω ∂P, (∀ ι, Continuous fun t => Wc ι t ω) ∧ (Continuous fun t => Mart t ω) ∧ Mart sIn ω = 0 := by
    filter_upwards [ae_all_iff.2 fun ι => (hWc.2.1 ι).cont, QD.Lib.Ito.ae_continuous_of_isItoIntegral hMart,
      ae_eq_zero_of_vanish hEx hWc hMart hvan] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- off the tail event and on the almost sure event, `Δᵢ` is bounded
  have hsub : A ∩ {ω | ENNReal.ofReal (Cf * (2 * √Kn + Kr) * (n' / h₀) ^ 200 * M3.incrementBound 4 R w (υstar ω) +
        4 * √w * u₁ ω + u₂ ω) < M3.dampedSup Yi sIn σ ω} ⊆
      (A ∩ {ω | ENNReal.ofReal (√(2 * w * v₀ ω)) ≤ ⨆ s ∈ Set.Icc sIn sEnd, ‖Mart s ω - Mart sIn ω‖ₑ}) ∪
        {ω | ¬((∀ ι, Continuous fun t => Wc ι t ω) ∧ (Continuous fun t => Mart t ω) ∧ Mart sIn ω = 0)} := by
    rintro ω ⟨hωA, hωb⟩
    by_cases hg : (∀ ι, Continuous fun t => Wc ι t ω) ∧ (Continuous fun t => Mart t ω) ∧ Mart sIn ω = 0
    swap
    · exact Or.inr hg
    refine Or.inl ⟨hωA, ?_⟩
    obtain ⟨hgW, hMc, hM0⟩ := hg
    by_contra hbad0
    have hbad : (⨆ s ∈ Set.Icc sIn sEnd, ‖Mart s ω - Mart sIn ω‖ₑ) < ENNReal.ofReal (√(2 * w * v₀ ω)) :=
      not_le.1 hbad0
    have hmart : ∀ t ∈ Icc sIn (σ ω), ‖Mart t ω‖ ≤ √(2 * w * v₀ ω) := by
      intro t ht
      have h1 := lt_of_le_of_lt (le_iSup₂ (f := fun s (_ : s ∈ Icc sIn sEnd) => ‖Mart s ω - Mart sIn ω‖ₑ) t
        ⟨ht.1, ht.2.trans (hsσ ω).2⟩) hbad
      rw [hM0, sub_zero, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at h1
      exact h1.le
    have hHc : ContinuousOn (fun t => H' t ω) (Icc sIn (σ ω)) := by
      have hc : Continuous fun t => H' sIn ω + QD.Lib.M6Path.input S (fun ι => Wc ι t ω - Wc ι sIn ω) :=
        continuous_const.add ((QD.Lib.M6Path.continuous_input S).comp
          (continuous_pi fun ι => (hgW ι).sub continuous_const))
      refine hc.continuousOn.congr fun t ht => ?_
      rw [hHf t ω ht.1]
      rfl
    have hX := continuousOn_residual hResD hc0 hc1 hΛ hc hdeg hM z hHc (hgc ω)
      (fun t ht => (QD.Lib.BranchMeasurable.branchOpen_of_branch (hlive t ω ht).1).1) (fun t ht => (hP t ω ht).2.2)
    have hdrift : ∀ t ∈ Icc sIn (σ ω), ‖(((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) •
        siteDisplace (Pi.single i 200) (M3.residualDrift S t (G t ω) (G t ω)ᴴ Finset.univ)‖ ≤
        4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω * h₀ ^ 2 + matOpNorm (Dc t ω) := fun t ht => by
      have hb := hhb t ht.1 (ht.2.trans (hsσ ω).2)
      exact drift_at (hK i) hCf.le hn'0 hh₀ hb.1 hb.2 hR0.le (hlive t ω ht).2.1.le (hlive t ω ht).2.2.1 hKr.le _
        (hP t ω ht).2.1
    have hob := omega_bound (hsσ ω).1 (fun t ht => hpos t (ht.2.trans (hsσ ω).2)) hX hMc.continuousOn hM0
      (fun t ht => hYeq t ω ht) hmart hdrift (hDcint ω)
    have hK₂ : 4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω * h₀ ^ 2 * ((σ ω : ℝ) - sIn) ≤
        4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω := by
      have hσle : ((σ ω : ℝ) - sIn) * h₀ ^ 2 ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_le_coe.2 (hsσ ω).2]) (sq_nonneg _)) hlen
      have hX0 : 0 ≤ 4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hq0.le) hKr.le) (pow_nonneg hR0.le _))
          (hυs ω).le
      calc 4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω * h₀ ^ 2 * ((σ ω : ℝ) - sIn) =
            (4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω) * (((σ ω : ℝ) - sIn) * h₀ ^ 2) := by ring
        _ ≤ (4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω) * 1 := mul_le_mul_of_nonneg_left hσle hX0
        _ = 4 * Cf * q * Kr * M3.lengthR L ν₀ ^ 1000 * υstar ω := mul_one _
    have hfin := final_arith hCf.le hq0.le hKn.le hKr.le hR1 (hυs ω).le (by linarith : (0 : ℝ) ≤ w) (hu ω).1
    refine hωb.not_ge (hob.trans (ENNReal.ofReal_le_ofReal ?_))
    simp only [hv₀] at hfin ⊢
    linarith
  calc P (A ∩ {ω | ENNReal.ofReal (Cf * (2 * √Kn + Kr) * (n' / h₀) ^ 200 * M3.incrementBound 4 R w (υstar ω) +
        4 * √w * u₁ ω + u₂ ω) < M3.dampedSup Yi sIn σ ω})
      ≤ P ((A ∩ {ω | ENNReal.ofReal (√(2 * w * v₀ ω)) ≤ ⨆ s ∈ Set.Icc sIn sEnd, ‖Mart s ω - Mart sIn ω‖ₑ}) ∪
        {ω | ¬((∀ ι, Continuous fun t => Wc ι t ω) ∧ (Continuous fun t => Mart t ω) ∧ Mart sIn ω = 0)}) :=
        measure_mono hsub
    _ ≤ P (A ∩ {ω | ENNReal.ofReal (√(2 * w * v₀ ω)) ≤ ⨆ s ∈ Set.Icc sIn sEnd, ‖Mart s ω - Mart sIn ω‖ₑ}) +
        P {ω | ¬((∀ ι, Continuous fun t => Wc ι t ω) ∧ (Continuous fun t => Mart t ω) ∧ Mart sIn ω = 0)} :=
        measure_union_le _ _
    _ = P (A ∩ {ω | ENNReal.ofReal (√(2 * w * v₀ ω)) ≤ ⨆ s ∈ Set.Icc sIn sEnd, ‖Mart s ω - Mart sIn ω‖ₑ}) := by
        rw [ae_iff.1 hgood, add_zero]
    _ ≤ ENNReal.ofReal (2 * Λ.card * Real.exp (-w)) * P A := htail
    _ ≤ ENNReal.ofReal (4 * (n : ℝ) ^ 3 * Real.exp (-(1 * w))) * P A := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        rw [QD.Lib.PersistShared.card_cube hΛ, one_mul]
        push_cast
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3, Real.exp_pos (-w)]

end QD.M3Cutoff
