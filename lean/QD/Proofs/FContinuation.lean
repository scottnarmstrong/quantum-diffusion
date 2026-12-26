module

public import QD.Proofs.FContinuation.AUnion
public import QD.Proofs.FContinuation.BUnion
public import QD.Proofs.FContinuation.CUnion

/-!
# Proof of proposition 11.5 (Proposition 11.5): one doubling along the continuation

Paper proof. On the event `B`, up to `σ`, the hypotheses of the statement give the
stop condition, the range one of the input and the selected trace fields (`hyp_facts`). Part (a) fails with probability at
most `K exp(K R - c J^{0.00005})` given `𝔉_{s_J}` (`partA_union`, Steps 1 and 4), part (b) likewise (`partB_union`, Steps 2
and 4), part (c) with probability at most `19 exp(19 R - J^{0.00005})` (`partC_union`, Step 3), with `R = J^{ν₀}`. The sum
is at most `exp(-J^{0.00004})` for large `J` (`failure_sum` ). For `M = 0` the event is empty (`false_of_M_zero`).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.CubeBox

/-- One failure bound is below the common one. -/
lemma exp_term_le {k c K κ R w : ℝ} (hk : 0 ≤ k) (hkK : k ≤ K) (hκ : κ ≤ c) (hR : 0 ≤ R) (hw : 0 ≤ w) :
    k * Real.exp (k * R - c * w) ≤ K * Real.exp (K * R - κ * w) := by
  refine mul_le_mul hkK (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hk.trans hkK)
  nlinarith [mul_nonneg (sub_nonneg.2 hkK) hR, mul_nonneg (sub_nonneg.2 hκ) hw]

/-- The sum of the three failure bounds. -/
lemma three_terms_le {kA cA kB cB K κ R w : ℝ} (hkA : 0 ≤ kA) (hkB : 0 ≤ kB) (hK : kA + kB + 19 ≤ K) (hκA : κ ≤ cA)
    (hκB : κ ≤ cB) (hκ1 : κ ≤ 1) (hR : 0 ≤ R) (hw : 0 ≤ w) :
    kA * Real.exp (kA * R - cA * w) + kB * Real.exp (kB * R - cB * w) + 19 * Real.exp (19 * R - w) ≤
      3 * K * Real.exp (3 * K * R) * Real.exp (-(κ * w)) := by
  have h1 := exp_term_le hkA (by linarith) hκA hR hw (K := K)
  have h2 := exp_term_le hkB (by linarith) hκB hR hw (K := K)
  have h3 := exp_term_le (k := 19) (c := 1) (by norm_num) (by linarith) hκ1 hR hw (K := K)
  rw [one_mul] at h3
  have h4 : K * Real.exp (K * R - κ * w) ≤ K * (Real.exp (3 * K * R) * Real.exp (-(κ * w))) := by
    rw [← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ K by linarith) hR]
  nlinarith

theorem proof : QD.M1Path.Stmt → QD.M2Boxes.Stmt → QD.M2Continuation.Stmt → QD.M2Ito.Stmt → QD.M2Maximal.Stmt →
    QD.ContinuationCoefficients.Stmt → QD.ContinuationLocal.Stmt → QD.M2Localization.Stmt → QD.Increments.Stmt →
    QD.Orbitalbounds.Stmt → QD.Stability.Stmt → QD.M3DistanceboundClaim.Stmt → QD.M7aFourierCutoffClaim.Stmt →
    QD.M7aInversesClaim.Stmt → QD.AugmentBrownian.Stmt → QD.ExitStopping.Stmt → QD.WardPairClaim.Stmt →
    QD.BrownianRightCont.Stmt →
    QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.FContinuation.Stmt := by
  intro hpath hboxes hcont hito hmax hcoef hloc hlocz hInc hob hstab hdist hF hinv haug hex hward hrc hIF hIE cstar hc0 hc1 a b ha hab hb Cgrid hCg qStar hq Cd hCd further hfur ν₀ hν0 hν1
  obtain ⟨KA, cA, εA, JA, hKA, hcA, hεA, hPA⟩ := partA_union hInc hob hstab haug hrc hex hc0 hc1 ha hab hb hq hCd hfur
  obtain ⟨εB, hεB, hPB⟩ := partB_union hpath hboxes hcont hito hmax hcoef hloc hlocz hInc hob hstab hdist hF hinv haug
    hex hward hrc hIF hIE hc0 hc1 ha hab hb hCg hq hCd hfur hν0 hν1
  obtain ⟨εC, hεC, hPC⟩ := partC_union hcoef hloc hF hIE hmax hex haug hrc hstab hc0 hc1 ha hab hb hCg hq hCd hfur
    hν0 hν1
  refine ⟨min εA (min εB εC), lt_min hεA (lt_min hεB hεC), fun ε₂ hε0 hε => ?_⟩
  obtain ⟨KB, cB, JB, hKB, hcB, hPB'⟩ := hPB ε₂ hε0 (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨JC, hPC'⟩ := hPC ε₂ hε0 (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεA' : ε₂ ≤ εA := hε.trans (min_le_left _ _)
  set K : ℝ := KA + KB + 19 with hK
  set κ : ℝ := min cA (min cB 1) with hκ
  have hK0 : 0 < 3 * K := by positivity
  have hκ0 : 0 < κ := lt_min hcA (lt_min hcB one_pos)
  obtain ⟨JF, -, hfail⟩ := failure_sum hK0 hκ0
  refine ⟨max (max JA JB) (max JC (max JF 2)), ?_⟩
  intro M J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ hσr S 𝒬 R msc mscLow hgt GP B hB Y hY Good A hA
  classical
  have hJA : JA ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ)
  have hJB : JB ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have hJC : JC ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJF : JF ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJ))
  have hJ2 : 2 ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJ))
  obtain ⟨-, -, -, hn1, -, -, -, -, -, -, -⟩ := setting_facts hset hUc
  obtain ⟨hF1, -⟩ := finalTime_le_one hn1 η
  rw [← hsF] at hF1
  have hbox := isBox_of_isCubeOfSide hΛ hn1
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos (by linarith) ν₀
  -- the three failure events
  set EA : Set Ω := A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
      ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z ∈ U, ∃ x y : Λ,
        J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) <
          matOpNorm (block (GP z s₂ ω - GP z s₁ ω) x y)} with hEA
  set EB : Set Ω := A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
      ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z₁ ∈ U, ∃ z₂ ∈ U,
        ¬ bOk (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
          (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂
          (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))} with hEB
  set EC : Set Ω := A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
      ∃ z ∈ U, ∃ i : Fin 3, ¬ M3.dampedSup (Y k z i) sa (fun ω' => min sb (σ ω')) ω ≤
        ENNReal.ofReal (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))} with hEC
  have hsub : A ∩ B ∩ {ω | ¬ Good ω} ⊆ EA ∪ EB ∪ EC := by
    rintro ω ⟨⟨hωA, hωB⟩, hG⟩
    by_contra hnot
    apply hG
    intro k sa sb h1 h2 h3 h4 s₁ s₂ g1 g2 g3 g4
    refine ⟨fun z hz x y => ?_, fun z₁ hz₁ z₂ hz₂ => ?_, fun z hz i => ?_⟩
    · by_contra hlt
      exact hnot (Or.inl (Or.inl ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3, g4, z, hz, x, y,
        not_le.1 hlt⟩))
    · by_contra hbad
      exact hnot (Or.inl (Or.inr ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3, g4, z₁, hz₁, z₂, hz₂,
        hbad⟩))
    · by_contra hbad
      exact hnot (Or.inr ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, z, hz, i, hbad⟩)
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · -- no trace field satisfies the conditions of the evolution for `M = 0`
    subst hM0
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨⟨-, hω⟩, -⟩
    obtain ⟨x⟩ := QD.Lib.FContinuationShared.nonempty_of_cube hΛ hn1
    obtain ⟨z, hz⟩ : ∃ z, z ∈ U := by
      rcases hUc with ⟨-, E, rfl⟩ | ⟨-, ⟨hlen, -⟩, -⟩
      · exact ⟨_, List.mem_singleton_self _⟩
      · rcases hlen with h | h <;> exact List.exists_mem_of_length_pos (by omega)
    have h := hB ω hω sJ le_rfl (hσr ω).1 z hz
    exact false_of_M_zero hR x h.1 h.2.2.2.1
  obtain ⟨hok, hrng, hsel⟩ := hyp_facts hstab hc0 hc1 hbox hc hdeg hM hBI hF1 hr₀ (fun ω => (hσr ω).2) hB
  have hGP : ∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U, GP z t ω = selR c t z (H' t ω) := by
    intro ω hω t h1 h2 z hz
    change shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω) = _
    rw [hsel ω hω t h1 h2 z hz]
    rfl
  have hA' := hPA ε₂ hε0 hεA' ν₀ M J hJA n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI σ hσ
    (fun ω => (hσr ω).2) B hok hrng GP hGP A hA
  have hB' := hPB' M J hJB n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ hσr
    B hB A hA
  have hC' := hPC' M J hJC n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσr
    B hB Y hY A hA
  have hw0 : 0 ≤ J ^ (0.00005 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hsum := three_terms_le (kA := KA) (cA := cA) (kB := KB) (cB := cB) (K := K) (κ := κ) hKA.le hKB.le le_rfl
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hR.le hw0
  have hfin := hfail J hJF ν₀ hν0 hν1 (J ^ ν₀) le_rfl
  calc P (A ∩ B ∩ {ω | ¬ Good ω}) ≤ P (EA ∪ EB ∪ EC) := measure_mono hsub
    _ ≤ P EA + P EB + P EC := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (KA * Real.exp (KA * J ^ ν₀ - cA * J ^ (0.00005 : ℝ))) * P A +
        ENNReal.ofReal (KB * Real.exp (KB * J ^ ν₀ - cB * J ^ (0.00005 : ℝ))) * P A +
        ENNReal.ofReal (19 * Real.exp (19 * J ^ ν₀ - J ^ (0.00005 : ℝ))) * P A := add_le_add (add_le_add hA' hB') hC'
    _ = ENNReal.ofReal (KA * Real.exp (KA * J ^ ν₀ - cA * J ^ (0.00005 : ℝ)) +
        KB * Real.exp (KB * J ^ ν₀ - cB * J ^ (0.00005 : ℝ)) +
        19 * Real.exp (19 * J ^ ν₀ - J ^ (0.00005 : ℝ))) * P A := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00004 : ℝ)))) * P A := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact hsum.trans hfin

end QD.FContinuation
