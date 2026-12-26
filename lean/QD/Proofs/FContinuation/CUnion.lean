module

public import QD.Proofs.FContinuation.CTime
public import QD.Proofs.FContinuation.CInterval
public import QD.Proofs.FContinuation.CGP
public import QD.Proofs.FContinuation.FromStmt
public import QD.Proofs.FContinuation.Setting

/-!
# Proposition 11.5, part (c): the union over the doubling intervals, parameters and directions

proof of Proposition 11.5. For each doubling interval (fixed by its index `k < n`), parameter `z ∈ U` and direction
`i`, the integrands of (7.47) are bounded at every time of the event (`time_bounds`), the resolvent is continuous along
the continuous Brownian paths (`continuousOn_resolvent_path`), and `interval_bound` bounds the failure probability by
`2|Λ| exp(-J^{0.00005})`. With `n, M ≤ e^{R}` the sum is at most `19 exp(19 R - J^{0.00005})` (`partC_union`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set QD.Lib.DoublingScales
open scoped NNReal ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib.CubeBox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma lt_dampedSup {Ω : Type} {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ} {sa sb : ℝ≥0} {σ : Ω → ℝ≥0} {ω : Ω} {a : ℝ}
    (h : ¬ M3.dampedSup Y sa (fun ω' => min sb (σ ω')) ω ≤ ENNReal.ofReal a) :
    ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧ t ≤ σ ω ∧ a < matOpNorm (Y t ω) := by
  unfold M3.dampedSup at h
  rw [not_le] at h
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 h
  obtain ⟨hmem, ht'⟩ := lt_iSup_iff.1 ht
  exact ⟨t, hmem.1, hmem.2.trans (min_le_left _ _), hmem.2.trans (min_le_right _ _),
    (ENNReal.ofReal_lt_ofReal_iff'.1 ht').1⟩

lemma countC_le {n M : ℕ} {R : ℝ} (hn : 1 ≤ n) (hlog : Real.log (n + M) ≤ R) (hM : (M : ℝ) ≤ R) (u : ℕ)
    (hu : u ≤ 2) (w : ℝ) :
    (n : ℝ) * u * 3 * (2 * (n : ℝ) ^ 3 * Real.exp (-w)) ≤ 19 * Real.exp (19 * R - w) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have h2 : Real.exp (-w) ≤ Real.exp (6 * M - w) :=
    Real.exp_le_exp.2 (by have := (Nat.cast_nonneg M : (0 : ℝ) ≤ M); linarith)
  have hn0 : 0 ≤ (n : ℝ) * u * n ^ 3 := by positivity
  have h3 : 6 * Real.exp (-w) ≤ (n : ℝ) ^ 3 * (6 * Real.exp (6 * M - w)) :=
    calc 6 * Real.exp (-w) ≤ 1 * (6 * Real.exp (6 * M - w)) := by linarith
      _ ≤ (n : ℝ) ^ 3 * (6 * Real.exp (6 * M - w)) := mul_le_mul_of_nonneg_right h1 (by positivity)
  calc (n : ℝ) * u * 3 * (2 * (n : ℝ) ^ 3 * Real.exp (-w)) = ((n : ℝ) * u * n ^ 3) * (6 * Real.exp (-w)) := by ring
    _ ≤ ((n : ℝ) * u * n ^ 3) * ((n : ℝ) ^ 3 * (6 * Real.exp (6 * M - w))) := mul_le_mul_of_nonneg_left h3 hn0
    _ = (n : ℝ) * u * (n ^ 3 * n ^ 3) * (6 * Real.exp (6 * M - w)) := by ring
    _ ≤ (2 * 6 + 7) * Real.exp ((2 * 6 + 7) * R - w) := count_le (by norm_num) hn hlog hM u hu w
    _ = 19 * Real.exp (19 * R - w) := by norm_num

/-- `interval_bound`, with the numbers read at a time of the event (and nothing to prove if there is none). -/
theorem interval_bound' (hIE : QD.ItoIntegralExists.Stmt) (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt)
    (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Wl : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ Wl)
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) {η : ℝ} {sa sb : ℝ≥0}
    (hpos : 0 < 1 - (sb : ℝ) + η) {i : Fin 3} {σ : Ω → ℝ≥0}
    {GP : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hDM : M3.IsDampedMoment P ℱ (fun ι => Wl ι.toLattice) S η i sa (fun ω => min sb (σ ω)) GP
      (fun t ω => (GP t ω)ᴴ) Y)
    {B N : Set Ω} (hN0 : P N = 0)
    (hcont : ∀ ω ∈ B, ω ∉ N → ContinuousOn (fun t => GP t ω) (Icc sa (min sb (σ ω)))) {w : ℝ}
    (htime : ∀ ω ∈ B, ∀ t : ℝ≥0, sa ≤ t → t ≤ sb → t ≤ σ ω →
      (familyVariance (fun ι : CubeDirection Λ M => (((heightLength (1 - (t : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) •
          siteDisplace (Pi.single i 200) (pairNoise S t (GP t ω) (GP t ω)ᴴ ι)) ≤
        heightLength (1 - (sa : ℝ)) η ^ (1.55 : ℝ) ∧
      ‖(((heightLength (1 - (t : ℝ)) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200)
          (M3.residualDrift S t (GP t ω) (GP t ω)ᴴ Finset.univ)‖ ≤ heightLength (1 - (sa : ℝ)) η ^ (1.6 : ℝ) ∧
      IsUnit (1 - ((1 - (t : ℝ) : ℝ) : ℂ) • (twoRes (GP t ω) (GP t ω) * cplx S))) ∧
      4 ≤ heightLength (1 - (sa : ℝ)) η ^ (0.2 : ℝ) ∧ w ≤ heightLength (1 - (sa : ℝ)) η ^ (0.05 : ℝ) / 32)
    (A : Set Ω) (hA : MeasurableSet[ℱ sa] A) :
    P (A ∩ B ∩ {ω | ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧ t ≤ σ ω ∧
        heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) < matOpNorm (Y t ω)}) ≤
      ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-w)) * P A := by
  by_cases hne : ∃ ω ∈ B, ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧ t ≤ σ ω
  · obtain ⟨ω, hω, t, h1, h2, h3⟩ := hne
    obtain ⟨-, h4, hw⟩ := htime ω hω t h1 h2 h3
    exact interval_bound hIE hmax hex haug hrc hW hS hsymm hpos hDM hN0 hcont
      (fun ω hω t h1 h2 h3 => (htime ω hω t h1 h2 h3).1) h4 hw A hA
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨⟨-, hω⟩, t, h1, h2, h3, -⟩
    exact hne ⟨ω, hω, t, h1, h2, h3⟩

/-- **Part (c) for all doubling intervals, parameters and directions.** -/
theorem partC_union (hcoef : QD.ContinuationCoefficients.Stmt) (hloc : QD.ContinuationLocal.Stmt)
    (hF : QD.M7aFourierCutoffClaim.Stmt) (hIE : QD.ItoIntegralExists.Stmt) (hmax : QD.M2Maximal.Stmt)
    (hex : QD.ExitStopping.Stmt) (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {Cgrid : ℝ} (hCg : 0 < Cgrid) {qStar : ℕ}
    (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) :
    ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∃ J₀ : ℝ, ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J → ∀ (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Icc a b) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF →
    (∀ ω, IsRangeOne (H' sJ ω)) →
    ∀ (σ : Ω → ℝ≥0) (gP : ℂ → ℝ≥0 → Ω → Λ → ℂ), (∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) → ∀ B : Set Ω,
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U,
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t z (gP z t ω) ∧
      M4.BasicBounds n J (J ^ ν₀) (heightLength (1 - (t : ℝ)) η)
        (shiftedResolvent (H' sJ ω) (walkMatrix c Λ) sJ z (gP z sJ ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) ∧ M4.OffDiagonalBound (J ^ ν₀) (H' t ω) ∧
      M4.EvolutionCore (walkMatrix c Λ) t η (mscF z) n (J ^ ν₀) ε₂
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (gP z t ω) ∧
      M4.ContinuationTests 1 (walkMatrix c Λ) (gP z sJ ω) (shiftedResolvent (H' sJ ω) (walkMatrix c Λ) sJ z (gP z sJ ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) n J η t sJ sF qStar Cd further ∧
      (∀ z₂ ∈ U,
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z (conj z₂) (mscF z) (mscLowF z₂) (gP z t ω)
            (fun x => conj (gP z₂ t ω x))
            (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
              (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z₂ (gP z₂ t ω))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        distSame (1 - t) η (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
            (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z₂ (gP z₂ t ω)))
          (walkKernel (walkMatrix c Λ) t (mscF z) (mscF z₂)) ≤ ε₂) ∧
      (η = 0 →
        IsUnit (realT (cellAverage 𝒢) t z.re (gP z t ω)) ∧
        IsUnit (1 + ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
          (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        relError (walkMatrix c Λ) (1 - t) (realT (cellAverage 𝒢) t z.re (gP z t ω))
            (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
              (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(gP z t ω x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂)) →
    ∀ Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ,
    (∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF →
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η →
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) →
      ∀ z ∈ U, ∀ i : Fin 3,
        M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) (walkMatrix c Λ) η i sa (fun ω' => min sb (σ ω'))
          (fun t ω' => shiftedResolvent (H' t ω') (walkMatrix c Λ) t z (gP z t ω'))
          (fun t ω' => (shiftedResolvent (H' t ω') (walkMatrix c Λ) t z (gP z t ω'))ᴴ) (Y k z i)) →
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
          heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
          heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
          ∃ z ∈ U, ∃ i : Fin 3, ¬ M3.dampedSup (Y k z i) sa (fun ω' => min sb (σ ω')) ω ≤
            ENNReal.ofReal (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))}) ≤
        ENNReal.ofReal (19 * Real.exp (19 * J ^ ν₀ - J ^ (0.00005 : ℝ))) * P A := by
  obtain ⟨δ, mm, hδ, -, hmar⟩ := exists_margin ha hab hb
  obtain ⟨ε₂t, hε₂t, htb⟩ := time_bounds hcoef hloc hF hc0 hc1 ha hab hb hCg hq hCd hfur hν0 hν1
  refine ⟨min ε₂t (δ / 3), lt_min hε₂t (by linarith), fun ε₂ hε0 hε => ?_⟩
  obtain ⟨J₀, hJ₀⟩ := htb ε₂ hε0 (hε.trans (min_le_left _ _))
  have hεδ : 2 * ε₂ < δ := by have := hε.trans (min_le_right _ _); linarith
  refine ⟨J₀, ?_⟩
  intro M J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ B hB Y hY
    A hA
  classical
  obtain ⟨hJ2, -, -, hn1, hMJ, hlog, hη0, hηJ, hηn, hUim, -⟩ := setting_facts hset hUc
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hpos : 0 < 1 - (sF : ℝ) + η := pos_of_le_finalTime hn1 hηn hsF.le
  have hJh : 1 ≤ heightLength (1 - (sJ : ℝ)) η := by
    have := half_le_heightLength_sJ hJ1 hη0 hηJ
    rw [← hsJ] at this
    linarith
  have hFn : heightLength (1 - (sF : ℝ)) η ≤ n := hsF ▸ heightLength_finalTime_le hn1 hηn
  obtain ⟨hF1, hF1'⟩ := finalTime_le_one hn1 η
  rw [← hsF] at hF1 hF1'
  have hbox := isBox_of_isCubeOfSide hΛ hn1
  have hne : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hΛ hn1
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos (by linarith) ν₀
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · subst hM0
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨⟨-, hω⟩, k, sa, sb, -, -, -, -, z, hz, -⟩
    obtain ⟨x⟩ := hne
    have h := hB ω hω sJ le_rfl (hσ ω).1 z hz
    exact false_of_M_zero hR x h.1 h.2.2.2.1
  obtain ⟨-, hrng, hsel⟩ := hyp_facts hstab hc0 hc1 hbox hc hdeg hM hBI hF1 hr₀ (fun ω => (hσ ω).2) hB
  set N : Set Ω := {ω | ¬ ∀ ι, Continuous fun t => W ι t ω} with hN
  have hN0 : P N = 0 := ae_iff.1 (ae_all_iff.2 fun ι => (hW.2.1 ι).cont)
  set w : ℝ := J ^ (0.00005 : ℝ) with hw
  set bd : ℝ := 2 * Fintype.card Λ * Real.exp (-w) with hbd
  let cond : ℕ → ℝ≥0 → ℝ≥0 → Prop := fun k sa sb => sa ≤ sb ∧ sJ ≤ sa ∧ sb ≤ sF ∧
    heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
    heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η)
  -- one interval, parameter and direction
  have hint : ∀ k sa sb, cond k sa sb → ∀ z ∈ U, ∀ i : Fin 3, P (A ∩ B ∩ {ω | ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧
      t ≤ σ ω ∧ heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) < matOpNorm (Y k z i t ω)}) ≤ ENNReal.ofReal bd * P A := by
    rintro k sa sb ⟨-, h1, h2, h3, h4⟩ z hz i
    have hsb : (sb : ℝ) ≤ sF := NNReal.coe_le_coe.2 h2
    have hposb : 0 < 1 - (sb : ℝ) + η := by linarith
    rcases z with ⟨E, η'⟩
    have e : η' = η := hUim _ hz
    rw [e] at hz ⊢
    obtain ⟨hE4, hlam, -⟩ := hmar E (hUre _ hz)
    refine interval_bound' hIE hmax hex haug hrc hW
      (QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg) QD.Lib.Walk.walkMatrix_symm hposb
      (hY k sa sb h1 h2 h3 h4 _ hz i) hN0 ?_ ?_ A (ℱ.mono h1 _ hA)
    · intro ω hω hωN
      have hWc : ∀ ι, Continuous fun t => W ι t ω := not_not.1 hωN
      exact continuousOn_resolvent_path hstab hc0 hc1 hbox hc hdeg hM hR hη0 hE4.le hδ hlam hεδ (n := n) hBI hF1 hF1'
        hWc h1 ((min_le_left _ _).trans h2) (g := fun t => gP ⟨E, η⟩ t ω)
        (fun t ht => (hB ω hω t (h1.trans ht.1) (ht.2.trans (min_le_right _ _)) _ hz).1)
        (fun t ht => (hB ω hω t (h1.trans ht.1) (ht.2.trans (min_le_right _ _)) _ hz).2.2.2.1)
        (fun t ht => hsel ω hω t (h1.trans ht.1) (ht.2.trans (min_le_right _ _)) _ hz)
    · intro ω hω t t1 t2 t3
      have hJt : sJ ≤ t := h1.trans t1
      have htF : t ≤ sF := t3.trans (hσ ω).2
      have hB0 := hB ω hω sJ le_rfl (hσ ω).1 _ hz
      have hBt := hB ω hω t hJt t3 _ hz
      obtain ⟨hV, hD, hU, -, h02, hJw⟩ := hJ₀ M J hJ n hset hn1 hMJ hM Λ hΛ c hc hdeg 𝒢 h𝒢 η ⟨E, η⟩ hη0 rfl
        (hUre _ hz) hηJ hηn k sa sb t (by rw [← hsJ]; exact_mod_cast h1) (by rw [← hsF]; exact hsb)
        (by rw [← hsJ]; exact h3) (by rw [← hsF]; exact h4) (NNReal.coe_le_coe.2 t1) (NNReal.coe_le_coe.2 t2)
        (H' sJ ω) (H' t ω) (gP ⟨E, η⟩ sJ ω) (gP ⟨E, η⟩ t ω) (isHermitian_input hBI le_rfl ((hσ ω).1.trans (hσ ω).2) ω)
        (isHermitian_input hBI hJt htF ω) (hr₀ ω) (hrng ω hω t hJt t3) (by rw [← hsJ]; exact hB0.1) hBt.1
        hBt.2.2.1 (by rw [← hsJ]; exact hBt.2.1) hBt.2.2.2.1 (by rw [← hsJ, ← hsF]; exact hBt.2.2.2.2.1)
        (hBt.2.2.2.2.2.1 _ hz).1 (hBt.2.2.2.2.2.1 _ hz).2 hBt.2.2.2.2.2.2 i
      exact ⟨⟨hV, hD, hU⟩, h02, hJw⟩
  have hone : ∀ k, ∀ z ∈ U, ∀ i : Fin 3, P (A ∩ B ∩ {ω | ∃ sa sb : ℝ≥0, cond k sa sb ∧ ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧
      t ≤ σ ω ∧ heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) < matOpNorm (Y k z i t ω)}) ≤ ENNReal.ofReal bd * P A := by
    intro k z hz i
    by_cases hk : ∃ sa sb, cond k sa sb
    · obtain ⟨sa, sb, hc'⟩ := hk
      refine le_trans (measure_mono ?_) (hint k sa sb hc' z hz i)
      rintro ω ⟨hωAB, sa', sb', hc'', h⟩
      have hsF' : ∀ s s' : ℝ≥0, s ≤ s' → s' ≤ sF → (s : ℝ) ≤ sF := fun s s' h h' => NNReal.coe_le_coe.2 (h.trans h')
      obtain ⟨e1, e2⟩ := doubling_unique (η := η) (sJ := sJ) hpos (hsF' _ _ hc''.1 hc''.2.2.1) (hsF' _ _ hc'.1 hc'.2.2.1)
        (hsF' _ _ le_rfl hc''.2.2.1) (hsF' _ _ le_rfl hc'.2.2.1) hc''.2.2.2.1 hc'.2.2.2.1 hc''.2.2.2.2 hc'.2.2.2.2
      have e1' : sa' = sa := NNReal.coe_injective e1
      have e2' : sb' = sb := NNReal.coe_injective e2
      subst e1' e2'
      exact ⟨hωAB, h⟩
    · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
      rintro ω ⟨-, sa, sb, hc', -⟩
      exact hk ⟨sa, sb, hc'⟩
  have hU2 : U.toFinset.card ≤ 2 := by
    refine (List.toFinset_card_le U).trans ?_
    rcases hUc with ⟨-, E, rfl⟩ | ⟨-, ⟨hlen, -⟩, -⟩
    · simp
    · omega
  have hsub : A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
      ∃ z ∈ U, ∃ i : Fin 3, ¬ M3.dampedSup (Y k z i) sa (fun ω' => min sb (σ ω')) ω ≤
        ENNReal.ofReal (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))} ⊆
      ⋃ k ∈ Finset.range n, ⋃ z ∈ U.toFinset, ⋃ i : Fin 3, A ∩ B ∩ {ω | ∃ sa sb : ℝ≥0, cond k sa sb ∧
        ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧ t ≤ σ ω ∧ heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) <
          matOpNorm (Y k z i t ω)} := by
    rintro ω ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, z, hz, i, hlt⟩
    obtain ⟨t, t1, t2, t3, ht⟩ := lt_dampedSup hlt
    have hk : k < n := index_le hJh (NNReal.coe_le_coe.2 ((t1.trans t2).trans h2)) hpos hFn h3
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, Set.mem_iUnion₂.2 ⟨z, List.mem_toFinset.2 hz,
      Set.mem_iUnion.2 ⟨i, ⟨hωA, hωB⟩, sa, sb, ⟨t1.trans t2, h1, h2, h3, h4⟩, t, t1, t2, t3, ht⟩⟩⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range n, ∑ z ∈ U.toFinset, ∑ i : Fin 3, P (A ∩ B ∩ {ω | ∃ sa sb : ℝ≥0, cond k sa sb ∧
        ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ sb ∧ t ≤ σ ω ∧ heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) <
          matOpNorm (Y k z i t ω)}) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ∑ z ∈ U.toFinset, ∑ i : Fin 3, ENNReal.ofReal bd * P A := by
        gcongr with k hk z hz i hi
        exact hone k z (List.mem_toFinset.1 hz) i
    _ = ((n * U.toFinset.card * 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal bd * P A) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        push_cast
        ring
    _ = ENNReal.ofReal ((n * U.toFinset.card * 3 : ℕ) * bd) * P A := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg (n * U.toFinset.card * 3)), ENNReal.ofReal_natCast]
        exact (mul_assoc _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [hbd, Fintype.card_coe, QD.Lib.PersistShared.card_cube hΛ]
        push_cast
        exact countC_le hn1 hlog hMJ _ hU2 _

end QD.FContinuation
