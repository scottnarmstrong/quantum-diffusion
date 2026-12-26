module

public import QD.Proofs.Propagation.BadInit

/-!
# Proposition 11.1: the initial event puts the state at `s_J` in the set of the common stop

proof of Proposition 11.1 with Definition 10.2 (items (i), (iii)). At `s_J` the trace fields of the initial event are the
canonical branches (Proposition 5.1); the crude bounds give the bounds of Definition 8.9 and the basic bounds, the distances at
most `μ ≤ ε_d` and `μ ≤ ε₂` give the distance conditions and (11.8), the displacement errors at most `1/4`
give (8.10), and the block changes vanish. The path norms come from the event of Lemma 11.2, and at a real
parameter the distance to the reference (Lemma 5.17, at most `ε_d` and at most `ε₂`) and the invertibility of the transform
are hypotheses here.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0}

lemma mscOf_eq_mval {z : ℂ} {η : ℝ} (hz : z.im = η) : mscOf z = QD.Lib.Moment.mval z.re η := by
  rw [mscOf_eq hz, QD.Lib.Moment.mval_eq]

/-- The trace field of a branch is the site trace of its resolvent. -/
lemma trace_of_branch {S : Matrix Λ Λ ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hb : M4.IsStabilityBranch H S t z g) : ∀ x, g x = siteTrace (shiftedResolvent H S t z g) x := by
  rcases hb with h | ⟨h0, h⟩
  · exact h.2.1.2
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
    have h2 := h.2.1.2
    rw [e] at h2
    exact h2

lemma tau_eq (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : 1 - (sJ : ℝ) = tauOf J := by
  rw [hst.timeJ, timeOf, tauOf]
  ring

lemma sJ_le_one (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : (sJ : ℝ) ≤ 1 := by
  have h : 0 ≤ tauOf J := Real.rpow_nonneg (by linarith [hst.two_le]) _
  linarith [tau_eq hst]

/-- `h(s_J) ≤ J ≤ n`. -/
lemma heightLength_sJ_le (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : heightLength (1 - (sJ : ℝ)) η ≤ n := by
  have hJ1 : 1 ≤ J := by linarith [hst.two_le]
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos (by linarith) _
  rw [tau_eq hst, heightLength]
  have h1 : (tauOf J + η) ^ (-(1 / 2 : ℝ)) ≤ tauOf J ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hτ (by linarith [hst.eta_nonneg]) (by norm_num)
  have h2 : tauOf J ^ (-(1 / 2 : ℝ)) = J := by
    rw [tauOf, ← Real.rpow_mul (by linarith)]
    norm_num
  have h3 : J ≤ J ^ (90 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 90 by norm_num)
  linarith [hst.setup.2.2.2.1]

/-- `J/2 ≤ h(s_J)`. -/
lemma half_le_heightLength_sJ (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : J / 2 ≤ heightLength (1 - (sJ : ℝ)) η := by
  have hJ1 : 1 ≤ J := by linarith [hst.two_le]
  rw [hst.timeJ]
  exact half_le_heightLength_timeOf hJ1 hst.eta_nonneg
    (hst.eta_le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)))

/-- **The initial event at `s_J`, read at the canonical branches.** -/
theorem init_data (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ} {μ : ℝ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U H) :
    H.IsHermitian ∧ ∀ z ∈ U,
      M4.IsStabilityBranch H (walkMatrix c Λ) sJ z (branchOf (walkMatrix c Λ) H sJ z) ∧
      CrudeBoundsCore B.Cpr q₀ J (J ^ ν₀) H (resOf (walkMatrix c Λ) H sJ z) ∧
      (∀ z₂ ∈ U, distSame (1 - (sJ : ℝ)) η (twoRes (resOf (walkMatrix c Λ) H sJ z) (resOf (walkMatrix c Λ) H sJ z₂))
        (walkKernel (walkMatrix c Λ) sJ (mscOf z) (mscOf z₂)) ≤ μ) ∧
      (∀ i, displacementError (1 - (sJ : ℝ)) η i (twoRes (resOf (walkMatrix c Λ) H sJ z) (resOf (walkMatrix c Λ) H sJ z)ᴴ)
        (walkKernel (walkMatrix c Λ) sJ (mscOf z) (mscLowOf z)) ≤ 1 / 4) ∧
      (0 < η → ∀ z₂ ∈ U, distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z (conj z₂) (mscOf z) (mscLowOf z₂)
        (branchOf (walkMatrix c Λ) H sJ z) (fun x => conj (branchOf (walkMatrix c Λ) H sJ z₂ x))
        (twoRes (resOf (walkMatrix c Λ) H sJ z) (resOf (walkMatrix c Λ) H sJ z₂)ᴴ) ≤ ENNReal.ofReal μ) ∧
      (η = 0 → (∀ Q ∈ 𝒢.parts, rmsDeviation Q (branchOf (walkMatrix c Λ) H sJ z) (mscBoundary z.re) ≤ μ) ∧
        IsUnit (1 + ((1 - (sJ : ℝ) : ℝ) : ℂ) • (twoRes (resOf (walkMatrix c Λ) H sJ z)
          (resOf (walkMatrix c Λ) H sJ z)ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        relError (walkMatrix c Λ) (1 - (sJ : ℝ)) (realT (cellAverage 𝒢) sJ z.re (branchOf (walkMatrix c Λ) H sJ z))
          (twoRes (resOf (walkMatrix c Λ) H sJ z) (resOf (walkMatrix c Λ) H sJ z)ᴴ) ≤ ENNReal.ofReal μ) := by
  have hτ := tau_eq hst
  have hsJ := hst.timeJ
  have hsJ1 := sJ_le_one hst
  unfold initAt at hI
  split_ifs at hI with h0
  · obtain ⟨E, hUE, hH, -, g', hg', hcr, -, hds, hunit, hrel, hrms, hdisp⟩ := hI
    simp only [← hτ, ← hsJ] at hg' hcr hds hunit hrel hdisp
    have hbE : M4.IsStabilityBranch H (walkMatrix c Λ) sJ (E : ℂ) g' := by
      exact Or.inr ⟨by simp, by simpa using hg'⟩
    have hbr : branchOf (walkMatrix c Λ) H sJ E = g' :=
      branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH sJ.2 hsJ1 hbE
    have hm : mscOf (E : ℂ) = mscBoundary E := by simp [mscOf]
    have hml : mscLowOf (E : ℂ) = conj (mscBoundary E) := by simp [mscLowOf]
    refine ⟨hH, fun z hz => ?_⟩
    rw [hUE, List.mem_singleton] at hz
    subst hz
    refine ⟨by rw [hbr]; exact hbE, ?_, fun z₂ hz₂ => ?_, fun i => ?_, fun h => absurd h0 h.ne', fun _ => ⟨?_, ?_, ?_⟩⟩
    · simp only [resOf]
      rw [hbr]
      exact hcr
    · rw [hUE, List.mem_singleton] at hz₂
      subst hz₂
      simp only [resOf]
      rw [hbr, hm, h0]
      exact hds
    · simp only [resOf]
      rw [hbr, hm, hml, h0]
      exact hdisp i
    · rw [hbr, Complex.ofReal_re]
      exact hrms
    · simp only [resOf]
      rw [hbr]
      exact hunit
    · simp only [resOf]
      rw [hbr, Complex.ofReal_re]
      exact hrel
  · have hη : 0 < η := by
      rcases hst.params with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h h0
      · exact h
    obtain ⟨hH, -, gU, hgU, hcr, -, hd, hdisp⟩ := hI
    simp only [← hτ, ← hsJ] at hgU hcr hd hdisp
    have hbr : ∀ z ∈ U, branchOf (walkMatrix c Λ) H sJ z = gU z := fun z hz =>
      branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH sJ.2 hsJ1 (Or.inl (hgU z hz))
    have hm : ∀ z ∈ U, mscOf z = scStieltjes z := fun z hz => by simp [mscOf, hst.im_eq z hz, hη]
    have hml : ∀ z ∈ U, mscLowOf z = scStieltjes (conj z) := fun z hz => by simp [mscLowOf, hst.im_eq z hz, hη]
    refine ⟨hH, fun z hz => ⟨?_, ?_, fun z₂ hz₂ => ?_, fun i => ?_, fun _ z₂ hz₂ => ?_, fun h => absurd h h0⟩⟩
    · rw [hbr z hz]
      exact Or.inl (hgU z hz)
    · simp only [resOf]
      rw [hbr z hz]
      exact hcr z hz
    · simp only [resOf]
      rw [hbr z hz, hbr z₂ hz₂, hm z hz, hm z₂ hz₂, ← hst.im_eq z hz]
      exact (hd z hz z₂ hz₂).2
    · simp only [resOf]
      rw [hbr z hz, hm z hz, hml z hz, ← hst.im_eq z hz]
      exact hdisp z hz i
    · simp only [resOf]
      rw [hbr z hz, hbr z₂ hz₂, hm z hz, hml z₂ hz₂]
      exact (hd z hz z₂ hz₂).1

/-- **The initial event puts the state at `s_J` in the set of the common stop** (given the path norms of
Lemma 11.2 and, at a real parameter, the distance to the reference and the invertible transform). -/
theorem init_mem_stopSet (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) (hJF : sJ ≤ sF)
    {q₀ : ℕ} {μ ε₂ εd R' : ℝ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hμ : 0 ≤ μ) (hμd : μ ≤ εd)
    (hμε : μ ≤ ε₂) (hε₂ : ε₂ ≤ 3) (hRR : J ^ ν₀ ≤ R')
    (hnorm : matOpNorm (H sJ) ≤ (J ^ ν₀) ^ 2 / 2 ∧
      matOpNorm (H sJ - ∑ x, siteProj M x * H sJ * siteProj M x) ≤ (J ^ ν₀) ^ 2 / 2)
    (hreal : η = 0 → ∀ z ∈ U,
      distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z (conj z) (mscOf z) (mscLowOf z)
          (branchOf (walkMatrix c Λ) (H sJ) sJ z) (fun x => conj (branchOf (walkMatrix c Λ) (H sJ) sJ z x))
          (twoRes (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z)ᴴ) ≤ ENNReal.ofReal εd ∧
        IsUnit (realT (cellAverage 𝒢) sJ z.re (branchOf (walkMatrix c Λ) (H sJ) sJ z)))
    (hreal₂ : η = 0 → ∀ z ∈ U,
      distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z (conj z) (mscOf z) (mscLowOf z)
          (branchOf (walkMatrix c Λ) (H sJ) sJ z) (fun x => conj (branchOf (walkMatrix c Λ) (H sJ) sJ z x))
          (twoRes (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z)ᴴ) ≤ ENNReal.ofReal ε₂) :
    pathState sJ sJ H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 := by
  obtain ⟨hH, hd⟩ := init_data hy hst hM hI
  have hpos : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 hJF)
  have hR1 : 1 ≤ J ^ ν₀ := hst.one_le_R
  have hεd0 : 0 ≤ εd := hμ.trans hμd
  have hdo : ∀ z₁ ∈ U, ∀ z₂ ∈ U, distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z₁ (conj z₂) (mscOf z₁)
      (mscLowOf z₂) (branchOf (walkMatrix c Λ) (H sJ) sJ z₁) (fun x => conj (branchOf (walkMatrix c Λ) (H sJ) sJ z₂ x))
      (twoRes (resOf (walkMatrix c Λ) (H sJ) sJ z₁) (resOf (walkMatrix c Λ) (H sJ) sJ z₂)ᴴ) ≤ ENNReal.ofReal εd := by
    intro z₁ hz₁ z₂ hz₂
    rcases hst.params with ⟨h0, E, hUE⟩ | ⟨hη, -⟩
    · have hE : (E : ℂ) ∈ U := by rw [hUE]; exact List.mem_singleton_self _
      rw [hUE, List.mem_singleton] at hz₁ hz₂
      subst hz₁ hz₂
      exact (hreal h0 _ hE).1
    · exact ((hd z₁ hz₁).2.2.2.2.1 hη z₂ hz₂).trans (ENNReal.ofReal_le_ofReal hμd)
  have hK : ∀ z ∈ U, matOpNorm (walkKernel (walkMatrix c Λ) sJ (mscOf z) (conj (mscOf z))) ≤
      heightLength (1 - (sJ : ℝ)) η ^ 2 := by
    intro z hz
    rw [mscOf_eq_mval (hst.im_eq z hz), QD.Lib.Moment.matOpNorm_eq_norm]
    exact (QD.Lib.Moment.walkKernel_norm_le (hst.re_abs_le z hz) (Standing.max_abs_lt_two (B := B)) hst.eta_nonneg hst.eta_le_one
      (fun x j => B.hc0.le.trans (hst.hc x j)) hst.hdeg sJ.2 hpos).2
  have hp : ∀ z ∈ U, matOpNorm (twoRes (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z)ᴴ -
      walkKernel (walkMatrix c Λ) sJ (mscOf z) (conj (mscOf z))) ≤ ε₂ * heightLength (1 - (sJ : ℝ)) η ^ 2 := by
    intro z hz
    have hd₂ : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z (conj z) (mscOf z) (mscLowOf z)
        (branchOf (walkMatrix c Λ) (H sJ) sJ z) (fun x => conj (branchOf (walkMatrix c Λ) (H sJ) sJ z x))
        (twoRes (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z)ᴴ) ≤ ENNReal.ofReal ε₂ := by
      rcases hst.params with ⟨h0, -⟩ | ⟨hη, -⟩
      · exact hreal₂ h0 z hz
      · exact ((hd z hz).2.2.2.2.1 hη z hz).trans (ENNReal.ofReal_le_ofReal hμε)
    have h1 := mul_norm_le_of_distOpp (hμ.trans hμε) hd₂
    rw [norm_specGap_conj, hst.im_eq z hz, abs_of_nonneg hst.eta_nonneg] at h1
    rw [← mscLowOf_eq_conj]
    exact norm_le_mul_sq hpos h1
  have hpp : ∀ z ∈ U, matOpNorm (twoRes (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H sJ) sJ z) -
      walkKernel (walkMatrix c Λ) sJ (mscOf z) (mscOf z)) ≤ ε₂ * heightLength (1 - (sJ : ℝ)) η ^ 2 := fun z hz =>
    (norm_le_mul_sq hpos ((hd z hz).2.2.1 z hz)).trans (mul_le_mul_of_nonneg_right hμε (sq_nonneg _))
  have hcore : CoreAt (walkMatrix c Λ) U η n (J ^ ν₀) ε₂ sJ (H sJ) fun z => branchOf (walkMatrix c Λ) (H sJ) sJ z :=
    fun z hz => ⟨(hd z hz).1, evolutionCore_of hM hR1 (by linarith [B.hCpr]) (Nat.cast_nonneg _)
      (by linarith [hst.two_le]) (trace_of_branch (hd z hz).1) (hd z hz).2.1 (hK z hz) (hp z hz) (hpp z hz) hε₂
      (heightLength_sJ_le hst)⟩
  have hb : ∀ z ∈ U, M4.BasicBounds n J (J ^ ν₀) (heightLength (1 - (sJ : ℝ)) η) (resOf (walkMatrix c Λ) (H sJ) sJ z)
      (resOf (walkMatrix c Λ) (H sJ) sJ z) := fun z hz =>
    basicBounds_start hst.log_le_R (half_le_heightLength_sJ hst) (hd z hz).2.1
  have hreal' := fun h0 z hz => (hd z hz).2.2.2.2.2 h0
  simp only [stopSet, region, Set.mem_ofPred_eq, pathState]
  refine ⟨le_rfl, NNReal.coe_le_coe.2 hJF, hH, hH, _, _, hcore, hcore, hb, fun z hz => ?_,
    hnorm.2.trans (half_le_self (sq_nonneg _)), fun z hz => momentHyp_of_disp hpos fun i => ?_, hdo,
    fun z₁ hz₁ z₂ hz₂ => ((hd z₁ hz₁).2.2.1 z₂ hz₂).trans hμd, fun h0 z hz => ⟨hdo z hz z hz, (hreal h0 z hz).2,
      (hreal' h0 z hz).2.1, (hreal' h0 z hz).2.2.trans (ENNReal.ofReal_le_ofReal hμd)⟩,
    fun h0 z hz Q hQ => ⟨(cellRmsIm_le Q _ _).trans (((hreal' h0 z hz).1 Q hQ).trans hμd),
      ((hreal' h0 z hz).1 Q hQ).trans hμd⟩,
    ⟨hnorm.1.trans (half_le_self (sq_nonneg _)), hnorm.2.trans (half_le_self (sq_nonneg _))⟩,
    fun z hz => blockChange_self (Real.rpow_nonneg (by linarith [hst.two_le]) _) _, fun z hz i => ?_⟩
  · refine basicBounds_of_le (by linarith) hRR (hb z hz) fun x => ?_
    rw [sub_self, QD.Lib.Moment.matOpNorm_eq_norm, norm_zero]
    positivity
  · have h := (hd z hz).2.2.2.1 i
    rw [mscLowOf_eq_conj] at h
    exact h.trans (by norm_num)
  · exact ((hd z hz).2.2.2.1 i).trans (by norm_num)

end QD.Propagation
