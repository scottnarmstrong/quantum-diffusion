module

public import QD.Proofs.Propagation.Consts
public import QD.Proofs.Propagation.Jacobian
public import QD.Proofs.Propagation.Workaround
public import QD.Proofs.Propagation.Blocks
public import QD.Proofs.Propagation.ContSame
public import QD.Proofs.Propagation.ClauseDist
public import QD.Proofs.Propagation.ClauseRms
public import QD.Proofs.Propagation.ClauseRealClause
public import QD.Statements.M1.WardPairClaim

/-!
# Proposition 11.1: the clauses of the event `Good` along a tracked path

Along a path `H` with `Tracked ... s_fin H` (and the initial event at `s_J`), each clause
of `Good` holds: existence of the branches and the path norms (the set of the stop); the block changes (Proposition 11.5 (a)
summed, Proposition 11.6); the distances (Step 1, Proposition 5.9 with the reference, Lemma 5.17); the inverse trace Jacobian
((11.13), via Lemma 5.4); the real-parameter bounds (Corollary 5.12, Lemma 5.13); the
displacement errors (Step 2); the tests (Step 3); and the continuation error from `s_a` (Step 1, Proposition 5.9, Lemma 5.14).
Every branch solution is the canonical one `branchOf` (Proposition 5.1).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ}
  {J ν₀ R' ε₂ εd μ : ℝ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {sJ sF T : ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The solutions exist throughout. -/
theorem clause_exists (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z g := by
  intro s h1 h2 z hz
  obtain ⟨-, -, -, -, g, _, hcore, -, -⟩ := hT.1 s h1 h2
  exact ⟨g z, (hcore z hz).1⟩

/-- The path norms. -/
theorem clause_pathNorm (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → M7.PathNormBound (J ^ ν₀) (H s) := by
  intro s h1 h2
  obtain ⟨-, -, -, -, _, _, -, -, hQ⟩ := hT.1 s h1 h2
  exact hQ.2.2.2.2.2.2.2.2.1

/-- The block changes (Proposition 11.5 (a) summed over the doubling intervals). -/
theorem clause_blocks (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hJbig : (8 : ℝ) ^ (100000 : ℕ) ≤ J) (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) :
    ∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T → ∀ g₁ g₂ : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s₁) (walkMatrix c Λ) s₁ z (g₁ z)) →
      (∀ z ∈ U, M4.IsStabilityBranch (H s₂) (walkMatrix c Λ) s₂ z (g₂ z)) → ∀ z ∈ U, ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z (g₂ z) -
            shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z (g₁ z)) x y) ≤
          J ^ (0.00004 : ℝ) * heightLength (1 - s₁) η ^ (-(1 / 2 : ℝ)) ∧
        matOpNorm (block (shiftedResolvent (H s₂) (walkMatrix c Λ) s₂ z (g₂ z) -
            shiftedResolvent (H s₁) (walkMatrix c Λ) s₁ z (g₁ z)) x y) ≤ J ^ (-(1 / 4 : ℝ)) := by
  intro s₁ s₂ h1 h12 h2 g₁ g₂ hb₁ hb₂ z hz x y
  rw [tracked_branch_eq hy hst hM hTF hT h1 (h12.trans h2) hb₁ z hz,
    tracked_branch_eq hy hst hM hTF hT (h1.trans h12) h2 hb₂ z hz]
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hst.two_le
  have hsum := block_change_le (fun t => resOf (walkMatrix c Λ) (H t) t z) (c := J ^ (0.00003 : ℝ))
    (Real.rpow_nonneg (zero_le_one.trans hJ1) _) (hst.pos_of_le le_rfl) (h1.trans (h12.trans h2)) hTF
    (fun k sa sb hsa hsb hha hhb t₁ t₂ ht1 ht12 ht2 ht2σ x y =>
      (hT.2.1 k sa sb hsa hsb hha hhb t₁ t₂ ht1 ht12 ht2 ht2σ).1 z hz x y) s₁ s₂ h1 h12 h2 x y
  refine block_bounds_of_le hJbig ?_ hsum
  have hη : η ≤ J ^ (-2 : ℝ) :=
    hst.eta_le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  calc J / 2 ≤ heightLength (1 - timeOf J) η := half_le_heightLength_timeOf hJ1 hst.eta_nonneg hη
    _ = heightLength (1 - (sJ : ℝ)) η := by rw [hst.timeJ]
    _ ≤ heightLength (1 - (s₁ : ℝ)) η := QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 h1)
        (hst.pos_of_le (NNReal.coe_le_coe.2 (h12.trans (h2.trans hTF))))

/-- The distances (Step 1, with the reference and Lemma 5.17). -/
theorem clause_dist (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {q₀ : ℕ} {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C)
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    (hεd : εd ≤ εDist hy B qStar Cd) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ gs : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) s z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂) (gs z₁)
            (fun x => conj (gs z₂ x))
            (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z₁ (gs z₁))
              (shiftedResolvent (H s) (walkMatrix c Λ) s z₂ (gs z₂))ᴴ) ≤
          ENNReal.ofReal (cDist hy B * μ + C * J ^ (-0.1 : ℝ)) ∧
        distSame (1 - s) η (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z₁ (gs z₁))
            (shiftedResolvent (H s) (walkMatrix c Λ) s z₂ (gs z₂)))
            (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscOf z₂)) ≤
          cDist hy B * (heightLength (1 - sJ) η / heightLength (1 - s) η) ^ 2 * μ + C * J ^ (-0.1 : ℝ) := by
  intro s h1 h2 gs hs z₁ hz₁ z₂ hz₂
  have e := tracked_branch_eq hy hst hM hTF hT h1 h2 hs
  refine ⟨?_, ?_⟩
  · rw [e z₁ hz₁, e z₂ hz₂]
    rcases hst.params with ⟨h0, E, hUE⟩ | ⟨hη, -, -⟩
    · rw [hUE, List.mem_singleton] at hz₁ hz₂
      subst hz₁ hz₂
      exact real_dist hy hward hst hM hC hI hTF hT hεd h0 hUE h1 h2
    · have key := dist_opp_clause hy hward hst hM hC hI hTF hT hεR hβ hη hz₁ hz₂ h1 h2
      simp only [pairOpp, gapOpp, resOf, Real.toNNReal_coe] at key
      exact key
  · rw [e z₁ hz₁, e z₂ hz₂]
    have key := dist_same_clause hy hst hM hC hI hTF hT hεR hβ hz₁ hz₂ h1 h2
    simp only [pairSame, Real.toNNReal_coe] at key
    exact key

/-- The inverse trace Jacobian (11.13). -/
theorem clause_jacobian [Nonempty Λ] (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    {C : ℝ} (hC : 7 ≤ C) (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ gs : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) → ∀ z ∈ U,
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z))
          (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z)) * cplx (walkMatrix c Λ))) ∧
        normInfInf (traceSolve (walkMatrix c Λ) s (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z))) ≤
          C * (J ^ ν₀) ^ 10 := by
  intro s h1 h2 gs hs z hz
  have e := tracked_branch_eq hy hst hM hTF hT h1 h2 hs
  obtain ⟨hH, -, g, -, eg, -, hcore, -, -⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hev := (hcore z hz).2
  have hbr := (hcore z hz).1
  rw [eg z hz, ← e z hz] at hev hbr
  have hs1 : (s : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 (h2.trans hTF)).trans hst.sF_le_one
  have hzim := hst.im_eq z hz
  obtain ⟨hm, hmc⟩ := msc_bulk (z := z) Standing.max_abs_lt_two (hst.re_abs_le z hz) (hzim ▸ hst.eta_nonneg)
    (hzim ▸ hst.eta_le_one)
  have hlog := ceil_logb_card_le hst.cube hst.one_le_n hM hst.log_le_R
  have hτ := hst.one_sub_le (NNReal.coe_le_coe.2 h1)
  have hsm : (1 - (s : ℝ)) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hτ (inv_nonneg.2 (bulkC_pos B).le)
    linarith
  obtain ⟨hu, hn⟩ := jacobian_clause hy.inverse B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH s.2 hs1
    hst.eta_nonneg (hst.pos_of_le (NNReal.coe_le_coe.2 (h2.trans hTF))) hbr hst.one_le_R hε hev hm (bulkC_pos B) (bulkC_le B)
    hmc hlog hsm
  refine ⟨hu, hn.trans ?_⟩
  have : 0 ≤ (J ^ ν₀) ^ 10 := by positivity
  nlinarith

/-- The bounds at a real parameter (Corollary 5.12, Lemma 5.13). -/
theorem clause_real (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ} {C : ℝ}
    (hC : cBig hy B qStar Cd ν₀ ≤ C)
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (hεd : εd ≤ εDist hy B qStar Cd) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ g₀ gs : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H sJ) (walkMatrix c Λ) sJ z (g₀ z)) →
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) →
      η = 0 → ∀ E : ℝ, U = [(E : ℂ)] →
        IsUnit (realT (cellAverage 𝒢) s E (gs E)) ∧
        IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s E (gs E))
          (shiftedResolvent (H s) (walkMatrix c Λ) s E (gs E))ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        (∀ Q ∈ 𝒢.parts, rmsDeviation Q (gs E) (mscBoundary E) ≤ C * μ + C * J ^ (-0.1 : ℝ)) ∧
        relError (walkMatrix c Λ) (1 - s) (realT (cellAverage 𝒢) s E (gs E))
            (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s E (gs E))
              (shiftedResolvent (H s) (walkMatrix c Λ) s E (gs E))ᴴ) ≤
          relError (walkMatrix c Λ) (1 - sJ) (realT (cellAverage 𝒢) sJ E (g₀ E))
              (twoRes (shiftedResolvent (H sJ) (walkMatrix c Λ) sJ E (g₀ E))
                (shiftedResolvent (H sJ) (walkMatrix c Λ) sJ E (g₀ E))ᴴ) +
            ENNReal.ofReal (C * J ^ (-0.1 : ℝ)) := by
  intro s h1 h2 g₀ gs h₀ hs h0 E hU
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have e := tracked_branch_eq hy hst hM hTF hT h1 h2 hs
  have e₀ := tracked_branch_eq_start hy hst hM hTF (h1.trans h2) hT h₀
  obtain ⟨-, -, g, _, eg, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hR := hQ.2.2.2.2.2.2.1 h0 (E : ℂ) hE
  unfold RealConds at hR
  rw [eg _ hE, Complex.ofReal_re, ← e _ hE] at hR
  refine ⟨hR.2.1, hR.2.2.1, fun Q hQ' => ?_, ?_⟩
  · rw [e _ hE]
    exact rms_real hy hst hM hC hI hTF hT h0 hU h1 h2 Q hQ'
  · rw [e _ hE, e₀ _ hE]
    exact real_relErr hy hward hst hM hC hTF hT hεd h0 hU h1 h2

/-- The displacement errors are below `1/2`, and small for `h ≥ J^{40}` (Step 2). -/
theorem clause_disp (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ gs : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) →
      (∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - s) η i
          (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z))
            (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z))ᴴ)
          (walkKernel (walkMatrix c Λ) s (mscOf z) (mscLowOf z)) < 1 / 2) ∧
      (∀ ε : ℝ, 0 < ε → μ ≤ δ ε → M₁ ε ≤ M → J ^ (40 : ℝ) ≤ heightLength (1 - s) η → ∀ z ∈ U, ∀ i : Fin 3,
        displacementError (1 - s) η i
          (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z))
            (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z))ᴴ)
          (walkKernel (walkMatrix c Λ) s (mscOf z) (mscLowOf z)) ≤ ε) := by
  intro s h1 h2 gs hs
  have e := tracked_branch_eq hy hst hM hTF hT h1 h2 hs
  refine ⟨fun z hz i => ?_, fun ε hε hδ hM₁ hJ z hz i => ?_⟩
  · rw [e z hz]
    exact hT.2.2.1 s h1 h2 z hz i
  · rw [e z hz]
    exact hT.2.2.2.1 ε hε hδ hM₁ s h1 h2 hJ z hz i

/-- The tests for the continuation (Step 3). -/
theorem clause_tests (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ g₀ gs : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H sJ) (walkMatrix c Λ) sJ z (g₀ z)) →
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) → ∀ z ∈ U,
        M4.ContinuationTests 1 (walkMatrix c Λ) (g₀ z) (shiftedResolvent (H sJ) (walkMatrix c Λ) sJ z (g₀ z))
          (shiftedResolvent (H s) (walkMatrix c Λ) s z (gs z)) n J η s sJ sF qStar Cd further := by
  intro s h1 h2 g₀ gs h₀ hs z hz
  have e := tracked_branch_eq hy hst hM hTF hT h1 h2 hs
  have e₀ := tracked_branch_eq_start hy hst hM hTF (h1.trans h2) hT h₀
  rw [e z hz, e₀ z hz]
  obtain ⟨-, -, g, g₀', eg, eg₀, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hb := hQ.1 z hz
  rw [eg z hz, eg₀ z hz] at hb
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  exact continuationTests_mono_theta (by norm_num) (by norm_num) (testU_nonneg_of_basicBounds hR hb)
    (hT.2.2.2.2.1 s h1 h2 z hz)

/-- The continuation error from `s_a`, opposite signs and the real parameter (Step 1, Proposition 5.9 (C), Lemma 5.14). -/
theorem clause_cont_opp (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B) {sa : ℝ≥0} (hsa1 : sJ ≤ sa)
    (hsa2 : sa ≤ T) (hεd : εd ≤ εDist hy B qStar Cd) :
    ∀ s : ℝ≥0, sJ ≤ s → s ≤ T → ∀ gs ga : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) →
      (∀ z ∈ U, M4.IsStabilityBranch (H sa) (walkMatrix c Λ) sa z (ga z)) → sa ≤ s → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        let S := walkMatrix c Λ
        let G := fun z => shiftedResolvent (H s) S s z (gs z)
        let Ga := fun z => shiftedResolvent (H sa) S sa z (ga z)
        let Xo := twoRes (G z₁) (G z₂)ᴴ
        let Xoa := twoRes (Ga z₁) (Ga z₂)ᴴ
        IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xoa * cplx S)) ∧
        (0 < η → M7.contErrorOpp S (cellAverage 𝒢) s sa (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
            (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
          ENNReal.ofReal (C * heightLength (1 - sa) η ^ (-0.1 : ℝ))) ∧
        (η = 0 →
          IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Xo * (1 - cplx S))) ∧
          IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) Xoa * (1 - cplx S))) ∧
          M7.contErrorReal S (cellAverage 𝒢) s sa (vStarPair (mscOf z₁) (mscLowOf z₂))
              (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
            ENNReal.ofReal (C * heightLength (1 - sa) η ^ (-0.1 : ℝ))) := by
  intro s hs1 hs2 gs ga hs ha hsa z₁ hz₁ z₂ hz₂
  have es := tracked_branch_eq hy hst hM hTF hT hs1 hs2 hs
  have ea := tracked_branch_eq hy hst hM hTF hT hsa1 hsa2 ha
  have key := cont_opp_clause hy hward hst hM hC hTF hT hεR hβ hz₁ hz₂ hsa1 hsa hs2
  simp only [pairOpp, gapOpp, resOf, Real.toNNReal_coe] at key
  dsimp only
  rw [es z₁ hz₁, es z₂ hz₂, ea z₁ hz₁, ea z₂ hz₂]
  refine ⟨key.1, fun _ => key.2, fun h0 => ?_⟩
  obtain ⟨E, hUE⟩ : ∃ E : ℝ, U = [(E : ℂ)] := by
    rcases hst.params with ⟨-, E, hUE⟩ | ⟨hη, -⟩
    · exact ⟨E, hUE⟩
    · exact absurd h0 hη.ne'
  rw [hUE, List.mem_singleton] at hz₁ hz₂
  subst hz₁ hz₂
  exact real_cont hy hward hst hM hC hTF hT hεR hβ hεd h0 hUE hsa1 hsa hs2

/-- The equal-sign part of the continuation error from `s_a` (Step 1, Proposition 5.9 (D)). -/
theorem clause_cont_same (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {C : ℝ}
    (hC : contC hy B * ((2 : ℝ) ^ (0.2 : ℝ) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) ≤ C) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {sa : ℝ≥0} (hsa1 : sJ ≤ sa) :
    ∀ s : ℝ≥0, s ≤ T → ∀ gs ga : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) →
      (∀ z ∈ U, M4.IsStabilityBranch (H sa) (walkMatrix c Λ) sa z (ga z)) → sa ≤ s → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        IsUnit (1 - ((s - sa : ℝ) : ℂ) • (twoRes (shiftedResolvent (H sa) (walkMatrix c Λ) sa z₁ (ga z₁))
          (shiftedResolvent (H sa) (walkMatrix c Λ) sa z₂ (ga z₂)) * cplx (walkMatrix c Λ))) ∧
        M7.contErrorSame (walkMatrix c Λ) s sa η
            (twoRes (shiftedResolvent (H s) (walkMatrix c Λ) s z₁ (gs z₁))
              (shiftedResolvent (H s) (walkMatrix c Λ) s z₂ (gs z₂)))
            (twoRes (shiftedResolvent (H sa) (walkMatrix c Λ) sa z₁ (ga z₁))
              (shiftedResolvent (H sa) (walkMatrix c Λ) sa z₂ (ga z₂))) ≤
          C * heightLength (1 - sa) η ^ (-0.1 : ℝ) := by
  intro s hs2 gs ga hs ha hsa z₁ hz₁ z₂ hz₂
  have es := tracked_branch_eq hy hst hM hTF hT (hsa1.trans hsa) hs2 hs
  have ea := tracked_branch_eq hy hst hM hTF hT hsa1 (hsa.trans hs2) ha
  rw [es z₁ hz₁, es z₂ hz₂, ea z₁ hz₁, ea z₂ hz₂]
  have key := cont_same hy hst hM hT (hsa1.trans (hsa.trans hs2)) hTF hεR hβ hz₁ hz₂
    (NNReal.coe_le_coe.2 hsa1) (NNReal.coe_le_coe.2 hsa) (NNReal.coe_le_coe.2 hs2)
  simp only [pairSame, Real.toNNReal_coe] at key
  refine ⟨key.1, key.2.trans ?_⟩
  -- `h(s_a) ≥ 1`, so `h^{-0.2} ≤ h^{-0.1}`
  have hh : 1 ≤ heightLength (1 - (sa : ℝ)) η :=
    (one_le_heightLength_sJ hst).trans (QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 hsa1)
      (hst.pos_of_le (NNReal.coe_le_coe.2 (hsa.trans (hs2.trans hTF)))))
  have hp : heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) ≤ heightLength (1 - (sa : ℝ)) η ^ (-0.1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hq : 0 < 1 - (2 : ℝ) ^ (-(0.2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(0.2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith only [this]
  have hK : 0 ≤ contC hy B * ((2 : ℝ) ^ (0.2 : ℝ) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) :=
    mul_nonneg (contC_pos hy B).le (div_nonneg (by positivity) hq.le)
  have hpos : 0 ≤ heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) := by positivity
  calc contC hy B * (1 * ((2 : ℝ) ^ (0.2 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ))) /
        (1 - (2 : ℝ) ^ (-(0.2 : ℝ))))
      = contC hy B * ((2 : ℝ) ^ (0.2 : ℝ) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) *
          heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) := by ring
    _ ≤ C * heightLength (1 - (sa : ℝ)) η ^ (-0.1 : ℝ) := mul_le_mul hC hp hpos (hK.trans hC)

end QD.Propagation
