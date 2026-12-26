module

public import QD.Proofs.Propagation.BadStep2Apply
public import QD.Proofs.Propagation.BadStep2Arith
public import QD.Proofs.Propagation.BadMomentStep
public import QD.Proofs.Propagation.BadMomentOM
public import QD.Proofs.Propagation.BadEvent

/-!
# Proposition 11.1, Step 2 up to the common stop: Tracked (iii)

Source: (Step 2). On the event of `step2_interval` for every doubling interval, parameter and
coordinate, every path which starts in the set `F` of the stop (threshold `ε₂`), satisfies Proposition 11.5 (a)-(c) up to `σ`
(`FCGood`) and has displacement errors at most `1/4` at `s_J` has them below `1/2` up to `σ` (`disp_lt_half`, from
`M3MomentconsClaim` (a) with `Δᵢ ≤ h_a^{-0.2} ≤ 1/10`) and, for `μ = o_M(1)`, at most `ε` once `h ≥ J^{40}` (`disp_om_le_of_J`,
from `M3MomentconsClaim` (b) at `δ = epsGrid ε / 2` and (7.49) of Lemma 7.12 on the last fraction).

Step 1's `ε₂ = C(μ + J^{-0.1})` enters as the hypothesis `hε₂μ` on the threshold `ε₂` of the stop: Lemma 7.12 and
`M3MomentconsClaim` need (7.46) on every path of the stopped data, which only the stop provides.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}

lemma dispOf_nonneg {S : Matrix Λ Λ ℝ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {t : ℝ≥0}
    (i : Fin 3) (ω : Ω) (ht : 0 < 1 - (t : ℝ) + η) : 0 ≤ dispOf S H η z t i ω := by
  unfold dispOf displacementError matOpNorm
  exact mul_nonneg (Real.rpow_nonneg (heightLength_pos' ht).le _) (norm_nonneg _)

/-- `M ≤ J` from the setup. -/
lemma natM_le_J (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : (M : ℝ) ≤ J := by
  have hJ1 : 1 ≤ J := by linarith only [hst.two_le]
  have h1 : (M : ℝ) ≤ J ^ ν₀ := (le_max_left _ _).trans hst.setup.2.2.2.2
  have hν : ν₀ ≤ 1 := hst.setup.2.2.1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  have h2 : J ^ ν₀ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hν
  rw [Real.rpow_one] at h2
  exact h1.trans h2

/-- `Δ ≤ h_a^{-0.2}` on the window, from `FCGood` (c). -/
lemma dampedSup_window_le {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    {Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {ω : Ω} (hgood : FCGood c U η J 𝒢 sJ sF H σ Y ω) {k : ℕ}
    {sa sb : ℝ≥0} (hd : IsDoubling η sJ sF k sa sb) (hab : sa ≤ sb) (hsaσ : sa ≤ σ ω) {z : ℂ} (hz : z ∈ U)
    (i : Fin 3) : M3.dampedSup (Y k z i) sa (window sa sb σ) ω ≤
      ENNReal.ofReal (heightLength (1 - sa) η ^ (-0.2 : ℝ)) := by
  rw [dampedSup_window_eq (Y k z i) (le_min hab hsaσ)]
  exact (hgood k sa sb hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 sa sa le_rfl le_rfl hab hsaσ).2 z hz i

/-- **Step 2 up to the common stop** (Tracked (iii) at `T = σ ω`). `H` is the regularized input of `exists_commonStop`
(`regInput`: `measurable_regInput`, `isHermitian_regInput`, `regInput_eq_from`, `continuous_regInput`), `σ`, `N` its stop and
null set, `F` the set of the stop at the threshold `ε₂`, `Y` the family of `exists_dampedFamily`. -/
theorem step2_disp [Nonempty Λ] (hy : Hyps) (hm2c : QD.M2Continuation.Stmt)
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {qStar : ℕ} {Cd : ℝ} {q₀ : ℕ}
    {further : List (ℕ × ℝ)} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) {μ ε₂ R' εd : ℝ} (hε₂ : 0 < ε₂)
    (hε₂S : ε₂ ≤ εStop hy B qStar Cd)
    (hε₂μ : ε₂ ≤ 2 * ((cDist hy B + cBig hy B qStar Cd 0 + 1) * (μ + J ^ (-0.1 : ℝ))))
    (hFc : IsClosed (stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢))
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W' : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW' : IsBrownianFamily P (filt₂ P ℱ) W') {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : ∀ t, sJ ≤ t → Measurable[filt₂ P ℱ t] (H t)) (hHerm : ∀ t ω, (H t ω).IsHermitian)
    (hHeq : ∀ ω s t, H t ω = H s ω + ∑ ι : CubeDirection Λ M,
      ((W' ι.toLattice t ω - W' ι.toLattice s ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hcont : ∀ ω, Continuous fun t => H t ω) {N : Set Ω} (hN : MeasurableSet N) (hN0 : P N = 0)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime (filt₂ P ℱ) fun ω => (σ ω : WithTop ℝ≥0)) (hσJ : ∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF)
    (hσN : ∀ ω, (ω ∈ N ∨ state sJ H sJ ω ∉ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢) → σ ω = sJ)
    (hσF : ∀ ω, state sJ H sJ ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 → ∀ t, sJ ≤ t → t ≤ σ ω →
      state sJ H t ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢)
    {Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hY : ∀ k sa sb, IsDoubling η sJ sF k sa sb → ∀ z ∈ U, ∀ i,
      M3.IsDampedMoment P (filt₂ P ℱ) (fun ι => W' ι.toLattice) (walkMatrix c Λ) η i sa (window sa sb σ)
        (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z) (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ) (Y k z i) ∧
      M3.IsDampedMoment P (filt₂ P ℱ) (fun ι => W' ι.toLattice) (walkMatrix c Λ) η i sa (fun ω => min sb (σ ω))
        (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z) (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
        (Y k z i)) :
    ∀ᵐ ω ∂P, ω ∉ N → state sJ H sJ ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 →
      FCGood c U η J 𝒢 sJ sF H σ Y ω →
      (∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - sJ) η i
        (twoRes (resOf (walkMatrix c Λ) (H sJ ω) sJ z) (resOf (walkMatrix c Λ) (H sJ ω) sJ z)ᴴ)
        (walkKernel (walkMatrix c Λ) sJ (mscOf z) (mscLowOf z)) ≤ 1 / 4) →
      (∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
        (twoRes (resOf (walkMatrix c Λ) (H t ω) t z) (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
        (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) < 1 / 2) ∧
      (∀ ε : ℝ, 0 < ε → μ ≤ deltaFn hy B qStar Cd ε → mOneFn hy B qStar Cd ε ≤ M → ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω →
        J ^ (40 : ℝ) ≤ heightLength (1 - t) η → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
          (twoRes (resOf (walkMatrix c Λ) (H t ω) t z) (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
          (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ ε) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ae_of_all _ fun ω => (IsEmpty.false ω).elim
  set S := walkMatrix c Λ with hS
  have hJF : sJ ≤ sF := (hσJ ω₀).1.trans (hσJ ω₀).2
  have hFpos : 0 < 1 - (sF : ℝ) + η := hst.pos_of_le le_rfl
  have hJ0 : 0 < heightLength (1 - (sJ : ℝ)) η := heightLength_pos' (hst.pos_of_le (NNReal.coe_le_coe.2 hJF))
  have hJ1 : 1 ≤ J := by linarith only [hst.two_le]
  set sa : ℕ → ℝ≥0 := fun k => (dTime η (heightLength (1 - (sJ : ℝ)) η) k).toNNReal with hsa
  set sb : ℕ → ℝ≥0 := fun k => min (dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)).toNNReal sF with hsb
  have hd : ∀ k, IsDoubling η sJ sF k (sa k) (sb k) := isDoubling_of hFpos hJF
  have hI : ∀ k, ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ i : Fin 3, ω ∉ N →
      state sJ H sJ ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 → sa k ≤ σ ω →
      IntervalOK hy B S H η z i (sa k) (sb k) σ (Y k z i) ε₂ ω := by
    intro k
    refine (Filter.eventually_all_finite U.finite_toSet).2 fun z hz => ae_all_iff.2 fun i => ?_
    exact step2_interval hy hm2c hst hM hJ hε₂ hε₂S hFc hW' hHm hHerm hHeq hcont hN hN0 hσ hσJ hσN hσF (hd k) hz i
      (hY k _ _ (hd k) z hz i).1
  filter_upwards [ae_all_iff.2 hI] with ω hω
  intro hωN hstart hgood h0
  have hTF : σ ω ≤ sF := (hσJ ω).2
  have hpos : ∀ t, t ≤ σ ω → 0 < 1 - (t : ℝ) + η := fun t ht => hst.pos_of_le (NNReal.coe_le_coe.2 (ht.trans hTF))
  -- the interval of rank `k` reached by the path
  have hreach : ∀ k sa' sb', IsDoubling η sJ sF k sa' sb' → sa' ≤ σ ω → ∀ t, sa' ≤ t → t ≤ min sb' (σ ω) →
      sa' = sa k ∧ sb' = sb k ∧ sa k ≤ sb k := by
    intro k sa' sb' hd' _ t ht1 ht2
    obtain ⟨e1, e2⟩ := IsDoubling.unique hJ0 hFpos (hd k) hd'
    subst e1 e2
    exact ⟨rfl, rfl, ht1.trans (ht2.trans (min_le_left _ _))⟩
  have hA : ∀ z ∈ U, ∀ i : Fin 3, ∀ t, sJ ≤ t → t ≤ σ ω → dispOf S H η z t i ω < 1 / 2 := by
    intro z hz i
    refine disp_lt_half (m := fun t => dispOf S H η z t i ω) hFpos hJF hTF (h0 z hz i) ?_
    intro k sa' sb' hd' hsaT hm t ht1 ht2
    obtain ⟨rfl, rfl, hab⟩ := hreach k sa' sb' hd' hsaT t ht1 ht2
    have hD := (dampedSup_window_le hgood (hd k) hab hsaT hz i).trans
      (ENNReal.ofReal_le_ofReal (rpow_le_tenth hJ (half_le_height_sa hst (hd k))))
    exact (hω k z hz i hωN hstart hsaT).1 hm hD t ht1 ht2
  refine ⟨fun t ht1 ht2 z hz i => hA z hz i t ht1 ht2, ?_⟩
  intro ε hε hμ hM1 t ht1 ht2 hh z hz i
  rcases le_or_gt (1 / 2) ε with hε2 | hε2
  · exact (hA z hz i t ht1 ht2).le.trans hε2
  obtain ⟨j, hj⟩ := epsGrid_eq ε
  have hJM : mOneFn hy B qStar Cd ε ≤ J := hM1.trans (natM_le_J hst)
  have hε₂om : ε₂ ≤ omEps hy B ε := by
    have := eps2_le_omEps hy B qStar Cd hε hμ hJM
    linarith only [this, hε₂μ]
  have hJε : 3 / ε ≤ J := (three_div_le_mOneFn hy B qStar Cd ε).trans hJM
  have hδj : epsGrid ε / 2 = 1 / ((j : ℝ) + 1) / 2 := by rw [hj]
  have hstep : ∀ k sa' sb', IsDoubling η sJ sF k sa' sb' → sa' ≤ σ ω → ∀ t, sa' ≤ t → t ≤ min sb' (σ ω) →
      (J ^ (40 : ℝ) ≤ heightLength (1 - t) η →
        dispOf S H η z t i ω ≤ 101 / 91 * (dispOf S H η z sa' i ω + ε / 15)) ∧
      (heightLength (1 - t) η = 2 * heightLength (1 - sa') η →
        dispOf S H η z t i ω ≤ dispOf S H η z sa' i ω / 4 + epsGrid ε / 2) := by
    intro k sa' sb' hd' hsaT t ht1 ht2
    obtain ⟨rfl, rfl, hab⟩ := hreach k sa' sb' hd' hsaT t ht1 ht2
    have hOK := hω k z hz i hωN hstart hsaT
    have hD := dampedSup_window_le hgood (hd k) hab hsaT hz i
    have hhalf := half_le_height_sa hst (hd k)
    refine ⟨fun hJt => ?_, fun hfull => ?_⟩
    · have hsF : sa k ≤ sF := hsaT.trans hTF
      have hw : t ≤ window (sa k) (sb k) σ ω := ht2.trans_eq (window_eq (le_min hab hsaT)).symm
      have h2 := height_le_window hst (hd k) hsF hw
      have hh40 : J ^ (40 : ℝ) / 2 ≤ heightLength (1 - sa k) η := by linarith only [hJt, h2]
      have hh0 : 0 ≤ heightLength (1 - sa k) η := by linarith only [hhalf, hst.two_le]
      have hL := disp_le_of_sup (L := {u | sa k ≤ u ∧ u ≤ min (sb k) (σ ω)}) (m := fun u => dispOf S H η z u i ω)
        (Bd := 1 / 2) (fun u hu => dispOf_nonneg i ω (hpos u (hu.2.trans (min_le_right _ _))))
        (dispOf_nonneg i ω (hpos _ hsaT))
        (mul_nonneg (momC200_pos hy B).le (add_nonneg (Real.rpow_nonneg hε₂.le _) (inv_nonneg.2 hh0)))
        (Real.rpow_nonneg hh0 _) hD
        (fun u hu => (hA z hz i u ((hd k).1.trans hu.1) (hu.2.trans (min_le_right _ _))).le)
        (fun mstar hms u hu => hOK.2.2 mstar (fun v h1 h2 => hms v ⟨h1, h2⟩) u hu.1 hu.2) t ⟨ht1, ht2⟩
      have herr := om_err_le hy B hε hε2.le hst.two_le hJε (rpow_le_omEps hy B qStar Cd hε hJM) hε₂.le hε₂om hh40
      have hL' : dispOf S H η z t i ω ≤ 101 / 91 * (dispOf S H η z (sa k) i ω +
          momC200 hy B * (ε₂ ^ (1 / 200 : ℝ) + (heightLength (1 - sa k) η)⁻¹) / 101 +
          heightLength (1 - sa k) η ^ (-0.2 : ℝ)) := hL
      linarith only [hL', herr]
    · have g1 : ε₂ ≤ mcEps2 hy B (1 / ((j : ℝ) + 1) / 2) := by
        rw [← hδj]
        exact hε₂om.trans (omEps_le_mcEps2 hy B ε)
      have g2 : mcH0 hy B (1 / ((j : ℝ) + 1) / 2) ≤ heightLength (1 - sa k) η := by
        rw [← hδj]
        exact mcH0_le_of hy B qStar Cd hJM hhalf
      have g3 : M3.dampedSup (Y k z i) (sa k) (window (sa k) (sb k) σ) ω ≤
          ENNReal.ofReal (mcDelta hy B (1 / ((j : ℝ) + 1) / 2)) := by
        rw [← hδj]
        exact hD.trans (ENNReal.ofReal_le_ofReal (rpow_le_mcDelta hy B qStar Cd hJM hhalf))
      have c := hOK.2.1 j g1 g2 g3 t ht1 ht2 hfull
      rw [← hδj] at c
      linarith only [c]
  have hJJ : heightLength (1 - (sJ : ℝ)) η ≤ J := by
    rw [hst.timeJ]
    exact QD.Lib.heightLength_start_le (by linarith only [hJ1]) hst.eta_nonneg
  have key := disp_om_le_of_J (m := fun u => dispOf S H η z u i ω) (δ := epsGrid ε / 2) (e := ε / 15) hFpos hJF hTF
    hJ1 hJJ (by have := epsGrid_pos ε; positivity) (dispOf_nonneg i ω (hpos _ (hσJ ω).1)) hstep ht1 ht2 hh
  have hx : J ^ (-78 : ℝ) ≤ ε / 18 :=
    (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans (rpow_neg_two_le hε hε2.le hJε)
  have hδ : epsGrid ε / 2 ≤ ε / 2 := by have := epsGrid_le hε; linarith only [this]
  exact key.trans (om_final hε (h0 z hz i) (Real.rpow_nonneg (by linarith only [hJ1]) _) hx hδ le_rfl)

end QD.Propagation
