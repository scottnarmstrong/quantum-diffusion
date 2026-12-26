module

public import QD.Proofs.Propagation.BadStep2Interval

/-!
# Proposition 11.1, Step 2: one doubling interval of the common stop (almost surely)

proof of Proposition 11.1 ("The stop gives the hypotheses of Lemma 7.12"). `step2_interval`: for the
doubling interval `[s_a, s_b]`, `z ∈ U` and `i`, almost surely every path which reaches `s_a` inside the set `F` of the stop
(threshold `ε₂ ≤ εStop`) satisfies `IntervalOK`. Proof: the patch of `BadStep2Patch.lean`, the data of the stop at the path
which the patched input follows (`live_data_at`), then `momentcons_live` at each `δ = 1/(2(j+1))` and `moment_live`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}

/-- **The data of `momentcons_live` at one live point**, from the path `ω'` which the patched input follows there. -/
lemma live_data_at [Nonempty Λ] (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {ε₂ R' εd : ℝ}
    (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω' : Ω} {t : ℝ≥0} (hA : A = H t ω') (hJt : sJ ≤ t) (htF : t ≤ sF)
    (hx : state sJ H t ω' ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢) {z : ℂ} (hz : z ∈ U) :
    LiveAt (walkMatrix c Λ) A t ⟨z.re, η⟩ ∧ heightLength (1 - t) η ≤ n ∧
      matOpNorm (twoRes (resOf (walkMatrix c Λ) A t ⟨z.re, η⟩) (resOf (walkMatrix c Λ) A t ⟨z.re, η⟩)ᴴ -
        walkKernel (walkMatrix c Λ) t (mOf z.re η) (starRingEnd ℂ (mOf z.re η))) ≤ ε₂ * heightLength (1 - t) η ^ 2 ∧
      ∀ i, displacementError (1 - t) η i
        (twoRes (resOf (walkMatrix c Λ) A t ⟨z.re, η⟩) (resOf (walkMatrix c Λ) A t ⟨z.re, η⟩)ᴴ)
        (walkKernel (walkMatrix c Λ) t (mOf z.re η) (starRingEnd ℂ (mOf z.re η))) ≤ 1 := by
  have hzim := hst.im_eq z hz
  have h := stop_live_data (H := fun u => H u ω') hy hst hM hε hsmall hJt htF hx hz
  rw [hA, mk_re_im_eq hzim, walkKernel_mOf _ _ hzim]
  exact h

/-- A path reaching `s_a` inside the set of the stop is off the patch set. -/
lemma not_mem_patchSet_of {sa : ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {F : Set (State (Λ × Fin M))}
    {N : Set Ω} {σ : Ω → ℝ≥0} {ω : Ω} (hωN : ω ∉ N) (hstart : state sJ H sJ ω ∈ F) (hsaσ : sa ≤ σ ω) :
    ω ∉ patchSet sJ sa H F N σ := by
  rintro (h | h | h)
  · exact not_lt.2 hsaσ h
  · have h' : stateFrom sJ H sJ ω ∉ F := h
    rw [stateFrom_of_le le_rfl] at h'
    exact h' hstart
  · exact hωN h

/-- **Step 2 on one doubling interval of the common stop**: almost surely `IntervalOK` on every path reaching `s_a` inside the
set `F` of the stop. -/
theorem step2_interval [Nonempty Λ] (hy : Hyps) (hm2c : QD.M2Continuation.Stmt)
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {qStar : ℕ} {Cd : ℝ} {q₀ : ℕ}
    {further : List (ℕ × ℝ)} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) {ε₂ R' εd : ℝ} (hε₂ : 0 < ε₂)
    (hε₂S : ε₂ ≤ εStop hy B qStar Cd) (hFc : IsClosed (stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢))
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
    {k : ℕ} {sa sb : ℝ≥0} (hd : IsDoubling η sJ sF k sa sb) {z : ℂ} (hz : z ∈ U) (i : Fin 3)
    {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hY : M3.IsDampedMoment P (filt₂ P ℱ) (fun ι => W' ι.toLattice) (walkMatrix c Λ) η i sa (window sa sb σ)
      (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z) (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ) Y) :
    ∀ᵐ ω ∂P, ω ∉ N → state sJ H sJ ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 → sa ≤ σ ω →
      IntervalOK hy B (walkMatrix c Λ) H η z i sa sb σ Y ε₂ ω := by
  classical
  set S := walkMatrix c Λ with hS
  set F := stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 with hF
  set K := patchSet sJ sa H F N σ with hK
  have hJa : sJ ≤ sa := hd.1
  by_cases hex : ∃ ωp, ωp ∉ K
  swap
  · push Not at hex
    exact ae_of_all _ fun ω hωN hstart hsaσ => absurd (hex ω) (not_mem_patchSet_of hωN hstart hsaσ)
  obtain ⟨ωp, hωp⟩ := hex
  obtain ⟨hpa, -, -⟩ := not_mem_patchSet hωp
  have hsF : sa ≤ sF := hpa.trans (hσJ ωp).2
  have hab : sa ≤ sb := sa_le_sb hst hd hsF
  have hzim := hst.im_eq z hz
  set Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W' ι.toLattice with hWc
  set Hp := patchInput K ωp (H sa) sa Wc (direction S) with hHp
  set τ := window sa sb σ with hτdef
  have hHeq' : ∀ ω t, H t ω = H sa ω + ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sa ω : ℝ) : ℂ) • direction S ι :=
    fun ω t => hHeq ω sa t
  have hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2 := by
    have := jac_small hy B qStar Cd q₀ further ν₀ hJ
    linarith only [this, hε₂S]
  have hdat : ∀ ω t, sa ≤ t → t ≤ τ ω → LiveAt S (Hp t ω) t ⟨z.re, η⟩ ∧ heightLength (1 - t) η ≤ n ∧
      matOpNorm (twoRes (resOf S (Hp t ω) t ⟨z.re, η⟩) (resOf S (Hp t ω) t ⟨z.re, η⟩)ᴴ -
        walkKernel S t (mOf z.re η) (starRingEnd ℂ (mOf z.re η))) ≤ ε₂ * heightLength (1 - t) η ^ 2 ∧
      ∀ i, displacementError (1 - t) η i (twoRes (resOf S (Hp t ω) t ⟨z.re, η⟩) (resOf S (Hp t ω) t ⟨z.re, η⟩)ᴴ)
        (walkKernel S t (mOf z.re η) (starRingEnd ℂ (mOf z.re η))) ≤ 1 := by
    intro ω t h1 h2
    obtain ⟨ω', he, hJt, htσ, hx⟩ := patch_live (sb := sb) hJa hσN hσF hHeq' hωp ω t h1 h2
    exact live_data_at hy hst hM hε₂.le hsmall he hJt (htσ.trans (hσJ ω').2) hx hz
  have hbr : ∀ ω t, sa ≤ t → t ≤ τ ω → LiveAt S (Hp t ω) t ⟨z.re, η⟩ := fun ω t h1 h2 => (hdat ω t h1 h2).1
  have hdata : ∀ t ω, sa ≤ t → t ≤ τ ω → heightLength (1 - t) η ≤ 2 * heightLength (1 - sa) η ∧
      heightLength (1 - t) η ≤ n ∧
      matOpNorm (twoRes (resLive S Hp ⟨z.re, η⟩ sa τ t ω) (resLive S Hp ⟨z.re, η⟩ sa τ t ω)ᴴ -
        walkKernel S t (mOf z.re η) (starRingEnd ℂ (mOf z.re η))) ≤ ε₂ * heightLength (1 - t) η ^ 2 ∧
      ∀ i, dispLive S Hp z.re η sa τ i t ω ≤ 1 := by
    intro t ω h1 h2
    obtain ⟨-, d2, d3, d4⟩ := hdat ω t h1 h2
    refine ⟨height_le_window hst hd hsF h2, d2, ?_, fun i => ?_⟩
    · rw [resLive_eq h1 h2]
      exact d3
    · unfold dispLive
      rw [resLive_eq h1 h2]
      exact d4 i
  have hwin : ∀ ω, sa < τ ω → ω ∉ K ∧ τ ω ≤ σ ω ∧ state sJ H sJ ω ∈ F := fun ω hlt => by
    have hK' := (patch_eq (sb := sb) hJa hσN hHeq' ωp ω sa hlt).1
    obtain ⟨h1, -, h3⟩ := not_mem_patchSet hK'
    exact ⟨hK', max_le h1 (min_le_right _ _), h3⟩
  have hres : ∀ ω, sa < τ ω → ContinuousOn (fun t => resOf S (Hp t ω) t ⟨z.re, η⟩) (Set.Icc sa (τ ω)) := by
    intro ω hlt
    obtain ⟨-, hτσ, h3⟩ := hwin ω hlt
    have hc := continuousOn_resOf_stop (H := fun u => H u ω) hy hst hM hε₂.le hsmall hJa (hτσ.trans (hσJ ω).2)
      (hcont ω).continuousOn (fun u hu1 hu2 => hσF ω h3 u hu1 (hu2.trans hτσ)) hz
    rw [mk_re_im_eq hzim]
    refine hc.congr fun t _ => ?_
    exact congrArg (fun A => resOf S A (t : ℝ) z) (patch_eq (sb := sb) hJa hσN hHeq' ωp ω t hlt).2
  have hg : ∀ ω, sa < τ ω → ContinuousOn (fun t => branchOf S (Hp t ω) t ⟨z.re, η⟩) (Set.Icc sa (τ ω)) := by
    intro ω hlt
    obtain ⟨-, hτσ, h3⟩ := hwin ω hlt
    have hc := continuousOn_branchOf_stop (H := fun u => H u ω) hy hst hM hε₂.le hsmall hJa (hτσ.trans (hσJ ω).2)
      (hcont ω).continuousOn (fun u hu1 hu2 => hσF ω h3 u hu1 (hu2.trans hτσ)) hz
    rw [mk_re_im_eq hzim]
    refine hc.congr fun t _ => ?_
    exact congrArg (fun A => branchOf S A (t : ℝ) z) (patch_eq (sb := sb) hJa hσN hHeq' ωp ω t hlt).2
  have hτ := isStoppingTime_window hσ sa sb
  have hτF : ∀ ω, τ ω ≤ sF := fun ω => max_le hsF ((min_le_left _ _).trans hd.2.1)
  have hKm := measurableSet_patchSet hσ hJa (hHm sJ le_rfl) hFc hN hN0
  have hHpm : ∀ t, sa ≤ t → Measurable[filt₂ P ℱ t] (Hp t) := fun t ht =>
    measurable_patchInput K ωp (H sa) sa Wc (direction S) hKm (hHm sa hJa) (fun ι t => hW'.2.2.2.1 _ t) ht
  have hHpH : ∀ t ω, (Hp t ω).IsHermitian := by
    intro t ω
    have e : Hp t ω = patchStart K ωp (H sa) ω + (H t ω - H sa ω) := by
      rw [hHeq' ω t, add_sub_cancel_left]
      rfl
    rw [e]
    exact (isHermitian_patchStart K ωp (H sa) (fun ω => hHerm sa ω) ω).add ((hHerm t ω).sub (hHerm sa ω))
  have hHpeq : ∀ t ω, sa ≤ t → Hp t ω = Hp sa ω + ∑ ι : CubeDirection Λ M,
      ((W' ι.toLattice t ω - W' ι.toLattice sa ω : ℝ) : ℂ) • direction S ι :=
    fun t ω _ => patchInput_eq K ωp (H sa) sa Wc (direction S) t ω
  have hY' : M3.IsDampedMoment P (filt₂ P ℱ) (fun ι => W' ι.toLattice) S η i sa τ (resLive S Hp ⟨z.re, η⟩ sa τ)
      (fun t ω => (resLive S Hp ⟨z.re, η⟩ sa τ t ω)ᴴ) Y := by
    refine isDampedMoment_resLive (H := H) (fun ω t hlt _ _ => (patch_eq (sb := sb) hJa hσN hHeq' ωp ω t hlt).2) ?_
    rw [mk_re_im_eq hzim]
    exact hY
  have hh0 : 1 ≤ heightLength (1 - sa) η := by
    have := half_le_height_sa hst hd
    linarith only [this, hst.two_le]
  have hnull : ∀ N' : Set Ω, MeasurableSet N' → P N' = 0 → ∀ t, MeasurableSet[filt₂ P ℱ t] N' :=
    fun N' h1 h2 t => measurableSet_filt₂_of_null ℱ h1 h2 t
  have hmc := fun δ (hδ : 0 < δ) => momentcons_live hy hm2c B hst.cube hst.isBox hst.hc hst.hdeg hM (hst.re z hz)
    hst.eta_nonneg hst.eta_le_one hε₂ (hε₂S.trans (εStop_le_mcEps hy B qStar Cd)) hW' hnull hsF hst.sF_le_one hτ
    (le_window sa sb σ) hτF hHpm hHpH hHpeq hbr hres hg hh0 hdata i hY' δ hδ
  have hmo := moment_live hy hm2c B hst.cube hst.isBox hst.hc hst.hdeg hM (hst.re z hz)
    hst.eta_nonneg hst.eta_le_one hε₂ (hε₂S.trans (εStop_le_momentEps hy B qStar Cd)) hW' hnull hsF hst.sF_le_one hτ
    (le_window sa sb σ) hτF hHpm hHpH hHpeq hbr hres hg hh0 hdata i hY'
  have hall := ae_all_iff.2 fun j : ℕ => hmc (1 / ((j : ℝ) + 1) / 2) (by positivity)
  filter_upwards [hall, hmo] with ω hω hmω
  intro hωN hstart hsaσ
  have hKω : ω ∉ K := not_mem_patchSet_of hωN hstart hsaσ
  have hwe : τ ω = min sb (σ ω) := window_eq (le_min hab hsaσ)
  have hconv : ∀ t, sa ≤ t → t ≤ min sb (σ ω) →
      t ≤ τ ω ∧ dispLive S Hp z.re η sa τ i t ω = dispOf S H η z t i ω := fun t h1 h2 =>
    ⟨h2.trans_eq hwe.symm, dispLive_eq hzim i h1 (h2.trans_eq hwe.symm)
      ((patchInput_of_notMem K ωp (H sa) sa Wc (direction S) hKω t).trans (hHeq' ω t).symm)⟩
  have hsa := hconv sa le_rfl (le_min hab hsaσ)
  refine ⟨fun h1 h2 t ht1 ht2 => ?_, fun j h1 h2 h3 t ht1 ht2 hh => ?_, fun mstar hm t ht1 ht2 => ?_⟩
  · have hε3 : mcC200 hy B * (ε₂ ^ (1 / 200 : ℝ) + (heightLength (1 - sa) η)⁻¹) ≤ 1 :=
      eps3_le_one_of_J (mcC200_pos hy B) hε₂.le (hε₂S.trans (εStop_le_mc200 hy B qStar Cd))
        (mc200_le_jZero.trans hJ) (half_le_height_sa hst hd)
    have c := (hω 0).1 hε3 (by rw [hsa.2]; exact h1) h2 t ht1 (hconv t ht1 ht2).1
    rw [(hconv t ht1 ht2).2] at c
    exact c
  · have c := ((hω j).2 h1 h2 h3 t ht1 (hconv t ht1 ht2).1 hh).2
    rw [(hconv t ht1 ht2).2, hsa.2] at c
    exact c
  · have c := hmω mstar (fun t h1 h2 => by
      rw [(hconv t h1 (h2.trans_eq hwe)).2]
      exact hm t h1 (h2.trans_eq hwe)) t ht1 (hconv t ht1 ht2).1
    rw [(hconv t ht1 ht2).2, hsa.2] at c
    exact c

end QD.Propagation
