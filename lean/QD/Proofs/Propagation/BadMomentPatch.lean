module

public import QD.Proofs.Propagation.BadMomentMeas
public import QD.Proofs.Propagation.BadMomentPair
public import QD.Proofs.Propagation.BadMomentRes

/-!
# Proposition 11.1, Step 2: (7.20) on the live window of a doubling interval

proof of Proposition 11.1 ("The stop gives the hypotheses of Lemma 7.12"). On a doubling interval `[s_a, s_b]`
with the window `τ = s_a ∨ (s_b ∧ σ)` and an input `H` (the input patched at `s_a`), the branch is read on the live window
(`branchLive`: the branch of Proposition 5.1 at the times of `[s_a, τ]`, `0` elsewhere) and `G = resLive` is its resolvent.
`isPairIncrement_live` gives (7.20), the hypothesis `QD.M3.IsPairIncrement` of Lemma 7.12 and
`M3MomentconsClaim`, from Lemma 6.2 (`exists_pair_m2c`) by `isPairIncrement_of_ae`, whose remaining hypotheses are
proved here: the windowed pair noise is progressive (`progressive_pairNoise_dual`) and the stopped pair process minus its drift
integral is measurable (`measurable_pairStopped`), both through the progressive windowed resolvent `resWin`
(`progressive_resWin`), which agrees with `G` on `(s_a, τ]`. `isDampedMoment_congr_res` carries a solution of (7.47)
over to resolvents which agree on `(s_a, τ]` (the patched ones).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The stability branch in the form of the hypothesis of Lemma 6.2. -/
lemma ite_of_stabilityBranch {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : M4.IsStabilityBranch H S t z g) :
    if 0 < z.im then IsUpperSolution H S t z g else IsPositiveBranch H S t z.re g := by
  by_cases hz : 0 < z.im
  · rw [ite_eq_left hz]
    rcases h with h | h
    · exact h
    · exact absurd h.1 hz.ne'
  · rw [ite_eq_right hz]
    rcases h with h | h
    · exact absurd h.1 hz
    · exact h.2

/-- **A solution of (7.47) for resolvents which agree on `(s_in, τ]`** is one for the others ((7.47) only reads
the resolvents there; the drift at the time `s_in` is a null set of the time integral). -/
lemma isDampedMoment_congr_res {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    {S : Matrix Λ Λ ℝ} {η : ℝ} {i : Fin 3} {sIn : ℝ≥0} {τ : Ω → ℝ≥0}
    {G₁ G₂ G₁' G₂' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hG : ∀ ω (t : ℝ≥0), sIn < t → t ≤ τ ω → G₁ t ω = G₁' t ω ∧ G₂ t ω = G₂' t ω)
    (h : M3.IsDampedMoment P ℱ W S η i sIn τ G₁ G₂ Y) : M3.IsDampedMoment P ℱ W S η i sIn τ G₁' G₂' Y := by
  obtain ⟨Mart, hM, hY⟩ := h
  have e : (fun ι (t : ℝ≥0) ω => if sIn < t ∧ t ≤ τ ω then
        (((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G₁ t ω) (G₂ t ω) ι)
      else 0) = fun ι t ω => if sIn < t ∧ t ≤ τ ω then
        (((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G₁' t ω) (G₂' t ω) ι)
      else 0 := by
    funext ι t ω
    split_ifs with ht
    · rw [(hG ω t ht.1 ht.2).1, (hG ω t ht.1 ht.2).2]
    · rfl
  rw [e] at hM
  refine ⟨Mart, hM, fun t ω ht => ?_⟩
  rw [hY t ω ht]
  refine congrArg (Mart t ω + ·) (matTimeIntegral_congr ht fun u hu _ => ?_)
  split_ifs with hτ
  · rw [(hG ω u hu hτ).1, (hG ω u hu hτ).2]
  · rfl

/-! ### The branch and the resolvent on the live window -/

/-- The branch of Proposition 5.1 at the times of the live window `[s_a, τ]`, `0` elsewhere. -/
noncomputable def branchLive (S : Matrix Λ Λ ℝ) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (sa : ℝ≥0)
    (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : Λ → ℂ :=
  if sa ≤ t ∧ t ≤ τ ω then branchOf S (H t ω) t z else 0

/-- The resolvent `G` of `branchLive` (the `G` of Lemma 7.12 and `M3MomentconsClaim` with `g = branchLive`). -/
noncomputable def resLive (S : Matrix Λ Λ ℝ) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (sa : ℝ≥0)
    (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent (H t ω) S t z (branchLive S H z sa τ t ω)

lemma resLive_eq {S : Matrix Λ Λ ℝ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {sa : ℝ≥0}
    {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (h1 : sa ≤ t) (h2 : t ≤ τ ω) : resLive S H z sa τ t ω = resOf S (H t ω) t z := by
  simp only [resLive, branchLive, h1, h2, and_self, ite_true, resOf]

lemma resLive_eq_resWin {S : Matrix Λ Λ ℝ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {sa : ℝ≥0}
    {τ : Ω → ℝ≥0} {t : ℝ≥0} {ω : Ω} (h1 : sa ≤ t) (h2 : t ≤ τ ω) (h3 : sa < τ ω) :
    resLive S H z sa τ t ω = resWin S H z sa τ t ω := by
  rw [resLive_eq h1 h2, resWin_eq h1 h2 h3]

/-! ### The hypotheses `hprog` and `hF` of `isPairIncrement_of_ae` -/

section Prog

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- The minimum of a time `t` and a stopping time is known at `t`. -/
lemma measurable_min_stop {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[ℱ t] fun ω => min t (τ ω) := by
  let : MeasurableSpace Ω := ℱ t
  refine measurable_of_Iic fun x => ?_
  by_cases htx : t ≤ x
  · have e : (fun ω => min t (τ ω)) ⁻¹' Set.Iic x = Set.univ :=
      Set.eq_univ_of_forall fun ω => (min_le_left _ _).trans htx
    rw [e]
    exact MeasurableSet.univ
  · have e : (fun ω => min t (τ ω)) ⁻¹' Set.Iic x = {ω | (τ ω : WithTop ℝ≥0) ≤ x} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, htx, false_or, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    rw [e]
    exact ℱ.mono (not_le.1 htx).le _ (hτ x)

/-- **The windowed pair noise of a progressive resolvent is progressive** (`hprog` of `isPairIncrement_of_ae`). -/
lemma progressive_pairNoise_dual (S : Matrix Λ Λ ℝ) (sa : ℝ≥0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) {R : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hR : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (R t ω)) (ℓ : Module.Dual ℝ (Matrix Λ Λ ℂ))
    (ι : CubeDirection Λ M) :
    IsStronglyProgressive ℱ fun t ω => ℓ (if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sa < t ∧ t ≤ τ ω then
      pairNoise S t (R t ω) (R t ω)ᴴ ι else 0) := by
  intro j
  have hset := QD.Lib.ItoTools.measurableSet_le_stoppingTime hτ j
  have hm := measurable_of_progressive hR j
  have ht := measurable_time (ℱ := ℱ) j
  let : MeasurableSpace Ω := ℱ j
  have hG : MeasM fun p : Set.Iic j × Ω => R p.1 p.2 :=
    fun x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hm)
  have hN := measM_pairNoise S ht hG hG.conjTranspose ι
  have hS : MeasurableSet {p : Set.Iic j × Ω | sa < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ τ p.2} := by
    have h1 : MeasurableSet {p : Set.Iic j × Ω | sa < (p.1 : ℝ≥0)} :=
      measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
    refine (h1.inter hset).congr ?_
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe]
  have hE : MeasM fun p : Set.Iic j × Ω => if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sa < (p.1 : ℝ≥0) ∧
      (p.1 : ℝ≥0) ≤ τ p.2 then pairNoise S (p.1 : ℝ≥0) (R p.1 p.2) (R p.1 p.2)ᴴ ι else 0 := fun x y => by
    have e : (fun p : Set.Iic j × Ω => (if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sa < (p.1 : ℝ≥0) ∧
        (p.1 : ℝ≥0) ≤ τ p.2 then pairNoise S (p.1 : ℝ≥0) (R p.1 p.2) (R p.1 p.2)ᴴ ι else 0) x y) = fun p =>
        if p ∈ {p : Set.Iic j × Ω | sa < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ τ p.2} then
          pairNoise S (p.1 : ℝ≥0) (R p.1 p.2) (R p.1 p.2)ᴴ ι x y else 0 := by
      funext p
      simp only [Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [e]
    exact Measurable.ite hS (hN x y) measurable_const
  exact (measurable_dual_of_measM hE ℓ).stronglyMeasurable

/-- The stopped pair process of a progressive resolvent minus its drift integral is measurable. -/
lemma measM_pairStopped (S : Matrix Λ Λ ℝ) {sa : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) {R : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hR : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (R t ω)) {t : ℝ≥0} (hst : sa ≤ t) :
    @MeasM Ω (ℱ t) Λ Λ fun ω => twoRes (R (min t (τ ω)) ω) (R (min t (τ ω)) ω)ᴴ - twoRes (R sa ω) (R sa ω)ᴴ -
      M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (R u ω) (R u ω)ᴴ Finset.univ else 0) sa t := by
  have hset := QD.Lib.ItoTools.measurableSet_le_stoppingTime hτ t
  have hm := measurable_of_progressive hR t
  have ht := measurable_time (ℱ := ℱ) t
  have hmin := measurable_min_stop hτ t
  let : MeasurableSpace Ω := ℱ t
  have hG : MeasM fun p : Set.Iic t × Ω => R p.1 p.2 :=
    fun x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hm)
  have hev : ∀ {f : Ω → Set.Iic t}, Measurable f → MeasM fun ω => R (f ω) ω := fun hf x y =>
    (hG x y).comp (hf.prodMk measurable_id)
  have h1 : MeasM fun ω => R (min t (τ ω)) ω :=
    hev (f := fun ω => ⟨min t (τ ω), min_le_left _ _⟩) hmin.subtype_mk
  have h2 : MeasM fun ω => R sa ω := hev (f := fun _ => ⟨sa, hst⟩) measurable_const
  have hD : MeasM fun p : Set.Iic t × Ω => if (p.1 : ℝ≥0) ≤ τ p.2 then
      M3.pairDriftOn S (p.1 : ℝ≥0) (R p.1 p.2) (R p.1 p.2)ᴴ Finset.univ else 0 := fun x y => by
    have hS : MeasurableSet {p : Set.Iic t × Ω | (p.1 : ℝ≥0) ≤ τ p.2} :=
      hset.congr (by ext p; simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe])
    have e : (fun p : Set.Iic t × Ω => (if (p.1 : ℝ≥0) ≤ τ p.2 then
        M3.pairDriftOn S (p.1 : ℝ≥0) (R p.1 p.2) (R p.1 p.2)ᴴ Finset.univ else 0) x y) = fun p =>
        if p ∈ {p : Set.Iic t × Ω | (p.1 : ℝ≥0) ≤ τ p.2} then
          M3.pairDriftOn S (p.1 : ℝ≥0) (R p.1 p.2) (R p.1 p.2)ᴴ Finset.univ x y else 0 := by
      funext p
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [e]
    exact Measurable.ite hS (QD.Lib.DriftMeas.measM_pairDriftOn S ht hG hG.conjTranspose Finset.univ x y) measurable_const
  exact ((measM_twoRes h1 h1.conjTranspose).sub (measM_twoRes h2 h2.conjTranspose)).sub
    (measM_matTimeIntegral (D := fun u ω => if u ≤ τ ω then M3.pairDriftOn S u (R u ω) (R u ω)ᴴ Finset.univ else 0)
      hst hD)

/-- **`hF` of `isPairIncrement_of_ae`** for a resolvent `G` which agrees on `[s_a, τ]` with a progressive `R` on the paths
with `s_a < τ`. -/
lemma measurable_pairStopped (S : Matrix Λ Λ ℝ) {sa : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (hsa : ∀ ω, sa ≤ τ ω)
    {G R : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hR : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (R t ω))
    (hGR : ∀ ω t, sa < τ ω → sa ≤ t → t ≤ τ ω → G t ω = R t ω) (ℓ : Module.Dual ℝ (Matrix Λ Λ ℂ)) (t : ℝ≥0)
    (hst : sa ≤ t) :
    Measurable fun ω => ℓ (twoRes (G (min t (τ ω)) ω) (G (min t (τ ω)) ω)ᴴ - twoRes (G sa ω) (G sa ω)ᴴ -
      M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (G u ω) (G u ω)ᴴ Finset.univ else 0) sa t) := by
  have hm := (@measurable_dual_of_measM Λ Ω (ℱ t) _ (measM_pairStopped S hτ hR hst) ℓ).mono (ℱ.le t) le_rfl
  have key : ∀ ω, twoRes (G (min t (τ ω)) ω) (G (min t (τ ω)) ω)ᴴ - twoRes (G sa ω) (G sa ω)ᴴ -
      M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (G u ω) (G u ω)ᴴ Finset.univ else 0) sa t =
      twoRes (R (min t (τ ω)) ω) (R (min t (τ ω)) ω)ᴴ - twoRes (R sa ω) (R sa ω)ᴴ -
      M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (R u ω) (R u ω)ᴴ Finset.univ else 0) sa t := by
    intro ω
    by_cases hs : sa < τ ω
    · have hmin1 : sa ≤ min t (τ ω) := le_min hst (hsa ω)
      have hI : M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (G u ω) (G u ω)ᴴ Finset.univ else 0)
          sa t = M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (R u ω) (R u ω)ᴴ Finset.univ else 0)
          sa t := matTimeIntegral_congr hst fun u hu _ => by
        split_ifs with hτu
        · rw [hGR ω u hs hu.le hτu]
        · rfl
      rw [hGR ω _ hs hmin1 (min_le_right _ _), hGR ω _ hs le_rfl (hsa ω), hI]
    · have he : τ ω = sa := le_antisymm (not_lt.1 hs) (hsa ω)
      have hmin : min t (τ ω) = sa := by rw [he, min_eq_right hst]
      have hz : ∀ D D' : ℝ≥0 → Matrix Λ Λ ℂ, M3.matTimeIntegral (fun u => if u ≤ τ ω then D u else 0) sa t =
          M3.matTimeIntegral (fun u => if u ≤ τ ω then D' u else 0) sa t := fun D D' =>
        matTimeIntegral_congr hst fun u hu _ => by
          have : ¬ u ≤ τ ω := by rw [he]; exact not_le.2 hu
          rw [ite_eq_right this, ite_eq_right this]
      rw [hmin, sub_self, sub_self, hz]
  have e : (fun ω => ℓ (twoRes (G (min t (τ ω)) ω) (G (min t (τ ω)) ω)ᴴ - twoRes (G sa ω) (G sa ω)ᴴ -
      M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (G u ω) (G u ω)ᴴ Finset.univ else 0) sa t)) =
      fun ω => ℓ (twoRes (R (min t (τ ω)) ω) (R (min t (τ ω)) ω)ᴴ - twoRes (R sa ω) (R sa ω)ᴴ -
      M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (R u ω) (R u ω)ᴴ Finset.univ else 0) sa t) :=
    funext fun ω => congrArg ℓ (key ω)
  rw [e]
  exact hm

end Prog

end QD.Propagation
