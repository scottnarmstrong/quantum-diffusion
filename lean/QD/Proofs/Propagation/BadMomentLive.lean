module

public import QD.Proofs.Propagation.BadMomentPatch
public import QD.Lib.ContinuationMap
public import QD.Lib.Lattice

/-!
# Proposition 11.1, Step 2: the hypotheses of Lemma 7.12 read on the live window

proof of Proposition 11.1 ("The stop gives the hypotheses of Lemma 7.12"). For an input `H` (the input patched
at `s_a`) and the window `τ` of a doubling interval, along which the branch of Proposition 5.1 exists with an invertible
Jacobian
(`LiveAt`) and has a continuous resolvent: the branch `branchLive` on the window is adapted and continuous there, the pair drift
of `G = resLive` is integrable on every live interval of every path (`intervalIntegrable_live`), and `X_{· ∧ τ} - X_{s_a}` is
the pair increment (7.20) (`isPairIncrement_live`), from Lemma 6.2.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The branch of Proposition 5.1 exists at `(t, H, z)` and the Jacobian at its resolvent is invertible.
-/
def LiveAt (S : Matrix Λ Λ ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (z : ℂ) : Prop :=
  M4.IsStabilityBranch H S t z (branchOf S H t z) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resOf S H t z) (resOf S H t z) * cplx S))

/-- The Jacobian at `Rᴴ`. -/
lemma LiveAt.adj {S : Matrix Λ Λ ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} {z : ℂ} (h : LiveAt S H t z) :
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resOf S H t z)ᴴ (resOf S H t z)ᴴ * cplx S)) :=
  QD.Lib.ContinuationMap.isUnit_one_sub_conjTranspose (S := S) (G := resOf S H t z) h.2

variable {sa : ℝ≥0} {τ : Ω → ℝ≥0} {z : ℂ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The resolvent on the live window, read along the real time. -/
lemma continuousOn_resLive_real {S : Matrix Λ Λ ℝ} {ω : Ω} {t : ℝ≥0} (ht : t ≤ τ ω)
    (hres : ContinuousOn (fun t => resOf S (H t ω) t z) (Set.Icc sa (τ ω))) :
    ContinuousOn (fun r : ℝ => resLive S H z sa τ r.toNNReal ω) (Set.Icc (sa : ℝ) t) := by
  have hmem : ∀ r ∈ Set.Icc (sa : ℝ) t, sa ≤ r.toNNReal ∧ r.toNNReal ≤ τ ω := fun r hr => by
    have hr0 : 0 ≤ r := sa.coe_nonneg.trans hr.1
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.2.trans (NNReal.coe_le_coe.2 ht)
  have hR := hres.comp continuous_real_toNNReal.continuousOn (fun r hr => hmem r hr)
  exact hR.congr fun r hr => resLive_eq (hmem r hr).1 (hmem r hr).2

/-- **The pair drift of `X = 𝒳(G, G^*)` is integrable on the live interval of every path** (the integrability hypothesis of
(7.20) in Lemma 7.12 and `M3MomentconsClaim`). -/
lemma intervalIntegrable_live {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hτa : ∀ ω, sa ≤ τ ω) (hbr : ∀ ω t, sa ≤ t → t ≤ τ ω → LiveAt (walkMatrix c Λ) (H t ω) t z)
    (hres : ∀ ω, sa < τ ω → ContinuousOn (fun t => resOf (walkMatrix c Λ) (H t ω) t z) (Set.Icc sa (τ ω))) :
    ∀ ω t, sa ≤ t → t ≤ τ ω → IntervalIntegrable (fun u : ℝ => Matrix.of.symm (M3.pairDriftOn (walkMatrix c Λ)
      u.toNNReal (resLive (walkMatrix c Λ) H z sa τ u.toNNReal ω) (resLive (walkMatrix c Λ) H z sa τ u.toNNReal ω)ᴴ
      Finset.univ)) volume sa t := by
  intro ω t h1 h2
  rcases (hτa ω).eq_or_lt with he | hs
  · have : t = sa := le_antisymm (h2.trans he.symm.le) h1
    rw [this]
  set S := walkMatrix c Λ
  have hS : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hc hdeg
  have hsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm (Λ := Λ)
  have hG := continuousOn_resLive_real h2 (hres ω hs)
  have hmem : ∀ r ∈ Set.Icc (sa : ℝ) t, sa ≤ r.toNNReal ∧ r.toNNReal ≤ τ ω := fun r hr => by
    have hr0 : 0 ≤ r := sa.coe_nonneg.trans hr.1
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.2.trans (NNReal.coe_le_coe.2 h2)
  have hd := continuousOn_pairDriftOn hS hsymm (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn hG
    (QD.Lib.CoeffContinuity.continuousOn_conjTranspose hG)
    (fun r hr => by
      have hl := hbr ω _ (hmem r hr).1 (hmem r hr).2
      rw [resLive_eq (hmem r hr).1 (hmem r hr).2]
      exact hl.2)
    (fun r hr => by
      have hl := hbr ω _ (hmem r hr).1 (hmem r hr).2
      simp only [Function.comp_apply]
      rw [resLive_eq (hmem r hr).1 (hmem r hr).2]
      exact hl.adj)
  have hof : Continuous fun A : Matrix Λ Λ ℂ => (Matrix.of.symm A : Λ → Λ → ℂ) := continuous_id
  refine (hof.comp_continuousOn hd).intervalIntegrable_of_Icc ?_
  exact NNReal.coe_le_coe.2 h1

/-- The branch on the live window is continuous on `[s_a, τ]`. -/
lemma continuousOn_branchLive {S : Matrix Λ Λ ℝ} (hτa : ∀ ω, sa ≤ τ ω)
    (hg : ∀ ω, sa < τ ω → ContinuousOn (fun t => branchOf S (H t ω) t z) (Set.Icc sa (τ ω))) (ω : Ω) :
    ContinuousOn (fun t => branchLive S H z sa τ t ω) (Set.Icc sa (τ ω)) := by
  rcases (hτa ω).eq_or_lt with he | hs
  · refine Set.Subsingleton.continuousOn ?_ _
    intro x hx y hy
    exact le_antisymm (hx.2.trans (he.symm.le.trans hy.1)) (hy.2.trans (he.symm.le.trans hx.1))
  · refine (hg ω hs).congr fun t ht => ?_
    simp only [branchLive, ht.1, ht.2, and_self, ite_true]

/-- **The branch on the live window is adapted.** -/
lemma stronglyAdapted_branchLive (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {ℱ : Filtration ℝ≥0 mΩ} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H t)) (h1 : ∀ ω (t : ℝ≥0), t ≤ τ ω → (t : ℝ) ≤ 1)
    (hHerm : ∀ t ω, (H t ω).IsHermitian) (hbr : ∀ ω t, sa ≤ t → t ≤ τ ω → LiveAt (walkMatrix c Λ) (H t ω) t z) :
    StronglyAdapted ℱ (branchLive (walkMatrix c Λ) H z sa τ) := by
  classical
  intro u
  by_cases hu : sa ≤ u
  · have hA : MeasurableSet[ℱ u] {ω | u ≤ τ ω} := by
      simpa only [WithTop.coe_le_coe] using hτ.measurableSet_ge u
    by_cases hu1 : (u : ℝ) ≤ 1
    · have hm := measurable_branch_on (m := ℱ u) hstab hc0 hc1 hbox hc hdeg hM (s := u) (z := z) ⟨u.2, hu1⟩ hA (hHm u hu)
        (fun ω hω => ⟨hHerm u ω, _, (hbr ω u hu hω).1⟩)
      have e : branchLive (walkMatrix c Λ) H z sa τ u = fun ω =>
          if ω ∈ {ω | u ≤ τ ω} then branchOf (walkMatrix c Λ) (H u ω) u z else 0 := by
        funext ω
        simp only [branchLive, hu, true_and, Set.mem_ofPred_eq]
      rw [e]
      exact hm.stronglyMeasurable
    · have e : branchLive (walkMatrix c Λ) H z sa τ u = fun _ => 0 := by
        funext ω
        have : ¬ u ≤ τ ω := fun h => hu1 (h1 ω u h)
        simp only [branchLive, this, and_false, ite_false]
      rw [e]
      exact stronglyMeasurable_const
  · have e : branchLive (walkMatrix c Λ) H z sa τ u = fun _ => 0 := by
      funext ω
      simp only [branchLive, hu, false_and, ite_false]
    rw [e]
    exact stronglyMeasurable_const

section Pair

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- **(7.20) on the live window** (the hypothesis `QD.M3.IsPairIncrement` of Lemma 7.12 and `M3MomentconsClaim`
at `G = resLive`, `g = branchLive`), from Lemma 6.2 (`exists_pair_m2c`) and `isPairIncrement_of_ae`. `hnull` holds for
`filt₂ P ℱ` (`QD.Lib.RegularStop.measurableSet_filt₂_of_null`). -/
theorem isPairIncrement_live (hEx : QD.ItoIntegralExists.Stmt) (hm2c : QD.M2Continuation.Stmt)
    (hstab : QD.Stability.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) (hz : z.re ∈ Set.Icc a b) (hz0 : 0 ≤ z.im) (hz1 : z.im ≤ 1)
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → ∀ t, MeasurableSet[ℱ t] N) {sF : ℝ≥0} (hsF : sa ≤ sF)
    (hF1 : (sF : ℝ) ≤ 1) (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (hτa : ∀ ω, sa ≤ τ ω)
    (hτF : ∀ ω, τ ω ≤ sF) (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H t)) (hHerm : ∀ t ω, (H t ω).IsHermitian)
    (hHeq : ∀ t ω, sa ≤ t → H t ω = H sa ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hbr : ∀ ω t, sa ≤ t → t ≤ τ ω → LiveAt (walkMatrix c Λ) (H t ω) t z)
    (hres : ∀ ω, sa < τ ω → ContinuousOn (fun t => resOf (walkMatrix c Λ) (H t ω) t z) (Set.Icc sa (τ ω))) :
    M3.IsPairIncrement P ℱ (fun ι => W ι.toLattice) (walkMatrix c Λ) Finset.univ sa τ
      (resLive (walkMatrix c Λ) H z sa τ) (fun t ω => (resLive (walkMatrix c Λ) H z sa τ t ω)ᴴ)
      (fun t ω => twoRes (resLive (walkMatrix c Λ) H z sa τ (min t (τ ω)) ω)
          (resLive (walkMatrix c Λ) H z sa τ (min t (τ ω)) ω)ᴴ -
        twoRes (resLive (walkMatrix c Λ) H z sa τ sa ω) (resLive (walkMatrix c Λ) H z sa τ sa ω)ᴴ) := by
  set S := walkMatrix c Λ
  set G := resLive S H z sa τ
  have hM0 : 0 < M := hM
  have hbrM : ∀ t ω, sa ≤ t → t ≤ τ ω →
      (if 0 < z.im then IsUpperSolution (H t ω) S t z (branchLive S H z sa τ t ω)
        else IsPositiveBranch (H t ω) S t z.re (branchLive S H z sa τ t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z (branchLive S H z sa τ t ω))
        (shiftedResolvent (H t ω) S t z (branchLive S H z sa τ t ω)) * cplx S)) := fun t ω h1 h2 => by
    have hl := hbr ω t h1 h2
    simp only [branchLive, h1, h2, and_self, ite_true]
    exact ⟨ite_of_stabilityBranch hl.1, hl.2⟩
  obtain ⟨B, NX, hNX, hB, hX⟩ := exists_pair_m2c (g := branchLive S H z sa τ) hm2c hc0 hc1 ha hab hb hΛ hc hdeg hM
    hz hz0 hz1 hW hsF hF1 hτ hτF (hHm sa le_rfl) hHerm (fun t ω h1 _ => hHeq t ω h1) hbrM
  have h1 : ∀ ω (t : ℝ≥0), t ≤ τ ω → (t : ℝ) ≤ 1 := fun ω t ht => (NNReal.coe_le_coe.2 (ht.trans (hτF ω))).trans hF1
  have hR := progressive_resWin hstab hc0 hc1 hbox hc hdeg hM0 hτ hHm h1
    (fun ω _ t ht1 ht2 => ⟨hHerm t ω, _, (hbr ω t ht1 ht2).1⟩) hres
  have hGR : ∀ ω t, sa < τ ω → sa ≤ t → t ≤ τ ω → G t ω = resWin S H z sa τ t ω :=
    fun ω t hs ht1 ht2 => resLive_eq_resWin ht1 ht2 hs
  have hprog : ∀ (ℓ : Module.Dual ℝ (Matrix Λ Λ ℂ)) ι, IsStronglyProgressive ℱ fun t ω =>
      ℓ (if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sa < t ∧ t ≤ τ ω then pairNoise S t (G t ω) (G t ω)ᴴ ι else 0) := by
    intro ℓ ι
    have e : (fun t ω => ℓ (if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sa < t ∧ t ≤ τ ω then
        pairNoise S t (G t ω) (G t ω)ᴴ ι else 0)) = fun t ω => ℓ (if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sa < t ∧
        t ≤ τ ω then pairNoise S t (resWin S H z sa τ t ω) (resWin S H z sa τ t ω)ᴴ ι else 0) := by
      funext t ω
      split_ifs with ht
      · rw [hGR ω t (ht.2.1.trans_le ht.2.2) ht.2.1.le ht.2.2]
      · rfl
    rw [e]
    exact progressive_pairNoise_dual S sa hτ hR ℓ ι
  exact isPairIncrement_of_ae (X := fun t ω => twoRes (G t ω) (G t ω)ᴴ) hEx
    (QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective) hnull hτ hτa hNX hprog hB hX
    (fun ℓ t ht => measurable_pairStopped S hτ hτa hR hGR ℓ t ht)

end Pair

end QD.Propagation
