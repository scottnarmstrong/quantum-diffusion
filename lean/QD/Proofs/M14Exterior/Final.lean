module

public import QD.Proofs.M14Exterior.Eventually
public import QD.Proofs.M14Exterior.EntryEvent
public import QD.Lib.DirectionsCore
public import QD.Lib.M6Path

/-!
# Lemma 19.6: the assembly at one energy, one centre and one level

Outside the failure event of Proposition 14.1 (some candidate set carries the count of
`Im G⁰`), the event of `count_event` (the count passes to every `𝒜 ⊆ ∂⁺𝖢`) and the event of `entry_event` (the entries of
`G^e` on `∂⁺𝖢` are at most `L`), both estimates of the lemma hold; each event has probability at most `J^{-D}`
(`final_bound`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal NNReal

namespace QD.M14Exterior

open QD.Lib.RegionPaths QD.Lib.L1Shells

/-- The time `s_J ∈ [1/2, 1]` for `log J ≥ 1`. -/
lemma time_bounds {J : ℝ} (hJ : 0 < J) (hx : 1 ≤ Real.log J) :
    1 / 2 ≤ ((timeOf J).toNNReal : ℝ) ∧ ((timeOf J).toNNReal : ℝ) ≤ 1 := by
  have h2 : J ^ (-2 : ℝ) ≤ 1 / 3 := by
    rw [Real.rpow_def_of_pos hJ, mul_neg, Real.exp_neg]
    have := Real.add_one_le_exp (Real.log J * 2)
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ _
  have ht : 0 ≤ timeOf J := by unfold timeOf; linarith
  rw [Real.coe_toNNReal _ ht]
  unfold timeOf
  constructor <;> linarith

/-- The shell `𝒮_{l+1}` lies off the ball. -/
lemma shell_not_ball {Λ' : Finset Site} {x₀ : Site} {l : ℕ} {a : Site} (ha : a ∈ shellSet x₀ (l + 1)) (h : a ∈ Λ') :
    (⟨a, h⟩ : Λ') ∉ ballSites Λ' x₀ l := fun hb => by
  have h1 := mem_shellBall.1 (Finset.mem_filter.1 hb).2
  have h2 := mem_shellSet.1 ha
  change Site.norm1 (a - x₀) ≤ l at h1
  omega

/-- **The assembly.** -/
theorem final_bound (hPoly : QD.M5Polynomial.Stmt) (hMin : QD.M5Minors.Stmt) (hPaths : QD.Paths.Stmt)
    (hP : QD.Products.Stmt) (hMatch : QD.M5MatchingClaim.Stmt) (hGB : QD.GaussBallClaim.Stmt)
    (hRays : QD.OutwardRaysClaim.Stmt) (hCB : QD.CauchyBinet.Stmt) (hI : QD.CauchyInterlacing.Stmt)
    (hE : QD.ExteriorPowerFormula.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (hcg : 0 < 1 / 2 * cstar) (hC : 1 / 2 * cstar ≤ 1) (l N : ℕ) {νe D : ℝ} (hνe : 0 < νe) {M : ℕ}
    (hMp : polyStart hPoly hcg hC 27 ≤ M) (hMm : momStart hMin 4 hcg hC 27 ≤ M) (c : Cond)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {J E : ℝ} (hJ : 0 < J) (hE3 : |E| ≤ 3) (x₀ : Site) {Λ' : Finset Site}
    (hΛ' : IsCubeCenteredNear x₀ ⌈J ^ (80 : ℝ)⌉₊ Λ')
    (hnum : NumOK (momConst hMin 4 hcg hC 27) (polyConst hPoly hcg hC 27) l N νe D M (Real.log J)
      (countRadius 1 J M))
    (hLC : P {ω | ¬ ∃ A : Finset Λ', A.Nonempty ∧ A.card ≤ N ∧ (∀ x ∈ A, supDist x₀ x.1 ≤ countRadius 1 J M) ∧
        kStarOf l * M ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E
          (hermitianBM (walkMatrix c Λ') W (timeOf J).toNNReal ω))) (orbitalsOf M A)) (J ^ (-nuStarOf l νe))} ≤
      ENNReal.ofReal (J ^ (-D))) :
    P {ω | ¬ ((∀ 𝒜 : Finset Site, 𝒜 ⊆ shellSet x₀ (l + 1) → 𝒜.Nonempty →
          ((𝒜.card : ℝ) - 1 / 8) * M ≤ eigCountAtLeast (matImPart (matCompress (geOf (orbitalsOf M (ballSites Λ' x₀ l))
            (deletedResolvent (hermitianBM (walkMatrix c Λ') W (timeOf J).toNNReal ω) (scalarShift J E)
              (orbitalsOf M (ballSites Λ' x₀ l)))) 𝒜 𝒜)) (J ^ (-νe))) ∧
        matOpNorm (matCompress (geOf (orbitalsOf M (ballSites Λ' x₀ l))
            (deletedResolvent (hermitianBM (walkMatrix c Λ') W (timeOf J).toNNReal ω) (scalarShift J E)
              (orbitalsOf M (ballSites Λ' x₀ l)))) (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) ≤ J ^ (3 * νe))} ≤
      ENNReal.ofReal (3 * J ^ (-D)) := by
  classical
  set x := Real.log J with hxdef
  obtain ⟨h16, hx1, hbigx, h₁, h₂, hq, hA, hD, hg, hh, hi⟩ := hnum
  have hx0 : 0 < x := by linarith
  have hrp : ∀ a : ℝ, J ^ a = Real.exp (a * x) := fun a => by rw [Real.rpow_def_of_pos hJ, mul_comm]
  set Rc := countRadius 1 J M with hRcdef
  have hRcx : (Rc : ℝ) ≤ x := by
    have := QD.Lib.DirectionsCore.countRadius_le (cRad := 1) (J := J) (M := M) zero_le_one hx0.le (by omega)
    linarith
  have hbig : ∀ y : Site, (∀ i, |y i - x₀ i| ≤ sideOf Rc (rZero l)) → y ∈ Λ' := by
    intro y hy
    refine mem_of_near hΛ' ?_ hy
    have h1 : ((2 * sideOf Rc (rZero l) + 3 : ℕ) : ℝ) ≤ 4 * x + 8 * rZero l + 7 := by
      rw [sideOf]
      push_cast
      linarith
    have h2 : Real.exp (80 * x) ≤ (⌈J ^ (80 : ℝ)⌉₊ : ℝ) := by
      rw [← hrp]
      exact Nat.le_ceil _
    exact_mod_cast h1.trans (hbigx.trans h2)
  have hSh : ∀ a ∈ shellSet x₀ (l + 1), a ∈ Λ' := fun a ha => hbig a fun i => by
    have h1 := (abs_sub_le_norm1 a x₀ i).trans_eq (mem_shellSet.1 ha)
    have h2 : l + 1 ≤ sideOf Rc (rZero l) := by unfold sideOf rZero; omega
    push_cast at h1
    exact h1.trans (by exact_mod_cast h2)
  obtain ⟨hz, hzn⟩ := QD.Lib.DirectionsCore.shift_facts hJ hx1 hE3
  obtain ⟨hs, hs1⟩ := time_bounds hJ hx1
  obtain ⟨hmeas, hmap, hlaw⟩ := law_cut hW hcs.le (by linarith) c hc hdeg (timeOf J).toNNReal hs hs1
    (ballSites Λ' x₀ l)
  obtain ⟨BadC, hBadC, hgood⟩ := count_event hPoly hMatch hCB hMin hE hP hI hPaths hRays x₀ l N Rc hbig hcg hC hMp
    hMm h16 _ hlaw hz hzn hνe hx0 h₁ h₂ hq hA hD
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hEnt := entry_event hGB c hc0 hdeg hs (ballSites Λ' x₀ l) (shellSet x₀ (l + 1)) hSh (shellSet_nonempty x₀ _)
    (card_shellSet_le x₀ l) hz h16 hg hh hi
  set H' : Ω → Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ := fun ω => hermitianBM (walkMatrix c Λ') W (timeOf J).toNNReal ω
    with hH'
  set 𝓑 := orbitalsOf M (ballSites Λ' x₀ l) with h𝓑
  set Bad3 := EntryBad ((Finset.univ : Finset (shellSet x₀ (l + 1) × Fin M)).map (orbEmb (shellSet x₀ (l + 1)) hSh))
    siteOrb (scalarShift J E) (Real.exp (-(νe * x)))
    (Real.exp (3 * νe * x) / (((shellSet x₀ (l + 1)).card * M : ℕ) : ℝ) ^ 2) (M - M / 8) with hBad3
  have hP2 : P {ω | H' ω ∈ decouple 𝓑 ⁻¹' BadC} ≤ ENNReal.ofReal (J ^ (-D)) := by
    refine (prob_le_law hmeas hmap _).trans ((law_decouple_le _ _ _).trans (hBadC.trans_eq ?_))
    rw [hrp, neg_mul]
  have hP3 : P {ω | H' ω ∈ decouple 𝓑 ⁻¹' Bad3} ≤ ENNReal.ofReal (J ^ (-D)) := by
    refine (prob_le_law hmeas hmap _).trans ((law_decouple_le _ _ _).trans (hEnt.trans_eq ?_))
    rw [hrp, neg_mul]
  have hτ : J ^ (-νe) = Real.exp (-(νe * x)) := by rw [hrp, neg_mul]
  have hτ₁ : J ^ (-nuStarOf l νe) = Real.exp (-(nuStarOf l νe * x)) := by rw [hrp, neg_mul]
  have hsub : {ω | ¬ ((∀ 𝒜 : Finset Site, 𝒜 ⊆ shellSet x₀ (l + 1) → 𝒜.Nonempty →
          ((𝒜.card : ℝ) - 1 / 8) * M ≤ eigCountAtLeast (matImPart (matCompress (geOf 𝓑
            (deletedResolvent (H' ω) (scalarShift J E) 𝓑)) 𝒜 𝒜)) (J ^ (-νe))) ∧
        matOpNorm (matCompress (geOf 𝓑 (deletedResolvent (H' ω) (scalarShift J E) 𝓑)) (shellSet x₀ (l + 1))
          (shellSet x₀ (l + 1))) ≤ J ^ (3 * νe))} ⊆
      ({ω | ¬ ∃ A : Finset Λ', A.Nonempty ∧ A.card ≤ N ∧ (∀ x ∈ A, supDist x₀ x.1 ≤ Rc) ∧
        kStarOf l * M ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E (H' ω))) (orbitalsOf M A))
          (J ^ (-nuStarOf l νe))} ∪ {ω | H' ω ∈ decouple 𝓑 ⁻¹' BadC}) ∪ {ω | H' ω ∈ decouple 𝓑 ⁻¹' Bad3} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hn
    obtain ⟨⟨⟨A, -, hAc, hAR, hcnt⟩, h2⟩, h3⟩ := hn
    have hH : (H' ω).IsHermitian := QD.Lib.M6Path.isHermitian_input _ _
    rw [hτ₁] at hcnt
    have key := hgood (H' ω) hH h2 A (mem_candidates hAc hAR) hcnt
    refine hω ⟨fun 𝒜 h𝒜 hne => ?_, ?_⟩
    · have h := key 𝒜 h𝒜 hne
      rw [hτ]
      have hk : 1 ≤ 𝒜.card := Finset.card_pos.2 hne
      have hm : M / 8 ≤ 𝒜.card * M := (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ hk)
      have h8 : ((M / 8 : ℕ) : ℝ) ≤ (M : ℝ) / 8 := Nat.cast_div_le
      have hc : ((𝒜.card * M - M / 8 : ℕ) : ℝ) ≤ eigCountAtLeast (matImPart (matCompress (geOf 𝓑
          (deletedResolvent (H' ω) (scalarShift J E) 𝓑)) 𝒜 𝒜)) (Real.exp (-(νe * x))) := by exact_mod_cast h
      rw [Nat.cast_sub hm] at hc
      push_cast at hc
      linarith
    · have hcnt1 : ∀ a ∈ shellSet x₀ (l + 1), M - M / 8 ≤ eigCountAtLeast (matImPart (matCompress (geOf 𝓑
          (deletedResolvent (H' ω) (scalarShift J E) 𝓑)) {a} {a})) (Real.exp (-(νe * x))) := fun a ha => by
        have h := key {a} (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)
        rwa [Finset.card_singleton, one_mul] at h
      have hP0 : (0 : ℝ) < (((shellSet x₀ (l + 1)).card * M : ℕ) : ℝ) := by
        have := (shellSet_nonempty x₀ (l + 1)).card_pos
        exact_mod_cast Nat.mul_pos this (by omega)
      have hn := norm_step (ballSites Λ' x₀ l) (shellSet x₀ (l + 1)) hSh (fun a ha => shell_not_ball ha (hSh a ha)) hz
        (H' ω) hH h3 hcnt1
      refine hn.trans_eq ?_
      rw [hrp, mul_div_cancel₀ _ (pow_pos hP0 2).ne']
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hLC hP2)) hP3).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end QD.M14Exterior
