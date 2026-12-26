module

public import QD.Proofs.FContinuation.BErrUnionGood
public import QD.Proofs.FContinuation.AUnion
public import QD.Proofs.FContinuation.FromStmt

/-!
# Proposition 11.5, part (b): the union over the intervals, mesh points and pairs

proof of Proposition 11.5 ("Take a deterministic mesh of final times ... Summing the failure bounds over the
`O(1 + log n)` intervals, ... mesh points, ... pairs ... gives at most `C(n+M)^C exp(CM - cJ^{0.00005})`"). Given the per-point
bound of Steps 1–3 (`FeedBound`), the failure event of the error bounds is contained in the failure event of part (a)
(`partA_union`, for the trace bound `dv`) and the union, over the index `k < n` of the interval, the mesh index
`i < ⌈1/δ⌉ + 1` (`δ = 1/(12000nK¹³)`) and the pair, of the failure events of `FeedBound` at the mesh point `meshPt s_a s_b δ i`
(`exists_meshPt`): outside them `bErr_good` gives `bErr`. The count is at most `48008(3C₁)¹³e^{28R}` (`count_mesh_le`) and
the sum at most `K e^{KR - κ J^{0.00005}}` (`fail_sum_le`). For `M = 0` the event is empty (`false_of_M_zero`).
-/

@[expose] public section

open MeasureTheory Set QD.Lib.DoublingScales
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.CubeBox

/-- The mesh points of an interval lie in it. -/
lemma meshPt_mem {sa sb : ℝ≥0} (h : sa ≤ sb) (δ : ℝ) (i : ℕ) : sa ≤ meshPt sa sb δ i ∧ meshPt sa sb δ i ≤ sb :=
  ⟨le_min le_self_add h, min_le_right _ _⟩

/-- **The union of part (b)**, from the per-point bound `FeedBound` of Steps 1–3. -/
theorem partB_err_union_of_feed (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    (hinv : QD.M7aInversesClaim.Stmt) (hboxes : QD.M2Boxes.Stmt) (haug : QD.AugmentBrownian.Stmt)
    (hex : QD.ExitStopping.Stmt) (hward : QD.WardPairClaim.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {Cgrid : ℝ} {qStar : ℕ}
    (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) {ν₀ : ℝ}
    (hfeed : FeedBound cstar a b Cgrid qStar Cd further ν₀) :
    ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∃ K c' J₀ : ℝ, 0 < K ∧ 0 < c' ∧ ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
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
    ∀ (σ : Ω → ℝ≥0) (gP : ℂ → ℝ≥0 → Ω → Λ → ℂ),
    IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) → (∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) → ∀ B : Set Ω,
    EventHyp c n J ν₀ ε₂ η U 𝒢 qStar Cd further sJ sF H' σ gP B →
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
          heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
          heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
          ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z₁ ∈ U, ∃ z₂ ∈ U,
            ¬ bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
              (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂
              (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))}) ≤
        ENNReal.ofReal (K * Real.exp (K * J ^ ν₀ - c' * J ^ (0.00005 : ℝ))) * P A := by
  obtain ⟨KA, cA, εA, JA, hKA, hcA, hεA, hPA⟩ := partA_union hInc hob hstab haug hrc hex hc0 hc1 ha hab hb hq hCd hfur
  obtain ⟨C₁, εG, JG, hC₁, hεG, hJG, hGood⟩ := bErr_good hinv hboxes hward hc0 hc1 ha hab hb (qStar := qStar)
    (Cd := Cd) (further := further) (ν₀ := ν₀)
  obtain ⟨εF, hεF, hF⟩ := hfeed
  refine ⟨min εA (min εG εF), lt_min hεA (lt_min hεG hεF), fun ε₂ hε0 hε => ?_⟩
  obtain ⟨CF, cF, JF, hCF, hcF, hPF⟩ := hF ε₂ hε0 (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεA' : ε₂ ≤ εA := hε.trans (min_le_left _ _)
  have hεG' : ε₂ ≤ εG := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC₂ : 0 ≤ 48008 * (3 * C₁) ^ 13 := by positivity
  refine ⟨2 * (48008 * (3 * C₁) ^ 13 * CF + CF + KA + 28), min cF cA, max (max JA JF) JG, by positivity,
    lt_min hcF hcA, ?_⟩
  intro M J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ hσr B hB A hA
  classical
  have hJA : JA ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ)
  have hJF : JF ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have hJG' : JG ≤ J := (le_max_right _ _).trans hJ
  obtain ⟨hJ2, -, -, hn1, hMJ, hlog, hη0, hηJ, hηn, -, -⟩ := setting_facts hset hUc
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos (by linarith) ν₀
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · -- no trace field satisfies the conditions of the evolution for `M = 0`
    subst hM0
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨⟨-, hω⟩, -⟩
    obtain ⟨x, hx⟩ : Λ.Nonempty := by
      rw [← Finset.card_pos, QD.Lib.PersistShared.card_cube hΛ]
      exact pow_pos hn1 3
    obtain ⟨z, hz⟩ : ∃ z, z ∈ U := by
      rcases hUc with ⟨-, E, rfl⟩ | ⟨-, ⟨hlen, -⟩, -⟩
      · exact ⟨_, List.mem_singleton_self _⟩
      · rcases hlen with h | h <;> exact List.exists_mem_of_length_pos (by omega)
    have h := hB ω hω sJ le_rfl (hσr ω).1 z hz
    exact false_of_M_zero hR ⟨x, hx⟩ h.1 h.2.2.2.1
  obtain ⟨hF1, -⟩ := finalTime_le_one hn1 η
  rw [← hsF] at hF1
  have hpos : 0 < 1 - (sF : ℝ) + η := pos_of_le_finalTime hn1 hηn hsF.le
  have hJh : 1 ≤ heightLength (1 - (sJ : ℝ)) η := by
    have := half_le_heightLength_sJ (by linarith) hη0 hηJ
    rw [← hsJ] at this
    linarith
  have hFn : heightLength (1 - (sF : ℝ)) η ≤ n := hsF ▸ heightLength_finalTime_le hn1 hηn
  obtain ⟨hok, hrng, hsel⟩ := hyp_facts hstab hc0 hc1 (isBox_of_isCubeOfSide hΛ hn1) hc hdeg hM hBI hF1 hr₀
    (fun ω => (hσr ω).2) hB
  have hGP : ∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U,
      shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω) = selR c t z (H' t ω) := by
    intro ω hω t h1 h2 z hz
    rw [hsel ω hω t h1 h2 z hz]
    rfl
  have hA' := hPA ε₂ hε0 hεA' ν₀ M J hJA n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI σ hσ
    (fun ω => (hσr ω).2) B hok hrng (fun z t ω => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) hGP A hA
  -- the mesh
  set K : ℝ := C₁ * ((n : ℝ) ^ 2 + (J ^ ν₀) ^ 2 + 1) with hKdef
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC₁ (le_add_of_nonneg_left (by positivity))
  obtain ⟨hδ, -, -, -⟩ := mesh_rho hn1 hK1
  set δ : ℝ := 1 / (12000 * (n : ℝ) * K ^ 13) with hδdef
  set N : ℕ := ⌈1 / δ⌉₊ + 1 with hN
  let cond : ℕ → ℝ≥0 → ℝ≥0 → Prop := fun k sa sb => sa ≤ sb ∧ sJ ≤ sa ∧ sb ≤ sF ∧
    heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
    heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η)
  let ev : ℕ → ℕ → ℂ → ℂ → Set Ω := fun k i z₁ z₂ => A ∩ B ∩ {ω | ∃ sa sb : ℝ≥0, cond k sa sb ∧
    ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ meshPt sa sb δ i ∧ s₂ ≤ σ ω ∧
      ¬ meshEst (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
        (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂
        (meshPt sa sb δ i) (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) / 4)}
  set bd : ℝ := CF * Real.exp (CF * J ^ ν₀ - cF * J ^ (0.00005 : ℝ)) with hbd
  have hone : ∀ k i, ∀ z₁ ∈ U, ∀ z₂ ∈ U, P (ev k i z₁ z₂) ≤ ENNReal.ofReal bd * P A := by
    intro k i z₁ hz₁ z₂ hz₂
    by_cases hk : ∃ sa sb, cond k sa sb
    · obtain ⟨sa, sb, hc'⟩ := hk
      obtain ⟨hm1, hm2⟩ := meshPt_mem hc'.1 δ i
      refine le_trans (measure_mono ?_) (hPF M J hJF n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ
        hsF H' hBI hr₀ σ gP hσ hσr B hB k sa sb hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2 _ hm1 hm2 z₁ hz₁ z₂ hz₂ A hA)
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
  have hsub : A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
      heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
      heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
      ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z₁ ∈ U, ∃ z₂ ∈ U,
        ¬ bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
          (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂
          (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))} ⊆
      (A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
        heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
        heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
        ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z ∈ U, ∃ x y : Λ,
          J ^ (0.00003 : ℝ) * heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ)) <
            matOpNorm (block (shiftedResolvent (H' s₂ ω) (walkMatrix c Λ) s₂ z (gP z s₂ ω) -
              shiftedResolvent (H' s₁ ω) (walkMatrix c Λ) s₁ z (gP z s₁ ω)) x y)}) ∪
      ⋃ k ∈ Finset.range n, ⋃ i ∈ Finset.range N, ⋃ z₁ ∈ U.toFinset, ⋃ z₂ ∈ U.toFinset, ev k i z₁ z₂ := by
    rintro ω ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3, g4, z₁, hz₁, z₂, hz₂, hbad⟩
    by_contra hnot
    have hab' : sa ≤ sb := (g1.trans g2).trans g3
    obtain ⟨i, hi, hs'1, hs'2, hs'δ⟩ := exists_meshPt hδ (g1.trans g2) g3
    have hk : k < n := index_le hJh (NNReal.coe_le_coe.2 (hab'.trans h2)) hpos hFn h3
    have hiN : i < N := by
      refine lt_of_lt_of_le hi (meshCount_le hδ ?_)
      have : (sb : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 h2).trans hF1
      linarith [sa.coe_nonneg]
    refine hbad (hGood ε₂ hε0 hεG' M J hJG' n hset Λ hΛ c hc hdeg 𝒢 η U hUc hUre hM Ω mΩ ℱ W sJ sF hsJ hsF H' hBI σ gP
      hσr B hB ω hωB k sa sb h1 h2 h3 h4 s₁ s₂ _ g1 g2 g4 hs'1 hs'2 hs'δ z₁ hz₁ z₂ hz₂ (fun z hz x y => ?_) ?_)
    · by_contra hlt
      exact hnot (Or.inl ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3, g4, z, hz, x, y, not_le.1 hlt⟩)
    · by_contra hm
      refine hnot (Or.inr (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hiN,
        Set.mem_iUnion₂.2 ⟨z₁, List.mem_toFinset.2 hz₁, Set.mem_iUnion₂.2 ⟨z₂, List.mem_toFinset.2 hz₂, ?_⟩⟩⟩⟩))
      exact ⟨⟨hωA, hωB⟩, sa, sb, ⟨hab', h1, h2, h3, h4⟩, s₁, s₂, g1, g2, hs'1, g4, hm⟩
  -- the count
  have hU2 : U.toFinset.card ≤ 2 := by
    refine (List.toFinset_card_le U).trans ?_
    rcases hUc with ⟨-, E, rfl⟩ | ⟨-, ⟨hlen, -⟩, -⟩
    · simp
    · omega
  have hnR : (n : ℝ) ≤ Real.exp (J ^ ν₀) := by
    calc (n : ℝ) ≤ n + M := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      _ = Real.exp (Real.log (n + M)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (J ^ ν₀) := Real.exp_le_exp.2 hlog
  have hcount : ((n * N * (U.toFinset.card * U.toFinset.card) : ℕ) : ℝ) ≤
      48008 * (3 * C₁) ^ 13 * Real.exp (28 * J ^ ν₀) := by
    have hN' : N = ⌈12000 * (n : ℝ) * K ^ 13⌉₊ + 1 := by rw [hN, hδdef, one_div_one_div]
    have hu : ((U.toFinset.card * U.toFinset.card : ℕ) : ℝ) ≤ 4 := by
      have : U.toFinset.card * U.toFinset.card ≤ 4 := by nlinarith
      exact_mod_cast this
    have := count_mesh_le hn1 hR.le hC₁ hnR
    rw [← hKdef, ← hN'] at this
    calc ((n * N * (U.toFinset.card * U.toFinset.card) : ℕ) : ℝ) =
        (n : ℝ) * (N : ℝ) * ((U.toFinset.card * U.toFinset.card : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (n : ℝ) * (N : ℝ) * 4 := by gcongr
      _ ≤ _ := this
  have hbd0 : 0 ≤ bd := by positivity
  have hw0 : 0 ≤ J ^ (0.00005 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hreal : KA * Real.exp (KA * J ^ ν₀ - cA * J ^ (0.00005 : ℝ)) +
      ((n * N * (U.toFinset.card * U.toFinset.card) : ℕ) : ℝ) * bd ≤
      2 * (48008 * (3 * C₁) ^ 13 * CF + CF + KA + 28) *
        Real.exp (2 * (48008 * (3 * C₁) ^ 13 * CF + CF + KA + 28) * J ^ ν₀ - min cF cA * J ^ (0.00005 : ℝ)) := by
    have h := fail_sum_le (c := cF) (cA := cA) hC₂ hCF.le hKA.le hR.le hw0
    have h2 := mul_le_mul_of_nonneg_right hcount hbd0
    rw [hbd] at h2 ⊢
    linarith
  calc _ ≤ P ((A ∩ B ∩ _) ∪
        ⋃ k ∈ Finset.range n, ⋃ i ∈ Finset.range N, ⋃ z₁ ∈ U.toFinset, ⋃ z₂ ∈ U.toFinset, ev k i z₁ z₂) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (KA * Real.exp (KA * J ^ ν₀ - cA * J ^ (0.00005 : ℝ))) * P A +
        ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range N, ∑ z₁ ∈ U.toFinset, ∑ z₂ ∈ U.toFinset,
          ENNReal.ofReal bd * P A := by
        refine (measure_union_le _ _).trans (add_le_add hA' ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z₁ hz₁ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z₂ hz₂ => ?_)
        exact hone k i z₁ (List.mem_toFinset.1 hz₁) z₂ (List.mem_toFinset.1 hz₂)
    _ = ENNReal.ofReal (KA * Real.exp (KA * J ^ ν₀ - cA * J ^ (0.00005 : ℝ)) +
        ((n * N * (U.toFinset.card * U.toFinset.card) : ℕ) : ℝ) * bd) * P A := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_add (mul_nonneg hKA.le (Real.exp_pos _).le) (mul_nonneg (Nat.cast_nonneg _) hbd0),
          ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        push_cast
        ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _

end QD.FContinuation
