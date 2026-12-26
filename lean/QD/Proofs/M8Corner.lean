module

public import QD.Proofs.M8Corner.Union
public import QD.Statements.M8.M8Corner
public import QD.Statements.M8.M8Transport
public import QD.Statements.M8.M8Jacobian
public import QD.Statements.M8.M8InterpClaim

/-!
# Lemma 13.14: the count in the corner cube

Step 1 takes `p = m - 1` pivot coordinates of a maximal minor (`M8MaxminorClaim`) under the failure of the count. Step 2
takes
Gaussian auxiliary rows and uses clipping (Lemma 9.12). Step 3 rotates the orbitals at the non-pivot sites by Haar
unitaries, which keeps the law of `H`, applies Lemma 13.13 to each fixed matrix of rows, and takes the union over the
lists. The paper's distance argument for the coefficients is replaced by Cramer ratios (`M8Corner/Coeff.lean`); only the
invariance of the law of `H` is used, since the transport bound holds for every fixed matrix of rows.

The hypotheses Lemma 13.12 and `M8InterpClaim` are not used directly.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M8Corner

theorem proof : QD.M5Clipping.Stmt → QD.M8Jacobian.Stmt → QD.M8Transport.Stmt → QD.M8InterpClaim.Stmt →
    QD.M8MaxminorClaim.Stmt → QD.M8Corner.Stmt := by
  intro clip _ transport _ maxmin cstar hcs hcs' a b ha hab hb ctr Ctr hctr hCtr
  obtain ⟨cd0, hcd0, H1⟩ := transport cstar hcs hcs' a b ha hab hb ctr Ctr hctr hCtr
  have hmany : 0 < M8.cMany ctr Ctr := lt_min (by norm_num) (by positivity)
  refine ⟨min cd0 (M8.cMany ctr Ctr / 16), lt_min hcd0 (by positivity), ?_⟩
  intro cdens hcd hcdle cloc hcl Cη hCη D hD
  obtain ⟨CD, -, M₀, Θ₀, H2⟩ :=
    H1 cdens hcd (hcdle.trans (min_le_left _ _)) cloc hcl Cη hCη D hD (11 + 2 * Cη) (by linarith)
  obtain ⟨Θ₁, hΘ₁⟩ := eventually_atTop.1 (eventually_largeFacts hctr hCtr hCη CD D)
  refine ⟨max M₀ 1, max Θ₀ Θ₁, ?_⟩
  intro M hM Θ hΘ η hη E hE n Λ hΛcube corner ε hε hsub c hc hdeg Ω mΩ P ℱ W hW S H G Λ' k ncell cell IsCellIdx
    hgood m hm1 hmΘ
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hpΘ : (p : ℝ) < Θ ^ (0.003 : ℝ) := by
    push_cast at hmΘ
    linarith
  have htr := H2 M (le_trans (le_max_left _ _) hM) Θ (le_trans (le_max_left _ _) hΘ) η hη E hE n Λ hΛcube corner ε hε
    hsub c hc hdeg Ω mΩ P ℱ W hW hgood ((hcdle.trans (min_le_right _ _)).trans_lt (by linarith)) p hpΘ
  have hL : LargeFacts ctr Ctr Cη CD D Θ := hΘ₁ Θ (le_trans (le_max_right _ _) hΘ)
  have hΘ1 := hL.one_le
  have hΘ0 : 0 < Θ := by linarith
  have hM1 : 0 < M := by
    have h : (1 : ℝ) ≤ M := le_trans (le_max_right _ _) hM
    exact_mod_cast lt_of_lt_of_le one_pos h
  obtain ⟨hMΘ, hηlow, -⟩ := hη
  have hη0 : 0 < η := lt_of_lt_of_le (Real.exp_pos _) hηlow
  have hηe : η⁻¹ ≤ Real.exp (Cη * Θ) := by
    have h := inv_anti₀ (Real.exp_pos _) hηlow
    rwa [Real.exp_neg, inv_inv] at h
  obtain ⟨h0, hcard, hlow0⟩ := cube_sizes corner hε hΘ1 hL.side
  set Λ'₀ := M8.cornerSubcube corner ε Θ with hΛ'₀
  have hΛ' : Λ' ⊆ Λ := hsub
  have hΛ₀ : Λ'₀ ⊆ Λ := h0.trans hΛ'
  have hlow : Θ ^ (0.8 : ℝ) ≤ Λ'.card := hlow0.trans (Nat.cast_le.2 (Finset.card_le_card h0))
  set TE := transportSet (Λ := Λ) (M := M) (p := p) η E Θ ctr Ctr CD (11 + 2 * Cη) Λ' Λ'₀ with hTEd
  have hTE : MeasurableSet TE := measurableSet_transportSet _ _ _ _ _ _ _ _ _
  obtain ⟨hcm, hlaw⟩ := map_coords_eq (Λ := Λ) hW
  set δ : ℝ := 3 * Real.exp (-((D + 5) * Θ)) with hδ
  -- the transport bound as a bound for the Gaussian input
  have hgauss : ∀ A, stdGaussianVec (CubeDirection Λ M) {h | (QD.Lib.M6Path.input S h, A) ∈ TE} ≤
      ENNReal.ofReal δ := by
    intro A
    have hm : MeasurableSet {h : CubeDirection Λ M → ℝ | (QD.Lib.M6Path.input S h, A) ∈ TE} :=
      ((QD.Lib.M6Path.continuous_input S).measurable.prodMk measurable_const) hTE
    rw [← hlaw, Measure.map_apply hcm hm]
    exact htr A
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  -- the bad inputs for one list
  set I := Finset.univ.filter fun i : Λ × Fin M => i.1.1 ∈ Λ'₀ with hI
  set bad : (Fin p → Λ × Fin M) → Set (CubeDirection Λ M → ℝ) := fun 𝓔₀ =>
    {h | M8.StartEstimate ctr Ctr Θ E η Λ' (QD.Lib.M6Path.input S h) ∧
      ∀ i : Λ × Fin M, i.1.1 ∈ Λ'₀ → ∃ d : Fin p → ℂ,
        ∑ q, ‖(((Real.sqrt η : ℝ) : ℂ) • matResolvent (QD.Lib.M6Path.input S h)
              ((E : ℂ) + Complex.I * (η : ℂ))) q i -
          ∑ j, (((Real.sqrt η : ℝ) : ℂ) • matResolvent (QD.Lib.M6Path.input S h)
              ((E : ℂ) + Complex.I * (η : ℂ))) q (𝓔₀ j) * d j‖ ^ 2 ≤
            (1 + p) ^ 2 * Real.exp (-(Θ ^ (0.98 : ℝ)))} with hbad
  set lists := (Fintype.piFinset fun _ : Fin p => I).filter Function.Injective with hlists
  have hone : ∀ 𝓔₀ ∈ lists, stdGaussianVec (CubeDirection Λ M) (bad 𝓔₀) ≤ ENNReal.ofReal (2 * δ) := by
    intro 𝓔₀ h𝓔
    obtain ⟨h𝓔I, h𝓔i⟩ := Finset.mem_filter.1 h𝓔
    have h𝓔0 : ∀ i, (𝓔₀ i).1.1 ∈ Λ'₀ := fun i => (Finset.mem_filter.1 (Fintype.mem_piFinset.1 h𝓔I i)).2
    have : IsProbabilityMeasure (stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool)) :=
      isProbabilityMeasure_stdGaussianVec
    obtain ⟨hF, hFle⟩ := prod_transport_le (p := p) c hc0 hdeg (M8.pivotSites 𝓔₀) TE hTE
      (δ := ENNReal.ofReal δ) hgauss
    refine measure_le_two_mul _ _ hF (fun h hh => ?_) hFle
    exact half_le_measure_transport clip hctr hCtr hL hη0 hηe hM1 hMΘ hpΘ.le hΛ' h0 hcard hlow
      (QD.Lib.M6Path.isHermitian_input S h) hh.1 𝓔₀ h𝓔i h𝓔0 hh.2
  -- a bad sample point has a bad list
  have hcover : {ω | M8.StartEstimate ctr Ctr Θ E η Λ' (H ω) ∧
      ¬ ∃ V : Matrix (Λ × Fin M) (Fin (p + 1)) ℂ, orbProjSet M Λ'₀ * V = V ∧ Vᴴ * V = 1 ∧
        Matrix.PosSemidef (Vᴴ * matImPart (G ω) * V - ((Real.exp (-(Θ ^ (0.98 : ℝ))) : ℝ) : ℂ) • 1)} ⊆
      (fun ω => QD.Lib.M6Path.coords (Λ := Λ) W 1 ω) ⁻¹' (⋃ 𝓔₀ ∈ lists, bad 𝓔₀) := by
    rintro ω ⟨hstart, hno⟩
    set h := QD.Lib.M6Path.coords (Λ := Λ) W 1 ω with hh
    have hH : (QD.Lib.M6Path.input S h).IsHermitian := QD.Lib.M6Path.isHermitian_input S h
    obtain ⟨-, hIm⟩ := resolvent_facts hH E hη0
    have hIcard : p + 1 ≤ I.card := by
      rw [hI, card_coords hΛ₀]
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ hM1)
      have h1 : ((p + 1 : ℕ) : ℝ) ≤ Λ'₀.card := by
        push_cast
        have := hL.small
        linarith
      exact_mod_cast h1
    obtain ⟨𝓔₀, h𝓔i, h𝓔I, hres⟩ := exists_pivot_list maxmin
      (((Real.sqrt η : ℝ) : ℂ) • matResolvent (QD.Lib.M6Path.input S h) ((E : ℂ) + Complex.I * (η : ℂ))) I p hIcard
      (t := Real.exp (-(Θ ^ (0.98 : ℝ)))) (Real.exp_pos _).le (by
        rintro ⟨V, hV0, hV1, hV2⟩
        refine hno ⟨V, ?_, hV1, ?_⟩
        · ext q j
          rw [orbProjSet, Matrix.diagonal_mul]
          split_ifs with hq
          · exact one_mul _
          · rw [zero_mul, hV0 q j fun hqI => hq (Finset.mem_filter.1 hqI).2]
        · change (Vᴴ * matImPart (matResolvent (QD.Lib.M6Path.input S h) ((E : ℂ) + Complex.I * (η : ℂ))) * V -
            ((Real.exp (-(Θ ^ (0.98 : ℝ))) : ℝ) : ℂ) • 1).PosSemidef
          rw [hIm]
          exact hV2)
    refine Set.mem_biUnion (x := 𝓔₀) (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 h𝓔I, h𝓔i⟩) ⟨hstart, fun i hi => ?_⟩
    exact hres i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  -- the number of lists
  have hcount : (lists.card : ℝ) ≤ Real.exp Θ := by
    have h1 : lists.card ≤ I.card ^ p := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (I.card : ℝ) ≤ Θ ^ (3.2 : ℝ) := by
      rw [hI, card_coords hΛ₀, Nat.cast_mul]
      have h3 : (Λ'₀.card : ℝ) ≤ Θ ^ (3.15 : ℝ) :=
        (Nat.cast_le.2 (Finset.card_le_card h0)).trans hcard
      refine (mul_le_mul h3 hMΘ (Nat.cast_nonneg _) (Real.rpow_nonneg hΘ0.le _)).trans ?_
      rw [← Real.rpow_add hΘ0]
      exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 p).trans ?_
    rw [Real.rpow_def_of_pos hΘ0, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hlog : 0 ≤ Real.log Θ := Real.log_nonneg hΘ1
    calc (p : ℝ) * (Real.log Θ * 3.2) = 3.2 * Real.log Θ * p := by ring
      _ ≤ 3.2 * Real.log Θ * Θ ^ (0.003 : ℝ) := mul_le_mul_of_nonneg_left hpΘ.le (by positivity)
      _ ≤ Θ := hL.lists
  refine (measure_mono hcover).trans ((Measure.le_map_apply hcm.aemeasurable _).trans ?_)
  rw [hlaw]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hL.tail)
  calc (lists.card : ℝ) * (2 * δ) ≤ Real.exp Θ * (2 * δ) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 6 * Real.exp Θ * Real.exp (-((D + 5) * Θ)) := by
        rw [hδ]
        ring

end QD.M8Corner
