module

public import QD.Statements.M10.M10Strip
public import QD.Statements.M10.BoundaryAsClaim
public import QD.Statements.M10.PCut
public import QD.Proofs.PPositivity.Expect
public import QD.Lib.LengthLarge
public import QD.Lib.BranchRegularity.Margin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Proposition 15.3, Steps 2 and 3: the two moment bounds (1.8) (proof of Proposition 15.3)

`Ω_j(x)` enters as the event of Lemma 15.5, with `D = 30B max{m,2} + 101`. The sum over the last failing level is bounded by the
sum over all failing levels.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

namespace QD.PPositivity

open QD.Lib.DiagonalResolvent

/-- **The moment bounds (1.8)** from the events of Lemma 15.5 at one set of structural parameters and the limits of
`BoundaryAsClaim`. -/
lemma moments_part (hPC : QD.PCut.Stmt) (hSA : UnboundedSpectral.SelfAdjointResolvent.Stmt)
    {cstar a' b' B ν₀ Cs C₀ c₀ C' Cb : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a') (hb : b' < 2)
    (hB : 200 ≤ B) (hν0 : 0 < ν₀) (hν : ν₀ < 1 / 4) (hc₀ : 0 < c₀)
    (hS : ∀ D : ℝ, 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      ∀ (j : ℕ) (x : Site),
        P {ω | ¬ ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
            StripBounds Φ (Set.Icc a' b') B ν₀ Cs (lengthJ M B j) x ∧
              (j = 0 → StripBoundsBase Φ (Set.Icc a' b') B C₀ c₀ C' (lengthJ M B j) x)} ≤
          ENNReal.ofReal (lengthJ M B j ^ (-D)))
    (hBA : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
        ∀ᵐ ω ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
          let G : ℝ → ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ :=
            fun E η u v => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) u v
          (∀ x y : Site, ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ, ContinuousOn Bf (Set.Icc a' b') ∧
            TendstoUniformlyOn (fun η E => G E η x y) Bf (𝓝[>] 0) (Set.Icc a' b')) ∧
          ∀ x : Site, ∀ᶠ j in atTop,
            let J := lengthJ M B j
            StripBounds Φ (Set.Icc a' b') B ν₀ Cb J x ∧
            ∀ E ∈ Set.Icc a' b', ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), ∀ y : Site,
              (∀ η : ℝ, 0 < η → η ≤ etaOf J →
                matOpNorm (G E η y x' - G E (etaOf J) y x') ≤ Cb * J ^ (-(1 / 4 : ℝ)) ∧
                matOpNorm (G E η x' y - G E (etaOf J) x' y) ≤ Cb * J ^ (-(1 / 4 : ℝ))) ∧
              (∀ Bc, IsBoundaryBlock Φ E y x' Bc →
                matOpNorm (Bc - G E (etaOf J) y x') ≤ Cb * J ^ (-(1 / 4 : ℝ))) ∧
              (∀ Br, IsBoundaryBlock Φ E x' y Br →
                matOpNorm (Br - G E (etaOf J) x' y) ≤ Cb * J ^ (-(1 / 4 : ℝ)))) :
    ∃ C'' : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ (M₀ : ℕ) (Cm : ℝ), ∀ M : ℕ, M₀ ≤ M →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
        (∀ᵐ ω ∂P, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure (Φ ω)) →
      ∀ x : Site,
        let F : Ω → ℝ≥0∞ := fun ω =>
          ⨆ E ∈ Set.Icc a' b', ⨆ η ∈ Set.Ioc (0 : ℝ) (Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ)))),
            ENNReal.ofReal (matOpNorm (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x x) +
              matOpNorm (matImPart (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x x))⁻¹)
        (AEMeasurable F P ∧ ∫⁻ ω, F ω ^ m ∂P ≤ ENNReal.ofReal Cm) ∧
        ∀ Bf : Ω → ℝ → Matrix (Fin M) (Fin M) ℂ,
          (∀ᵐ ω ∂P, ∀ E ∈ Set.Icc a' b', IsBoundaryBlock (Φ ω) E x x (Bf ω E)) →
          let F₂ : Ω → ℝ≥0∞ := fun ω =>
            ⨆ E ∈ Set.Icc a' b', ENNReal.ofReal ‖(M : ℂ)⁻¹ * (Bf ω E).trace - mscBoundary E‖
          AEMeasurable F₂ P ∧ ∫⁻ ω, F₂ ω ∂P ≤ ENNReal.ofReal (C'' * (M : ℝ) ^ (-(0.46 : ℝ))) := by
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hB2 : 2 ≤ B := le_trans (by norm_num) hB
  have hPC' := hPC
  obtain ⟨C, c, hC, hc, CD, htailC⟩ := hPC'
  have hK := fun n => denom_moments hC hc n
  choose K hK0 hK using hK
  obtain ⟨K₁, hK₁⟩ : ∃ t : ℝ, t = |C₀| + c₀ / 2 + (c₀ / 2)⁻¹ := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := hK₁ ▸ add_nonneg (add_nonneg (abs_nonneg _) (half_pos hc₀).le) (inv_nonneg.2 (half_pos hc₀).le)
  obtain ⟨Cn, hCn⟩ : ∃ f : ℕ → ℝ, f = fun n => K₁ ^ n + 19 ^ n * (K (2 * n - 1) + 1) := ⟨_, rfl⟩
  have hCn0 : ∀ n, 0 ≤ Cn n := fun n => by
    rw [hCn]
    exact add_nonneg (pow_nonneg hK₁0 _) (mul_nonneg (by positivity) (by linarith only [hK0 (2 * n - 1)]))
  refine ⟨max C' 0 + 2, fun m hm => ?_⟩
  obtain ⟨mm, hmm⟩ : ∃ t : ℕ, t = max m 2 := ⟨_, rfl⟩
  have hmm2 : (2 : ℝ) ≤ mm := by exact_mod_cast hmm ▸ le_max_right m 2
  obtain ⟨D, hD⟩ : ∃ t : ℝ, t = 30 * B * mm + 101 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have hD2 : 2 ≤ D := by
    have h : 0 ≤ 30 * B * (mm : ℝ) := by positivity
    linarith only [hD, h]
  obtain ⟨MS, hS⟩ := hS D hD0
  obtain ⟨MB, hBA⟩ := hBA
  have hev := ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (eventually_momentSize hν hc₀ Cs)).and
    (eventually_base_small B (2 * max Cs 0 + (4 * Cn 2 + 6)))).and (eventually_ge_atTop (max (max MS MB) 1))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, Cn m, fun M hM cf hcf hdeg Ω mΩ P ℱ W hW Φ hΦ x => ?_⟩
  intro F
  obtain ⟨⟨hsize, hbase⟩, hM'⟩ := hM₀ M hM
  have hMS : MS ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM')
  have hMB : MB ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM')
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM'
  have : IsProbabilityMeasure P := hW.1
  obtain ⟨-, h1⟩ := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1
  have h0 : ∀ j, 0 < lengthJ M B j := fun j => one_pos.trans_le (h1 j)
  -- the bad events
  set S : ℕ → Set Ω := fun j => toMeasurable P {ω | ¬ ∀ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
    IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Ψ →
      StripBounds Ψ (Set.Icc a' b') B ν₀ Cs (lengthJ M B j) x ∧
        (j = 0 → StripBoundsBase Ψ (Set.Icc a' b') B C₀ c₀ C' (lengthJ M B j) x)} with hSdef
  have hSm : ∀ j, MeasurableSet (S j) := fun j => measurableSet_toMeasurable _ _
  have hSP : ∀ j, P (S j) ≤ ENNReal.ofReal (lengthJ M B j ^ (-D)) := fun j =>
    (measure_toMeasurable _).trans_le (hS M hMS cf hcf hdeg Ω mΩ P ℱ W hW j x)
  have hgood : ∀ ω j, ω ∉ S j → ∀ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
      IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Ψ →
        StripBounds Ψ (Set.Icc a' b') B ν₀ Cs (lengthJ M B j) x ∧
          (j = 0 → StripBoundsBase Ψ (Set.Icc a' b') B C₀ c₀ C' (lengthJ M B j) x) := by
    intro ω j hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hJq : lengthJ M B 0 ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := (hsize 0).1
  have hJ1q : lengthJ M B 0 ^ (-(1 : ℝ)) ≤ lengthJ M B 0 ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (h1 0) (by norm_num)
  have hlev := QD.Lib.BoundaryLevels.tail_levels (M := M) hB2 zero_le_one 0 (hJ1q.trans hJq)
  simp only [zero_add] at hlev
  have hJinv0 : ∀ j, 0 ≤ lengthJ M B j ^ (-(1 : ℝ)) := fun j => Real.rpow_nonneg (h0 j).le _
  have hsum : ∑' j, ENNReal.ofReal (lengthJ M B j ^ (-(1 : ℝ))) ≤
      ENNReal.ofReal (2 * lengthJ M B 0 ^ (-(1 : ℝ))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hJinv0 hlev.1]
    exact ENNReal.ofReal_le_ofReal hlev.2
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∉ S j := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
      (ENNReal.tsum_le_tsum fun j => (hSP j).trans (ENNReal.ofReal_le_ofReal ?_)))
    exact Real.rpow_le_rpow_of_exponent_le (h1 j) (by linarith only [hD2])
  -- the denominator
  set H : Ω → Mat M := fun ω => latticeBM cf W 1 ω with hH
  have hHs : ∀ ω, ∀ a b : Site × Fin M, a.1 ∉ QD.Lib.LatticeSupport.starSites b.1 → H ω a b = 0 :=
    fun ω a b h => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites cf W 1 ω h
  have hbm : ∀ y : Site, Measurable fun ω => ‖blockOf (H ω) y x‖ := fun y => measurable_norm_blockOf hW cf y x
  have hQm : Measurable fun ω => denom (H ω) x := by
    have h : Measurable fun ω => 1 + ∑ y ∈ QD.Lib.LatticeSupport.starSites x, ‖blockOf (H ω) y x‖ ^ 2 :=
      measurable_const.add (Finset.measurable_sum _ fun y _ => (hbm y).pow_const 2)
    exact h
  have hQ : ∀ n, ∫⁻ ω, ENNReal.ofReal (denom (H ω) x ^ (n + 1)) ∂P ≤ ENNReal.ofReal (K n) := by
    intro n
    refine hK n M hM1 Ω mΩ P H x hbm fun y u hu => ?_
    exact (htailC cstar hc0 hc1 cf hcf hdeg M hM1 Ω mΩ P ℱ W hW).1 y x u hu
  -- measurability of `F`
  set η0 : ℝ := Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ))) with hη0
  have hη0J : η0 = etaOf (lengthJ M B 0) := by
    change _ = Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-12 : ℝ)
    rw [← Real.exp_mul, hη0, show Numbers.lengthExp = (0.9 : ℝ) from by unfold Numbers.lengthExp; rfl]
    ring_nf
  have hη01 : η0 ≤ 1 := hη0J ▸ Real.rpow_le_one_of_one_le_of_nonpos (h1 0) (by norm_num)
  have hE2 : ∀ E ∈ Set.Icc a' b', |E| ≤ 2 := fun E hE =>
    abs_le.2 ⟨by linarith only [ha, hE.1], by linarith only [hb, hE.2]⟩
  have hFm : AEMeasurable F P := by
    obtain ⟨t, htc, hts, htd⟩ := TopologicalSpace.exists_countable_dense_subset
      (Set.Icc a' b' ×ˢ Set.Ioc (0 : ℝ) η0)
    set g : Ω → ℝ × ℝ → ℝ≥0∞ := fun ω p =>
      ENNReal.ofReal (matOpNorm (latticeResolventBlock (Φ ω) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x) +
        matOpNorm (matImPart (latticeResolventBlock (Φ ω) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) x x))⁻¹) with hg
    have hgm : ∀ p ∈ t, AEMeasurable (fun ω => g ω p) P := by
      intro p hp
      obtain ⟨-, hp2⟩ := hts hp
      have hblk := aemeasurable_block (E := p.1) hPC hc0 hc1 hcf hdeg hM1 hW Φ hΦ x hp2.1 (hp2.2.trans hη01)
      have hof : Measurable fun f : Fin M → Fin M → ℂ => (Matrix.of f : Matrix (Fin M) (Fin M) ℂ) :=
        Matrix.measurable_iff.2 fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
      have hIm : Measurable fun f : Fin M → Fin M → ℂ => matImPart (Matrix.of f : Matrix (Fin M) (Fin M) ℂ) := by
        refine Matrix.measurable_iff.2 fun i j => ?_
        simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        fun_prop
      have hh : Measurable fun f : Fin M → Fin M → ℂ => ENNReal.ofReal (‖(Matrix.of f : Matrix (Fin M) (Fin M) ℂ)‖ +
          ‖(matImPart (Matrix.of f : Matrix (Fin M) (Fin M) ℂ))⁻¹‖) :=
        ((measurable_matrix_norm.comp hof).add
          (measurable_matrix_norm.comp (QD.Lib.MeasurableFrame.measurable_inv hIm))).ennreal_ofReal
      exact hh.comp_aemeasurable hblk
    refine (AEMeasurable.biSup t htc hgm).congr ?_
    filter_upwards [hΦ] with ω hω
    have hcont : ContinuousOn (g ω) (Set.Icc a' b' ×ˢ Set.Ioc (0 : ℝ) η0) := by
      refine continuousOn_size hSA hω x (fun p hp => hp.2.1) fun p hp => ?_
      set z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I with hz
      have hzim : z.im = p.2 := by simp [hz]
      have hz3 : ‖z‖ ≤ 3 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hp.2.1]
        linarith only [hE2 p.1 hp.1, hp.2.2.trans hη01]
      refine posDef_of_sub ?_ (posSemidef_block_lower hSA (H ω) (hHs ω) hω x (hzim ▸ hp.2.1) hz3)
      exact div_pos (hzim ▸ hp.2.1) (mul_pos (by norm_num) (one_pos.trans_le (one_le_denom (H ω) x)))
    change (⨆ p ∈ t, g ω p) = ⨆ E ∈ Set.Icc a' b', ⨆ η ∈ Set.Ioc (0 : ℝ) η0, g ω (E, η)
    rw [← biSup_eq_of_dense hcont hts htd, biSup_prod]
  -- the pointwise bounds
  have hdich : ∀ᵐ ω ∂P, (∀ j, ω ∉ S j) ∧ F ω ≤ ENNReal.ofReal K₁ ∨
      ∃ j, ω ∈ S j ∧ F ω ≤ ENNReal.ofReal (19 * lengthJ M B (j + 1) ^ (12 : ℝ) * denom (H ω) x) := by
    filter_upwards [hΦ, hBC] with ω hω hev
    by_cases hall : ∀ j, ω ∉ S j
    · refine Or.inl ⟨hall, iSup₂_le fun E hE => iSup₂_le fun η hη => ENNReal.ofReal_le_ofReal ?_⟩
      have h := (good_bounds hB2 hc₀ hsize (fun k => (hgood ω k (hall k) (Φ ω) hω).1)
        ((hgood ω 0 (hall 0) (Φ ω) hω).2 rfl) hE).1 η hη.1 (hη0J ▸ hη.2)
      exact hK₁ ▸ h
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    classical
    set s := (Finset.range N).filter fun j => ω ∈ S j with hs
    have hsne : s.Nonempty := by
      obtain ⟨j, hj⟩ := not_forall.1 hall
      rw [not_not] at hj
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hj⟩⟩
      by_contra h
      exact hN j (not_lt.1 h) hj
    set j := s.max' hsne with hj
    have hjS : ω ∈ S j := (Finset.mem_filter.1 (s.max'_mem hsne)).2
    have hafter : ∀ k, j + 1 ≤ k → ω ∉ S k := by
      intro k hk hkS
      by_cases h : k < N
      · have h' := s.le_max' k (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, hkS⟩)
        omega
      · exact hN k (not_lt.1 h) hkS
    refine ⟨j, hjS, iSup₂_le fun E hE => iSup₂_le fun η hη => ENNReal.ofReal_le_ofReal ?_⟩
    exact bad_bounds hSA (H ω) (hHs ω) hω hB2 hν0 (hν.le.trans (by norm_num)) hsize
      (fun k hk => (hgood ω k (hafter k hk) (Φ ω) hω).1) hE (hE2 E hE) hη.1 (hη0J ▸ hη.2)
  -- the moments of `F`
  have hmom : ∀ n : ℕ, 1 ≤ n → n ≤ mm → ∫⁻ ω, F ω ^ n ∂P ≤ ENNReal.ofReal (Cn n) := by
    intro n hn1 hn
    set Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (denom (H ω) x) ^ n with hY
    have hYm : Measurable Y := hQm.ennreal_ofReal.pow_const _
    have hQ0 : ∀ ω, 0 ≤ denom (H ω) x := fun ω => zero_le_one.trans (one_le_denom (H ω) x)
    have hY2 : ∫⁻ ω, Y ω ^ 2 ∂P ≤ ENNReal.ofReal (K (2 * n - 1)) := by
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hQ (2 * n - 1))
      rw [hY]
      dsimp only
      rw [← pow_mul, ← ENNReal.ofReal_pow (hQ0 ω), show n * 2 = 2 * n - 1 + 1 by omega]
    set A : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (19 * lengthJ M B (j + 1) ^ (12 : ℝ)) ^ n with hA
    have hpt : ∀ᵐ ω ∂P, F ω ^ n ≤ ENNReal.ofReal K₁ ^ n + ∑' j, A j * (S j).indicator Y ω := by
      filter_upwards [hdich] with ω h
      rcases h with ⟨-, h⟩ | ⟨j, hjS, h⟩
      · exact le_add_right (pow_le_pow_left' h n)
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
      rw [Set.indicator_of_mem hjS, hA, hY]
      dsimp only
      rw [← mul_pow, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (h0 _).le _))]
      exact pow_le_pow_left' h n
    have hterm : ∀ j, ∫⁻ ω, A j * (S j).indicator Y ω ∂P ≤
        ENNReal.ofReal (19 ^ n * (K (2 * n - 1) + 1)) * ENNReal.ofReal (lengthJ M B j ^ (-(1 : ℝ))) := by
      intro j
      set t : ℝ := lengthJ M B j ^ (-(D / 2)) with ht
      have ht0 : 0 < t := Real.rpow_pos_of_pos (h0 j) _
      have ht2 : t ^ 2 = lengthJ M B j ^ (-D) := by
        rw [ht, ← Real.rpow_mul_natCast (h0 j).le]
        push_cast
        ring_nf
      have h := lintegral_indicator_le_of_sq (hSm j) Y hYm.aemeasurable ht0 (hK0 _) hY2 (ht2 ▸ hSP j)
      have hAj : A j = ENNReal.ofReal (19 ^ n * lengthJ M B j ^ (B * 12 * n)) := by
        have e : lengthJ M B (j + 1) = lengthJ M B j ^ B := rfl
        rw [hA]
        dsimp only
        rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num) (Real.rpow_nonneg (h0 _).le _)), mul_pow, e,
          ← Real.rpow_mul (h0 j).le, ← Real.rpow_mul_natCast (h0 j).le]
      rw [lintegral_const_mul _ (hYm.indicator (hSm j)), hAj]
      refine (mul_le_mul' le_rfl h).trans ?_
      have hK1 : 0 ≤ K (2 * n - 1) + 1 := by linarith only [hK0 (2 * n - 1)]
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg (h0 j).le _)),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hK1)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : lengthJ M B j ^ (B * 12 * n) * t ≤ lengthJ M B j ^ (-(1 : ℝ)) := by
        rw [ht, ← Real.rpow_add (h0 j)]
        refine Real.rpow_le_rpow_of_exponent_le (h1 j) ?_
        have hnm : (n : ℝ) ≤ mm := by exact_mod_cast hn
        have h2 := mul_le_mul_of_nonneg_left hnm (show 0 ≤ 12 * B by positivity)
        have h3 : 0 ≤ B * (mm : ℝ) := by positivity
        linarith only [h2, h3, hD]
      have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (show (0 : ℝ) ≤ 19 ^ n by positivity) hK1)
      refine le_trans (le_of_eq ?_) h2
      ring
    refine (lintegral_mono_ae hpt).trans ?_
    have hmeas : ∀ j, Measurable fun ω => A j * (S j).indicator Y ω := fun j =>
      (hYm.indicator (hSm j)).const_mul _
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun j => (hmeas j).aemeasurable]
    have hJ0 : 2 * lengthJ M B 0 ^ (-(1 : ℝ)) ≤ 1 := by linarith only [hJ1q, hJq]
    refine (add_le_add le_rfl ((ENNReal.tsum_le_tsum hterm).trans (ENNReal.tsum_mul_left.trans_le
      (mul_le_mul' le_rfl (hsum.trans (ENNReal.ofReal_le_ofReal hJ0)))))).trans_eq ?_
    have hK1 : 0 ≤ 19 ^ n * (K (2 * n - 1) + 1) := mul_nonneg (by positivity) (by linarith only [hK0 (2 * n - 1)])
    rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_pow hK₁0, ← ENNReal.ofReal_add (pow_nonneg hK₁0 _) hK1, hCn]
  refine ⟨⟨hFm, hmom m hm (hmm ▸ le_max_left _ _)⟩, fun Bf hBf => ?_⟩
  intro F₂
  have hBAω := hBA M hMB cf hcf hdeg Ω mΩ P ℱ W hW
  have hmsc : Continuous mscBoundary := by
    unfold mscBoundary
    fun_prop
  -- measurability of `F₂`
  have hF₂m : AEMeasurable F₂ P := by
    obtain ⟨t, htc, hts, htd⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Icc a' b')
    set g : Ω → ℝ → ℝ≥0∞ := fun ω E => ENNReal.ofReal ‖(M : ℂ)⁻¹ * (Bf ω E).trace - mscBoundary E‖ with hg
    have hgm : ∀ E ∈ t, AEMeasurable (fun ω => g ω E) P := by
      intro E hE
      set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hη
      have hη0' : ∀ n, 0 < η n := fun n => Nat.one_div_pos_of_nat
      have hη1 : ∀ n, η n ≤ 1 := fun n => by
        rw [hη]
        exact (div_le_one (Nat.cast_add_one_pos n)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
      have hηt : Tendsto η atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hη0'⟩
      have hB' : AEMeasurable (fun ω (o o' : Fin M) => Bf ω E o o') P := by
        refine AEMeasurable.of_eval fun o => AEMeasurable.of_eval fun o' => ?_
        refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ω =>
          latticeResolventBlock (Φ ω) ((E : ℂ) + (η n : ℂ) * Complex.I) x x o o') (fun n => ?_) ?_
        · have h := aemeasurable_block (E := E) hPC hc0 hc1 hcf hdeg hM1 hW Φ hΦ x (hη0' n) (hη1 n)
          exact ((measurable_pi_apply o').comp (measurable_pi_apply o)).comp_aemeasurable h
        · filter_upwards [hBf] with ω hω
          have h : Tendsto (fun n => latticeResolventBlock (Φ ω) ((E : ℂ) + (η n : ℂ) * Complex.I) x x) atTop
              (𝓝 (Bf ω E)) := (hω E (hts hE)).comp hηt
          exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h o) o'
      have hh : Measurable fun f : Fin M → Fin M → ℂ =>
          ENNReal.ofReal ‖(M : ℂ)⁻¹ * (Matrix.of f : Matrix (Fin M) (Fin M) ℂ).trace - mscBoundary E‖ := by
        refine (Measurable.norm ?_).ennreal_ofReal
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
        fun_prop
      exact hh.comp_aemeasurable hB'
    refine (AEMeasurable.biSup t htc hgm).congr ?_
    filter_upwards [hBf, hBAω, hΦ] with ω hω hBAω hΦω
    obtain ⟨Bc, hBc, hU⟩ := (hBAω (Φ ω) hΦω).1 x x
    have hcont : ContinuousOn (Bf ω) (Set.Icc a' b') :=
      hBc.congr fun E hE => tendsto_nhds_unique (hω E hE) (hU.tendsto_at hE)
    have htr : Continuous fun A : Matrix (Fin M) (Fin M) ℂ => (M : ℂ)⁻¹ * A.trace :=
      continuous_const.mul continuous_id.matrix_trace
    have hgc : ContinuousOn (g ω) (Set.Icc a' b') :=
      ENNReal.continuous_ofReal.comp_continuousOn ((htr.comp_continuousOn hcont).sub hmsc.continuousOn).norm
    exact (biSup_eq_of_dense hgc hts htd).symm
  refine ⟨hF₂m, ?_⟩
  -- the pointwise bounds of `F₂`
  set X : ℝ := (M : ℝ) ^ (-(0.46 : ℝ)) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hC2 := hCn0 2
  have hJ40 : 0 ≤ lengthJ M B 0 ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (h0 0).le _
  have he0 : 2 * max Cs 0 * lengthJ M B 0 ^ (-(1 / 4 : ℝ)) ≤ X :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith only [hC2])) hJ40) hbase
  have hfail : (4 * Cn 2 + 6) * lengthJ M B 0 ^ (-(1 / 4 : ℝ)) ≤ X :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg zero_le_two (le_max_right _ _))) hJ40) hbase
  have hpt : ∀ᵐ ω ∂P, F₂ ω ≤ ENNReal.ofReal ((max C' 0 + 1) * X) +
      ∑' j, (S j).indicator (fun ω => F ω + 1) ω := by
    filter_upwards [hBf, hΦ] with ω hω hΦω
    by_cases hall : ∀ j, ω ∉ S j
    · refine le_add_right (iSup₂_le fun E hE => ENNReal.ofReal_le_ofReal ?_)
      have h := (good_bounds hB2 hc₀ hsize (fun k => (hgood ω k (hall k) (Φ ω) hΦω).1)
        ((hgood ω 0 (hall 0) (Φ ω) hΦω).2 rfl) hE).2 (Bf ω E) (hω E hE)
      rw [← hX] at h
      refine h.trans ?_
      have h' := mul_le_mul_of_nonneg_right (le_max_left C' 0) hX0
      linarith only [h', he0]
    obtain ⟨j, hj⟩ := not_forall.1 hall
    rw [not_not] at hj
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
    rw [Set.indicator_of_mem hj]
    refine iSup₂_le fun E hE => ?_
    have hBF : ENNReal.ofReal ‖Bf ω E‖ ≤ F ω := by
      have h : Tendsto (fun η : ℝ => ENNReal.ofReal ‖latticeResolventBlock (Φ ω)
          ((E : ℂ) + (η : ℂ) * Complex.I) x x‖) (𝓝[>] 0) (𝓝 (ENNReal.ofReal ‖Bf ω E‖)) :=
        ENNReal.tendsto_ofReal (Filter.Tendsto.norm (hω E hE))
      have hη : 0 < η0 := Real.exp_pos _
      refine le_of_tendsto h ?_
      filter_upwards [Ioc_mem_nhdsGT hη] with η hη
      refine le_trans ?_ (le_iSup₂ (α := ℝ≥0∞) E hE)
      refine le_trans ?_ (le_iSup₂ (α := ℝ≥0∞) η hη)
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))
    have hmsc1 : ‖mscBoundary E‖ = 1 := by
      refine QD.Lib.BranchRegularity.norm_mscBoundary ?_
      have h := abs_le.1 (hE2 E hE)
      nlinarith only [h.1, h.2]
    have htr := QD.Lib.TraceNorm.norm_inv_card_mul_trace_le (Bf ω E)
    rw [Fintype.card_fin] at htr
    have h : ‖(M : ℂ)⁻¹ * (Bf ω E).trace - mscBoundary E‖ ≤ ‖Bf ω E‖ + 1 :=
      (norm_sub_le _ _).trans (add_le_add htr hmsc1.le)
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) zero_le_one, ENNReal.ofReal_one]
    exact add_le_add hBF le_rfl
  have hF1 : AEMeasurable (fun ω => F ω + 1) P := hFm.add_const 1
  have hF2 : ∫⁻ ω, (F ω + 1) ^ 2 ∂P ≤ ENNReal.ofReal (2 * Cn 2 + 2) := by
    refine (lintegral_mono fun ω => add_one_sq_le (F ω)).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ (hFm.pow_const 2), lintegral_const,
      measure_univ, mul_one, ENNReal.ofReal_add (mul_nonneg zero_le_two hC2) zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_mul' le_rfl (hmom 2 one_le_two (hmm ▸ le_max_right _ _))) le_rfl
  have hterm : ∀ j, ∫⁻ ω, (S j).indicator (fun ω => F ω + 1) ω ∂P ≤
      ENNReal.ofReal (2 * Cn 2 + 3) * ENNReal.ofReal (lengthJ M B j ^ (-(1 : ℝ))) := by
    intro j
    set t : ℝ := lengthJ M B j ^ (-(D / 2)) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos (h0 j) _
    have ht2 : t ^ 2 = lengthJ M B j ^ (-D) := by
      rw [ht, ← Real.rpow_mul_natCast (h0 j).le]
      push_cast
      ring_nf
    have h := lintegral_indicator_le_of_sq (hSm j) _ hF1 ht0
      (show 0 ≤ 2 * Cn 2 + 2 by linarith only [hC2]) hF2 (ht2 ▸ hSP j)
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul (by linarith only [hC2])]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht1 : t ≤ lengthJ M B j ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (h1 j) (by linarith only [hD2])
    have h2 := mul_le_mul_of_nonneg_right ht1 (show 0 ≤ 2 * Cn 2 + 3 by linarith only [hC2])
    linarith only [h2]
  refine (lintegral_mono_ae hpt).trans ?_
  have hmeas : ∀ j, AEMeasurable (fun ω => (S j).indicator (fun ω => F ω + 1) ω) P := fun j =>
    hF1.indicator (hSm j)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_tsum hmeas]
  refine (add_le_add le_rfl ((ENNReal.tsum_le_tsum hterm).trans (ENNReal.tsum_mul_left.trans_le
    (mul_le_mul' le_rfl hsum)))).trans ?_
  have hlast : (2 * Cn 2 + 3) * (2 * lengthJ M B 0 ^ (-(1 : ℝ))) ≤ X := by
    have h := mul_le_mul_of_nonneg_left hJ1q (show 0 ≤ 4 * Cn 2 + 6 by linarith only [hC2])
    refine le_trans (le_of_eq ?_) (h.trans hfail)
    ring
  rw [← ENNReal.ofReal_mul (by linarith only [hC2]), ← ENNReal.ofReal_add
    (mul_nonneg (add_nonneg (le_max_right _ _) zero_le_one) hX0)
    (mul_nonneg (by linarith only [hC2]) (mul_nonneg zero_le_two (hJinv0 0)))]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith only [hlast]

end QD.PPositivity
