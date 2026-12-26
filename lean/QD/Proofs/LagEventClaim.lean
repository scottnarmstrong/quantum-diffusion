module

public import QD.Statements.M13.LagEventClaim
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.PCut
public import QD.Statements.Exist.ExistLag
public import QD.Statements.Exist.ExistLevel
public import QD.Proofs.LagEventClaim.GoodSet
public import QD.Lib.GoodAe
public import QD.Lib.BoundaryLevels
public import QD.Lib.SampleSum
public import QD.Lib.ResponseWeight

/-!
# Proof of claim `LagEventClaim` (the lag event (18.21) and (18.20)), §18.5

Proposition 15.2 is used with the outer interval `[(a₀-2)/2, (b₀+2)/2]` and the inner interval `[a₀, b₀]`, so its thresholds do not
depend on `[a, b]`; at the lag confidence `D_1` and about each source, at the level `j - j₀` and all the later ones (the sum of the
failure probabilities is at most twice the first). On that event and almost surely in the Brownian realization the matrix lies in
a Borel set on which (18.21) holds (`LagEventClaim/GoodSet.lean`): the first estimate is (15.3) at `L`, the second is
positivity on two sites. The Borel set is then integrated against the conditional law (H).
-/

@[expose] public section

open MeasureTheory UnboundedSpectral Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

namespace QD.LagEventClaim

/-- `J_{k+n} = J_k^{B^n}`. -/
lemma lengthJ_add (M : ℕ) (B : ℝ) (k n : ℕ) : lengthJ M B (k + n) = lengthJ M B k ^ (B ^ n) := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, QD.Lib.BulkInterval.lengthJ_eq_exp, ← Real.exp_mul, pow_add, mul_assoc]

/-- **(18.20)** (§18.5), for `L ≥ 1`, `J = L^{B^{j₀}}` and `r ≥ J^{200}`. -/
lemma lag_powers {B σ β ν₀ ν₁ ν₂ L r : ℝ} {l j₀ : ℕ} (hB : 2 ≤ B) (hβ : BetaChoice B σ β) (hσ : M17Powers ν₁ ν₂ σ)
    (hν : ν₀ ≤ 1) (hj : lagCond B β l j₀) (hL : 1 ≤ L) (hr : (L ^ (B ^ j₀)) ^ (200 : ℝ) ≤ r) :
    L ^ ν₀ ≤ (L ^ (B ^ j₀)) ^ (σ / 10 ^ 5) ∧ L ^ ν₀ ≤ (L ^ (B ^ j₀)) ^ (ν₂ / 20) ∧
      shellConst L ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ (L ^ (B ^ j₀)) ^ (β / (5 * 10 ^ 6)) ∧
      (L ^ (B ^ j₀)) ^ (β / (5 * 10 ^ 6)) ≤ r ^ (β / 10 ^ 9) := by
  obtain ⟨hβ0, -, hβσ⟩ := hβ
  obtain ⟨hσ0, -, -, hmin⟩ := hσ
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  set N : ℝ := B ^ j₀ with hN
  have hN0 : 0 < N := pow_pos (by linarith only [hB]) _
  set q : ℝ := 3 * ((l : ℝ) + 2) ^ 3 with hq
  have hq0 : 0 ≤ q := by positivity
  have hNβ : 10 ^ 5 * (1 + q) < β * N := by
    have h := hj
    unfold lagCond at h
    rw [Real.rpow_neg (by linarith only [hB]), Real.rpow_natCast, ← hN, ← hq, inv_mul_lt_iff₀ hN0] at h
    linarith only [h]
  have hNβ1 : 10 ^ 5 ≤ β * N := by linarith only [hNβ, hq0]
  have hNσ : 10 ^ 5 ≤ N * σ := by
    have h1 : N * (8000 * B * β) ≤ N * σ := mul_le_mul_of_nonneg_left hβσ hN0.le
    have h2 : β * N ≤ N * (8000 * B * β) := by
      have h3 : 0 ≤ (β * N) * (8000 * B - 1) := mul_nonneg (mul_nonneg hβ0.le hN0.le) (by linarith only [hB])
      linarith only [h3]
    linarith only [h1, h2, hNβ1]
  have hν₂ : 2020 * σ ≤ ν₂ := by
    have h := hmin.trans (min_le_right _ _)
    linarith only [h]
  have hpow : ∀ x : ℝ, (L ^ N) ^ x = L ^ (N * x) := fun x => (Real.rpow_mul hL0 N x).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hν, hNσ])
  · rw [hpow]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    have h := mul_le_mul_of_nonneg_left hν₂ hN0.le
    linarith only [hν, hNσ, h]
  · rw [hpow, shellConst, ← Real.rpow_mul hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    linarith only [hNβ, hq0]
  · have e : (L ^ N) ^ (β / (5 * 10 ^ 6)) = ((L ^ N) ^ (200 : ℝ)) ^ (β / 10 ^ 9) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg hL0 _)]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg hL0 _) _) hr (div_nonneg hβ0.le (by norm_num))

/-- The lengths tend to infinity along the levels. -/
lemma tendsto_lengthJ {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 1 < B) (k : ℕ) :
    Tendsto (fun i => lengthJ M B (k + i)) atTop atTop := by
  simp only [QD.Lib.BulkInterval.lengthJ_eq_exp]
  refine Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (Real.rpow_pos_of_pos (by exact_mod_cast hM) _) ?_)
  exact (tendsto_pow_atTop_atTop_of_one_lt hB).comp (tendsto_atTop_mono (fun i => Nat.le_add_left i k) tendsto_id)

/-- The data of the Borel set exist: countable dense sets of energies and heights. -/
lemma exists_data (a b : ℝ) (η e : ℕ → ℝ) (hη : ∀ i, 0 < η i) (hη0 : Tendsto η atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (S : Finset Site) (lo hi : ℝ) :
    ∃ d : Data, d.IsValid ∧ d.a = a ∧ d.b = b ∧ d.η = η ∧ d.e = e ∧ d.S = S ∧ d.lo = lo ∧ d.hi = hi := by
  have ht : ∀ i, ∃ t, t ⊆ Set.Icc a b ×ˢ Set.Ioc 0 (η i) ∧ t.Countable ∧ Set.Icc a b ×ˢ Set.Ioc 0 (η i) ⊆ closure t :=
    fun i => (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset
  choose t ht1 ht2 ht3 using ht
  obtain ⟨D, hD1, hD2, hD3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (Set.Icc a b)).exists_countable_dense_subset
  exact ⟨⟨a, b, η, e, t, D, S, lo, hi⟩, ⟨hη, hη0, he, ht2, ht1, ht3, hD2, hD1, hD3⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The failure probability under the conditional law** (H): the sum over the sources and the levels. -/
lemma hamLaw_compl_le {M : ℕ} (hPC : QD.PCut.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {c : Cond}
    (h1 : ∀ x j, cstar ≤ c x j) (h2 : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {d : Data} (hd : d.IsValid) {q : ℕ → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq : Summable q)
    (H : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W → ∀ x ∈ d.S, ∀ i,
        P {ω | ¬ d.Ev x i (latticeBM c W 1 ω)} ≤ ENNReal.ofReal (q i)) :
    hamLaw M c (d.set M)ᶜ ≤ ENNReal.ofReal (d.S.card * ∑' i, q i) := by
  obtain ⟨Ω, mΩ, P, ℱ, W, hW⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily (LatticeDirection M)
  have hWm : Measurable fun ω => fun ι => W ι 1 ω :=
    Measurable.of_eval fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hm : Measurable fun ω => latticeBM c W 1 ω := by
    have e : (fun ω => latticeBM c W 1 ω) = QD.Lib.LatticeNoise.noiseMatrix c ∘ fun ω => fun ι => W ι 1 ω := by
      funext ω
      rfl
    rw [e]
    exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c).comp hWm
  have hg := QD.Lib.GoodAe.ae_good_hamLaw hPC hc0 hc1 h1 h2 hM
  have hmono : hamLaw M c (d.set M)ᶜ ≤
      hamLaw M c ({A : Mat M | QD.Lib.ResolventLimit.Good A} ∩ (d.set M)ᶜ) := by
    refine measure_mono_ae ?_
    filter_upwards [hg] with A hA h using ⟨hA, h⟩
  refine hmono.trans ?_
  rw [QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW c,
    Measure.map_apply (s := {A : Mat M | QD.Lib.ResolventLimit.Good A} ∩ (d.set M)ᶜ) hm
      (QD.Lib.ResolventLimit.measurableSet_good.inter (measurableSet_data hd).compl)]
  have hsub : (fun ω => latticeBM c W 1 ω) ⁻¹' ({A : Mat M | QD.Lib.ResolventLimit.Good A} ∩ (d.set M)ᶜ) ⊆
      ⋃ x ∈ d.S, ⋃ i, {ω | ¬ d.Ev x i (latticeBM c W 1 ω)} := by
    rintro ω ⟨hgood, hnot⟩
    by_contra h
    refine hnot (Data.mem hd hgood fun x hx i => ?_)
    by_contra hE
    exact h (Set.mem_biUnion hx (Set.mem_iUnion.2 ⟨i, hE⟩))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hx : ∀ x ∈ d.S, P (⋃ i, {ω | ¬ d.Ev x i (latticeBM c W 1 ω)}) ≤ ENNReal.ofReal (∑' i, q i) := by
    intro x hx
    rw [ENNReal.ofReal_tsum_of_nonneg hq0 hq]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => H Ω mΩ P ℱ W hW x hx i)
  refine (Finset.sum_le_sum hx).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The sites of norm at most `R`, with their number. -/
lemma exists_sites {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset Site, (∀ x : Site, Site.norm x ≤ R → x ∈ S) ∧ (S.card : ℝ) ≤ (2 * R + 1) ^ 3 := by
  set N : ℤ := ⌈R⌉ with hN
  refine ⟨(Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N).filter fun x => Site.norm x ≤ R, fun x hx => ?_,
    QD.Lib.SampleSum.card_filter_norm_le _ hR⟩
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hx⟩
  have h : |(x i : ℝ)| ≤ (N : ℝ) := (QD.Lib.ResponseWeight.abs_coord_le_norm x i).trans (hx.trans (Int.le_ceil R))
  rw [Finset.mem_Icc]
  exact abs_le.1 (by exact_mod_cast h)

/-- **The count** (§18.5): `Cr³` sources, each failing with probability at most `CL^{-D_1} ≤ Cr^{-6}`. -/
lemma count_le {n r L E Cs CD S : ℝ} (hr : 1 ≤ r) (hL : 0 < L) (hE : r ≤ L ^ E) (hCs : 0 < Cs) (hCD : 0 ≤ CD)
    (hS : S ≤ (2 * (Cs * r) + 1) ^ 3) (hn : n = 6 * E) :
    S * (CD * (2 * L ^ (-n))) ≤ CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (-3 : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h6 : L ^ (-n) ≤ r ^ (-6 : ℝ) := by
    have e : L ^ (-n) = (L ^ E) ^ (-6 : ℝ) := by
      rw [← Real.rpow_mul hL.le, hn]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hr0 hE (by norm_num)
  have hS' : S ≤ (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
    refine hS.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith only [hr]
  have h3 : r ^ (3 : ℝ) * r ^ (-6 : ℝ) = r ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hr0]
    norm_num
  have hY : 0 ≤ CD * (2 * L ^ (-n)) := mul_nonneg hCD (mul_nonneg zero_le_two (Real.rpow_nonneg hL.le _))
  refine (mul_le_mul_of_nonneg_right hS' hY).trans ?_
  have h := mul_le_mul_of_nonneg_left h6 (show 0 ≤ CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) by
    have := Real.rpow_nonneg hr0.le 3
    positivity)
  calc (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) * (CD * (2 * L ^ (-n)))
      = CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) * L ^ (-n) := by ring
    _ ≤ CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) * r ^ (-6 : ℝ) := h
    _ = CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (-3 : ℝ) := by rw [mul_assoc, h3]

/-- **Claim `LagEventClaim`** (§18.5). -/
theorem proof : QD.PBoundary.Stmt → QD.PCut.Stmt → QD.ExistLag.Stmt → QD.ExistLevel.Stmt → QD.LagEventClaim.Stmt := by
  intro hPB hPC hLag hLev μc cstar Rdep hlaw a₀ b₀ h1 h2 h3
  obtain ⟨hμ, hc0, hc1, -, -, -, hell⟩ := hlaw
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, H⟩ := hPB cstar hc0 hc1 ((a₀ - 2) / 2) a₀ b₀ ((b₀ + 2) / 2)
    (by linarith only [h1]) (by linarith only [h1]) h2 (by linarith only [h3]) (by linarith only [h3])
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp k1 k2 k3 k4 hν0 hγ2 Cemp hC hq hqm hm => ?_⟩
  obtain ⟨C, Ccut, ccut, -, -, H'⟩ := H p hp k1 k2 k3 k4 hν0 hγ2 Cemp hC hq hqm hm
  refine ⟨1, 1, one_pos, one_pos, fun ν₁ ν₂ σ β _ hpow hbeta a b ha hab hb Csupp l hCs => ?_⟩
  have hB : 2 ≤ p.B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
    have h : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    linarith only [h, hb3]
  have hB1 : 1 < p.B := one_lt_two.trans_le hB
  have hν₀1 : p.ν₀ ≤ 1 := hp.2.1.trans (by norm_num)
  obtain ⟨j₀, hj₀, hj₀u⟩ := hLag p.B β hB1 hbeta.1 l
  have hD : 0 < D1lag p.B j₀ := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans hB1) _)
  obtain ⟨M₀, CD, Cb, H''⟩ := H' _ hD
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  set K : ℝ := max CD 0 * 2 * (2 * Csupp + 1) ^ 3 with hK
  refine ⟨max (max (lengthJ M p.B 0 ^ (200 : ℝ)) (lengthJ M p.B j₀ ^ (200 * p.B))) (max 1 K),
    fun Ω _ P c' Hm ⟨_, hmap, hH⟩ r hr => ?_⟩
  have hr0 : lengthJ M p.B 0 ^ (200 : ℝ) ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrj : lengthJ M p.B j₀ ^ (200 * p.B) ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr1 : (1 : ℝ) ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrK : K ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  obtain ⟨j₁, hj₁, hj₁u⟩ := hLev M p.B hM1 hB1 r hr0
  have hmono := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1.le
  have hjj : j₀ < j₁ := by
    by_contra h
    have h' : lengthJ M p.B j₁ ^ (200 * p.B) ≤ lengthJ M p.B j₀ ^ (200 * p.B) :=
      Real.rpow_le_rpow (zero_le_one.trans (hmono.2 _)) (hmono.1 (not_lt.1 h))
        (mul_nonneg (by norm_num) (zero_le_one.trans hB1.le))
    exact absurd hj₁.2 (not_lt.2 (h'.trans hrj))
  obtain ⟨k, hk⟩ : ∃ k, k = j₁ - j₀ := ⟨_, rfl⟩
  have hkj : k + j₀ = j₁ := by omega
  set L : ℝ := lengthJ M p.B k with hL
  have hL1 : 1 ≤ L := hmono.2 _
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hJ : lengthJ M p.B j₁ = L ^ (p.B ^ j₀) := by rw [← hkj, lengthJ_add]
  have hhi : (0 : ℝ) < 3 * L ^ p.ν₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hL0 _)
  obtain ⟨S, hS, hScard⟩ := exists_sites (mul_nonneg hCs.le (Nat.cast_nonneg r))
  have hlim := tendsto_lengthJ hM1 hB1 k
  obtain ⟨d, hd, hda, hdb, hdη, hde, hdS, hdlo, hdhi⟩ := exists_data a b (fun i => etaOf (lengthJ M p.B (k + i)))
    (fun i => C * lengthJ M p.B (k + i) ^ (-(1 / 4 : ℝ)))
    (fun i => Real.rpow_pos_of_pos (zero_lt_one.trans_le (hmono.2 _)) _)
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 12)).comp hlim)
    (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlim).const_mul C)
    S (L ^ (-p.ν₀) / 4) (3 * L ^ p.ν₀)
  -- the set of failure lies outside the Borel set
  have hbad : {ω | ¬ (∀ j j₀' : ℕ, IsLevelOf M p.B r j → IsLagIndex p.B β l j₀' →
      let J := lengthJ M p.B j
      let L := lagLength M p.B j j₀'
      j₀' < j ∧
      L ^ p.ν₀ ≤ J ^ (σ / 10 ^ 5) ∧ L ^ p.ν₀ ≤ J ^ (ν₂ / 20) ∧
      shellConst L ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ J ^ (β / (5 * 10 ^ 6)) ∧
      J ^ (β / (5 * 10 ^ 6)) ≤ (r : ℝ) ^ (β / 10 ^ 9) ∧
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (Hm ω)).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (Hm ω)).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
        ∃ Bxx Bxy Byx : Matrix (Fin M) (Fin M) ℂ,
          IsBoundaryBlock Φ E x x Bxx ∧ IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
          let ImXX := (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)
          (ImXX - (((L ^ (-p.ν₀) / 4 : ℝ) : ℂ) • 1)).PosSemidef ∧
          ((((3 * L ^ p.ν₀ : ℝ) : ℂ) • 1) - ImXX).PosSemidef ∧
          matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ 3 * L ^ p.ν₀)} ⊆ Hm ⁻¹' (d.set M)ᶜ := by
    intro ω hω hmem
    refine hω fun j j₀' hj hj₀' => ?_
    obtain rfl := hj₁u j hj
    obtain rfl := hj₀u j₀' hj₀'
    have hlag : lagLength M p.B j j₀' = L := by rw [lagLength, ← hk]
    intro J L'
    have hL' : L' = L := hlag
    have hJ' : J = L ^ (p.B ^ j₀') := hJ
    rw [hL', hJ']
    obtain ⟨p1, p2, p3, p4⟩ := lag_powers hB hbeta hpow hν₀1 hj₀.2.1 hL1 (hJ ▸ hj₁.1)
    refine ⟨hjj, p1, p2, p3, p4, hmem.1.exists_calculus, fun Φ hΦ E hE x y hx hy => ?_⟩
    have h := Data.conclusion hd hmem (hdhi ▸ hhi) hΦ (E := E) (by rwa [hda, hdb]) (x := x) (y := y)
      (hdS ▸ hS x hx) (hdS ▸ hS y hy)
    rw [hdlo, hdhi] at h
    obtain ⟨Bxx, Bxy, Byx, hxx, hxy, hyx, hbd, hoff⟩ := h
    exact ⟨Bxx, Bxy, Byx, hxx, hxy, hyx, hbd.1, hbd.2, hoff⟩
  -- the probability under the conditional law
  set D : ℝ := D1lag p.B j₀ with hDdef
  have hLD : L ^ (-D) ≤ 1 / 2 := by
    have h2 : 2 ≤ L := by
      have h := QD.Lib.BulkInterval.lengthJ_zero_le (M := M) hB1.le k
      have h' : (1 : ℝ) ≤ (M : ℝ) ^ Numbers.lengthExp :=
        Real.one_le_rpow (by exact_mod_cast hM1) (by unfold Numbers.lengthExp; norm_num)
      have h'' := Real.add_one_le_exp ((M : ℝ) ^ Numbers.lengthExp)
      linarith only [h, h', h'']
    have hD1 : 1 ≤ D := by
      have h : (1 : ℝ) ≤ p.B ^ (j₀ + 1) := one_le_pow₀ hB1.le
      rw [hDdef, D1lag]
      linarith only [h]
    calc L ^ (-D) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hD1)
      _ = L⁻¹ := Real.rpow_neg_one L
      _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos h2
  obtain ⟨hsum, htail⟩ := QD.Lib.BoundaryLevels.tail_levels (M := M) hB hD.le k hLD
  set CD' : ℝ := max CD 0 with hCD'
  have hCD0 : 0 ≤ CD' := le_max_right _ _
  have hlawc : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      hamLaw M c (d.set M)ᶜ ≤ ENNReal.ofReal (max (max (lengthJ M p.B 0 ^ (200 : ℝ))
        (lengthJ M p.B j₀ ^ (200 * p.B))) (max 1 K) * (r : ℝ) ^ (-3 : ℝ)) := by
    intro c hc hdeg
    have hq0 : ∀ i, 0 ≤ CD' * lengthJ M p.B (k + i) ^ (-D) := fun i =>
      mul_nonneg hCD0 (Real.rpow_nonneg (zero_le_one.trans (hmono.2 _)) _)
    refine (hamLaw_compl_le hPC hc0 hc1 hc hdeg hM1 hd hq0 (hsum.mul_left CD') ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro Ω' mΩ' P' ℱ W hW x _ i
      refine (measure_mono ?_).trans ((H'' M hM0 c hc hdeg Ω' mΩ' P' ℱ W hW (k + i) x).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_le_one.trans (hmono.2 _)) _))))
      intro ω hω hev
      refine hω fun Φ hΦ => ?_
      obtain ⟨-, hbdry, hfar⟩ := hev.2 Φ hΦ
      have hout : ∀ E ∈ Set.Icc d.a d.b, E ∈ Set.Icc ((a₀ - 2) / 2) ((b₀ + 2) / 2) := by
        intro E hE
        rw [hda, hdb] at hE
        exact ⟨by linarith only [hE.1, ha, h1], by linarith only [hE.2, hb, h3]⟩
      have hin : ∀ E ∈ Set.Icc d.a d.b, E ∈ Set.Icc a₀ b₀ := by
        intro E hE
        rw [hda, hdb] at hE
        exact ⟨ha.le.trans hE.1, hE.2.trans hb.le⟩
      refine ⟨fun E hE y _ q hq => ?_, fun hi E hE => ?_⟩
      · rw [hdη] at hq ⊢
        rw [hde]
        exact ((hbdry E (hout E hE) y).2.2.1 q hq.1 hq.2).2
      · refine ⟨(hbdry E (hout E hE) x).2.1, fun B hBb => ?_⟩
        have h := (hfar E (hin E hE)).2 B hBb
        rw [hi, Nat.add_zero, ← hL] at h
        rw [hdlo, hdhi, show L ^ (-p.ν₀) / 4 = 1 / 4 * L ^ (-p.ν₀) by ring]
        exact h
    · have hE : (r : ℝ) ≤ L ^ (200 * p.B ^ (j₀ + 1)) := by
        refine hj₁.2.le.trans_eq ?_
        rw [hJ, ← Real.rpow_mul hL0.le, pow_succ]
        congr 1
        ring
      have hcount := count_le (n := D) (S := (d.S.card : ℝ)) (CD := CD') hr1 hL0 hE hCs hCD0 (hdS ▸ hScard)
        (by rw [hDdef, D1lag]; ring)
      have hts : ∑' i, CD' * lengthJ M p.B (k + i) ^ (-D) ≤ CD' * (2 * L ^ (-D)) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left htail hCD0
      refine (mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg _)).trans (hcount.trans ?_)
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  refine (measure_mono hbad).trans ?_
  have hmeas : MeasurableSet (d.set M)ᶜ := (measurableSet_data hd).compl
  have h := hH.2.2 Set.univ _ MeasurableSet.univ hmeas
  rw [Set.preimage_univ, Set.univ_inter, Measure.restrict_univ, hmap] at h
  rw [h]
  have : IsProbabilityMeasure μc := hμ
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (max (max (lengthJ M p.B 0 ^ (200 : ℝ))
    (lengthJ M p.B j₀ ^ (200 * p.B))) (max 1 K) * (r : ℝ) ^ (-3 : ℝ))) ?_).trans_eq ?_
  · filter_upwards [hell] with c hc using hlawc c hc.1 hc.2
  · rw [lintegral_const, measure_univ, mul_one]

end QD.LagEventClaim
