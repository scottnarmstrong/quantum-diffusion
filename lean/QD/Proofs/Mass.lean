module

public import QD.Statements.M14.Mass
public import QD.Statements.M14.Shellbounds
public import QD.Statements.M14.Shells
public import QD.Proofs.Mass.Event
public import QD.Lib.GoodGaussian
public import QD.Lib.CubeEntries
public import QD.Lib.LagPowers
public import QD.Lib.LatticeNoise
public import QD.Lib.BoundaryLevels
public import QD.Lib.M9CellsShared

/-!
# Proof of corollary 19.5 (Corollary 19.5, retained mass at all widths) 

Proposition 19.4 at the lagged length `L = J_{j-j₀}` with confidence `D₁ = 1200 B^{j₀+1}` about each centre `|x₀| ≤ C_supp r`, a union
bound, (18.20) for the constant `K = L^{1/50}`, and Proposition 19.3 (b). The field is random while Proposition 19.4 is stated for a
fixed field: the failure sets are null measurable (`QD.Proofs.Mass.Event`), so their probabilities are integrated over the law of `c`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped Matrix ENNReal

namespace QD.Mass

/-- A null measurable set of matrices whose conditional probabilities are at most `ε` for almost every field has probability at
most `ε` under (H). -/
lemma measure_preimage_le_of_conditional {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Cond} {H : Ω → Mat M} (hH : IsConditionalHamiltonian M P c H) {E : Set (Mat M)}
    (hE : NullMeasurableSet E (P.map H)) {ε : ℝ≥0∞} (h : ∀ᵐ cf ∂(P.map c), hamLaw M cf E ≤ ε) : P (H ⁻¹' E) ≤ ε := by
  have : IsProbabilityMeasure (P.map c) := (Measure.isProbabilityMeasure_map_iff hH.1.aemeasurable).2 inferInstance
  obtain ⟨F, hFE, hF, hFae⟩ := hE.exists_measurable_subset_ae_eq
  have h1 : P.map H F = ∫⁻ cf, hamLaw M cf F ∂(P.map c) := by
    have h2 := hH.2.2 Set.univ F MeasurableSet.univ hF
    rwa [Set.preimage_univ, Set.univ_inter, Measure.restrict_univ, ← Measure.map_apply hH.2.1 hF] at h2
  refine (Measure.le_map_apply hH.2.1.aemeasurable E).trans ?_
  rw [← measure_congr hFae, h1]
  refine (lintegral_mono_ae (g := fun _ => ε) (h.mono fun cf hcf => (measure_mono hFE).trans hcf)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The conditional law (H) is a probability measure. -/
lemma isProbabilityMeasure_hamLaw (M : ℕ) (c : Cond) : IsProbabilityMeasure (hamLaw M c) := by
  rw [QD.Lib.LatticeNoise.hamLaw_eq_map_noise]
  exact (Measure.isProbabilityMeasure_map_iff
    (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c).aemeasurable).2 inferInstance

/-- A good matrix is in the setting of Definition 19.1. -/
lemma isShellSetting_of_good {M : ℕ} {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) : IsShellSetting h := by
  refine ⟨fun a b => g.herm b a, fun a b hab => g.star a b fun hmem => ?_, g.essentiallySelfAdjoint⟩
  have h1 : ∀ j : Fin 3, Site.norm1 (coordVec j) = 1 := fun j => by
    unfold Site.norm1
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [coordVec, hi]) fun hj => absurd (Finset.mem_univ _) hj]
    simp [coordVec]
  have h2 : ∀ j : Fin 3, Site.norm1 (-coordVec j) = 1 := fun j => by
    refine Eq.trans ?_ (h1 j)
    unfold Site.norm1
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, abs_neg]
  simp only [QD.Lib.LatticeSupport.starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and] at hmem
  rcases hmem with e | ⟨j, e⟩ | ⟨j, e⟩
  · rw [e, sub_self] at hab
    simp [Site.norm1] at hab
  · rw [← e, add_sub_cancel_left, h1] at hab
    exact absurd hab (lt_irrefl _)
  · rw [← e, sub_sub_cancel_left, h2] at hab
    exact absurd hab (lt_irrefl _)

/-- **The absorption of the constants** (proof of Corollary 19.5): `c K^{-q} X ≤ Z` with `K^q ≤ r^{β/10⁷}` gives
`X ≤ r^{β/10⁶} Z` for
large `r`. -/
lemma absorb {c K q X Z r β : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hX : 0 ≤ X) (hr : 1 ≤ r) (hβ : 0 < β)
    (hKq : K ^ q ≤ r ^ (β / 10 ^ 7)) (hrc : c⁻¹ ^ (β / 10 ^ 6 - β / 10 ^ 7)⁻¹ ≤ r) (h : c * K ^ (-q) * X ≤ Z) :
    X ≤ r ^ (β / 10 ^ 6) * Z := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hKq0 : 0 < K ^ q := Real.rpow_pos_of_pos hK0 _
  set d : ℝ := β / 10 ^ 6 - β / 10 ^ 7 with hd
  have hd0 : 0 < d := by
    rw [hd]
    linarith only [hβ]
  have hcr : c⁻¹ ≤ r ^ d := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.2 hc.le) _) hrc hd0.le
    rwa [Real.rpow_inv_rpow (inv_nonneg.2 hc.le) hd0.ne'] at h1
  have h2 : X ≤ c⁻¹ * K ^ q * Z := by
    rw [Real.rpow_neg hK0.le] at h
    have h3 := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_nonneg.2 hc.le) hKq0.le)
    refine le_trans (le_of_eq ?_) h3
    field_simp
  have hZ : 0 ≤ Z := le_trans (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hK0.le _)) hX) h
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hZ)
  refine (mul_le_mul hcr hKq hKq0.le (Real.rpow_nonneg hr0.le _)).trans_eq ?_
  rw [← Real.rpow_add hr0, hd, sub_add_cancel]

/-- **Corollary 19.5**. -/
theorem proof : QD.Shellbounds.Stmt → QD.Shells.Stmt → QD.Mass.Stmt := by
  intro hSB hSh μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨-, hc0, hc1, -, -, -, hell⟩ := hlaw
  rcases hab₀.lt_or_eq with hlt | heq
  swap
  · refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ _ a b δmax hab hδ _ h1 h2 => ?_⟩⟩
    exact absurd heq (by linarith only [hab, hδ, h1, h2])
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, H⟩ := hSB cstar hc0 hc1 a₀ b₀ ha₀ hlt hb₀
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp k1 k2 k3 k4 hν0 hγ2 Cemp hC hq hqm hm => ?_⟩
  refine ⟨1, 1, one_pos, one_pos,
    fun ν₁ ν₂ σ β _ hpow hbeta a b δmax hab hδmax hδ1 hlo hhi χ hχc hχs hχ0 l Csupp hCs => ?_⟩
  have hB : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp k1).2.2.2.1
  have hB1 : 1 < p.B := one_lt_two.trans_le hB
  have hB0 : 0 < p.B := zero_lt_one.trans hB1
  have hν₀1 : p.ν₀ ≤ 1 := hp.2.1.trans (by norm_num)
  have hβ : 0 < β := hbeta.1
  -- the lag
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, lagCond p.B β l j₀ := by
    have hq0 : (0 : ℝ) < 1 + 3 * ((l : ℝ) + 2) ^ 3 := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos hβ (by norm_num : (0 : ℝ) < 10 ^ 5)) hq0)
      (inv_lt_one_of_one_lt₀ hB1)
    refine ⟨n, ?_⟩
    unfold lagCond
    rwa [Real.rpow_neg hB0.le, Real.rpow_natCast, ← inv_pow, ← lt_div_iff₀ hq0]
  have hD : 0 < D1lag p.B j₀ := mul_pos (by norm_num) (pow_pos hB0 _)
  have hI1 : a₀ < a - δmax := hlo
  have hI2 : a - δmax ≤ b + δmax := by linarith only [hab, hδmax]
  obtain ⟨M₀, CD, H'⟩ := H p hp k1 k2 k3 k4 hν0 hγ2 Cemp hC hq hqm hm l (a - δmax) (b + δmax) hI1 hI2 hhi _ hD
  obtain ⟨cχ, hcχ, hShb⟩ := hSh.2 l χ hχc hχs hχ0
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  set CS : ℝ := max CD 0 * 2 * (2 * Csupp + 1) ^ 3 with hCS
  set Cχ : ℝ := cχ⁻¹ ^ (β / 10 ^ 6 - β / 10 ^ 7)⁻¹ with hCχ
  refine ⟨max (max (lengthJ M p.B (j₀ + 1) ^ (200 : ℝ)) 1) (max CS Cχ), fun Ω _ P c' Hm ⟨hP, hmap, hH⟩ r hr => ?_⟩
  have hrj : lengthJ M p.B (j₀ + 1) ^ (200 : ℝ) ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrS : CS ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrχ : Cχ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  -- the level `j` of `r`, above the lag
  have hmono := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1.le
  have hex : ∃ n : ℕ, (r : ℝ) < lengthJ M p.B n ^ (200 : ℝ) := by
    have ht := QD.Lib.LagPowers.tendsto_lengthJ hM1 hB1 0
    simp only [zero_add] at ht
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (r : ℝ)).exists
    refine ⟨n, hn.trans_le ?_⟩
    calc lengthJ M p.B n = lengthJ M p.B n ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ lengthJ M p.B n ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hmono.2 _) (by norm_num)
  classical
  have hfind : j₀ + 1 < Nat.find hex := by
    refine (Nat.lt_find_iff hex _).2 fun n hn => not_lt.2 ?_
    exact (Real.rpow_le_rpow (zero_le_one.trans (hmono.2 _)) (hmono.1 hn) (by norm_num)).trans hrj
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + j₀ + 1 := ⟨Nat.find hex - j₀ - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hlow : lengthJ M p.B (k + j₀) ^ (200 : ℝ) ≤ r := not_lt.1 (Nat.find_min hex (by omega))
  have hupp : (r : ℝ) < lengthJ M p.B (k + j₀ + 1) ^ (200 : ℝ) := hk ▸ Nat.find_spec hex
  set L : ℝ := lengthJ M p.B k with hL
  have hL1 : 1 ≤ L := hmono.2 _
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hJ : lengthJ M p.B (k + j₀) = L ^ (p.B ^ j₀) := QD.Lib.LagPowers.lengthJ_add M p.B k j₀
  -- (18.20)
  have hK1 : 1 ≤ shellConst L := Real.one_le_rpow hL1 (by norm_num)
  have hKr : shellConst L ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ (r : ℝ) ^ (β / 10 ^ 7) := by
    obtain ⟨-, -, p3, p4⟩ := QD.Lib.LagPowers.lag_powers hB hbeta hpow hν₀1 hj₀ hL1 (hJ ▸ hlow)
    refine (p3.trans p4).trans (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
    linarith only [hβ]
  -- the centres
  obtain ⟨S, hS, hScard⟩ := QD.Lib.LagPowers.exists_sites (mul_nonneg hCs.le (Nat.cast_nonneg r))
  have : IsProbabilityMeasure P := hP
  -- almost surely the matrix is good
  have hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (Hm w) := by
    refine QD.Lib.ResolventLimit.ae_mem_of_mixture hH QD.Lib.ResolventLimit.measurableSet_good ?_
    rw [hmap]
    exact hell.mono fun cf hcf => QD.Lib.GoodGaussian.ae_good_hamLaw_of_walk_le cf fun x y =>
      QD.Lib.CubeEntries.walk_le_one (fun x j => hc0.le.trans (hcf.1 x j)) hcf.2 x y
  -- the failure about one centre
  set E : Site → Set (Mat M) := fun x₀ =>
    {h | QD.Lib.ResolventLimit.Good h} \ shellEvent x₀ l (shellConst L) (a - δmax) (b + δmax) M with hE
  have hfail : ∀ x₀ : Site, P (Hm ⁻¹' E x₀) ≤ ENNReal.ofReal (max CD 0 * (2 * L ^ (-D1lag p.B j₀))) := by
    intro x₀
    refine measure_preimage_le_of_conditional hH
      (QD.Lib.ResolventLimit.measurableSet_good.nullMeasurableSet.diff (nullMeasurableSet_shellEvent _ _ _ _ _ _)) ?_
    rw [hmap]
    refine hell.mono fun cf hcf => ?_
    have := isProbabilityMeasure_hamLaw M cf
    have h := H' M hM0 cf hcf.1 hcf.2 (Mat M) (hamLaw M cf) id this measurable_id Measure.map_id k x₀ hk1
    refine (measure_mono fun h hh => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro ⟨-, ⟨Φ, hΦ⟩, hall⟩
      exact hh.2 ((mem_shellEvent_iff x₀ l _ _ _ hh.1 hΦ).1 (hall Φ hΦ))
    · have h0 : 0 ≤ L ^ (-D1lag p.B j₀) := Real.rpow_nonneg hL0.le _
      exact mul_le_mul (le_max_left _ _) (by linarith only [h0]) h0 (le_max_right _ _)
  -- the union bound
  have hsub : ∀ᵐ w ∂P, w ∈ {w | ¬ (IsShellSetting (Hm w) ∧
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (Hm w)).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (Hm w)).closure Φ →
      ∃ K : ℝ, 1 ≤ K ∧ K ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ (r : ℝ) ^ (β / 10 ^ 7) ∧
      ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
        (∃ Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
          ShellBoundsWith (Hm w) Φ x₀ l K (Set.Icc (a - δmax) (b + δmax)) Y ∧
          ∀ s ∈ Set.Icc (a - δmax) (b + δmax), IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s)) ∧
        ∀ E ∈ Set.Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ δmax → ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
          max (δ ^ (2 * l + 1)) (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff (Hm w) x₀ l E δ ψ k) ^ 2) ≤
            (r : ℝ) ^ (β / 10 ^ 6) * filterMass Φ χ E δ ψ)} → w ∈ ⋃ x₀ ∈ S, Hm ⁻¹' E x₀ := by
    filter_upwards [hgood] with w g hbad
    by_contra hnot
    refine hbad ⟨isShellSetting_of_good g, g.exists_calculus, fun Φ hΦ =>
      ⟨shellConst L, hK1, hKr, fun x₀ hx₀ => ?_⟩⟩
    have hmem : Hm w ∈ shellEvent x₀ l (shellConst L) (a - δmax) (b + δmax) M := by
      by_contra h
      exact hnot (Set.mem_biUnion (hS x₀ hx₀) ⟨g, h⟩)
    obtain ⟨Y, hSBW, hY⟩ := (mem_shellEvent_iff x₀ l _ _ _ g hΦ).2 hmem
    refine ⟨⟨Y, hSBW, hY⟩, fun E' hE' δ hδ hδm ψ hψ => ?_⟩
    have hmass := hShb M (Hm w) Φ (isShellSetting_of_good g) hΦ x₀ E' δ (shellConst L) (a - δmax) (b + δmax) hδ
      (hδm.trans hδ1) hK1 (by linarith only [ha₀, hlo]) (by linarith only [hE'.1, hδm])
      (by linarith only [hE'.2, hδm]) (by linarith only [hb₀, hhi]) ⟨Y, hSBW⟩ ψ hψ
    refine absorb hcχ hK1 (le_max_of_le_left (pow_nonneg hδ.le _)) hr1 hβ hKr hrχ hmass
  refine (measure_mono_ae hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun x₀ _ => hfail x₀).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hE' : (r : ℝ) ≤ L ^ (200 * p.B ^ (j₀ + 1)) := by
    have e : lengthJ M p.B (k + j₀ + 1) ^ (200 : ℝ) = L ^ (200 * p.B ^ (j₀ + 1)) := by
      rw [add_assoc, QD.Lib.LagPowers.lengthJ_add, ← hL, ← Real.rpow_mul hL0.le, mul_comm]
    exact e ▸ hupp.le
  refine (QD.Lib.LagPowers.count_le (n := D1lag p.B j₀) (E := 200 * p.B ^ (j₀ + 1)) hr1 hL0 hE' hCs (le_max_right CD 0)
    hScard (by rw [D1lag]; ring)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (Real.rpow_nonneg hr0.le _)

end QD.Mass
