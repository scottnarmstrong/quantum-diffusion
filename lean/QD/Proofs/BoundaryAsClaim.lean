module

public import QD.Statements.M10.BoundaryAsClaim
public import QD.Statements.M10.M10Strip
public import QD.Statements.M10.PCut
public import QD.Lib.BoundaryLevels
public import QD.Lib.LengthLarge
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Proof of claim `BoundaryAsClaim` (the probability-one event of the boundary values), proof of Proposition 15.2

Borel–Cantelli over the levels `J_j` for the events of Lemma 15.5 with confidence exponent one, and the countable intersection
over the sources. On a path where the bounds hold at every level `k ≥ j` about a source, the successive endpoints `η_{J_k}` give
(15.10) down to zero (`QD.Lib.BoundaryLevels`). The limiting blocks are continuous in `E` as uniform limits of the blocks at
positive height, which are continuous since each quadratic form of the resolvent is a Stieltjes transform. The hypothesis
Proposition 15.1
is not used: every clause is about a given calculus.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal

namespace QD.BoundaryAsClaim

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {a b B ν₀ Cs : ℝ}

/-- The quadratic forms of the resolvent are continuous in the energy at positive height. -/
lemma continuous_form (hΦ : IsBorelCalculus A Φ) {η : ℝ} (hη : 0 < η) (ψ : Hil M) :
    Continuous fun E : ℝ => ⟪ψ, Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ⟫_ℂ := by
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  have : IsFiniteMeasure μ := hμ.1
  have him : ∀ E s : ℝ, η ≤ ‖(s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I)‖ := by
    intro E s
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [abs_of_pos hη]
  have hm : ∀ E : ℝ, Measurable fun s : ℝ => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ := fun E =>
    (Complex.measurable_ofReal.sub_const _).inv
  have hbd : ∀ E s : ℝ, ‖((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹‖ ≤ η⁻¹ := by
    intro E s
    rw [norm_inv]
    exact inv_anti₀ hη (him E s)
  simp only [hint _ (hm _) ⟨_, hbd _⟩]
  refine continuous_of_dominated (bound := fun _ => η⁻¹) (fun E => (hm E).aestronglyMeasurable)
    (fun E => ae_of_all _ (hbd E)) (integrable_const _) (ae_of_all _ fun s => ?_)
  exact (by fun_prop : Continuous fun E : ℝ => (s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I)).inv₀ fun E =>
    norm_pos_iff.1 (hη.trans_le (him E s))

/-- The resolvent blocks are continuous in the energy at positive height (polarization of the quadratic forms). -/
lemma continuous_block (hΦ : IsBorelCalculus A Φ) {η : ℝ} (hη : 0 < η) (x y : Site) :
    Continuous fun E : ℝ => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y := by
  have hform : ∀ ψ : Hil M,
      Continuous fun E : ℝ => ⟪Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ, ψ⟫_ℂ := by
    intro ψ
    refine (continuous_form hΦ hη ψ).star.congr fun E => ?_
    exact inner_conj_symm _ _
  refine continuous_matrix fun o o' => ?_
  change Continuous fun E : ℝ =>
    ⟪basisVec x o, Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) (basisVec y o')⟫_ℂ
  have h : Continuous fun E : ℝ =>
      ⟪Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) (basisVec y o'), basisVec x o⟫_ℂ := by
    have hp := fun E : ℝ => inner_map_polarization
      (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) : Hil M →ₗ[ℂ] Hil M) (basisVec x o) (basisVec y o')
    simp only [ContinuousLinearMap.coe_coe] at hp
    simp only [hp]
    exact ((((hform _).sub (hform _)).add (continuous_const.mul (hform _))).sub
      (continuous_const.mul (hform _))).div_const _
  exact h.star.congr fun E => inner_conj_symm _ _

/-- The bounds of one interval persist when the constant of (15.6) is enlarged. -/
lemma stripBounds_mono {I' : Set ℝ} {C C' J : ℝ} {x : Site} (hC : C ≤ C') (hJ : 0 ≤ J) (h : StripBounds Φ I' B ν₀ C J x) :
    StripBounds Φ I' B ν₀ C' J x := by
  intro E hE η h1 h2 x' hx' y
  obtain ⟨hc, hr, hrest⟩ := h E hE η h1 h2 x' hx' y
  have hle := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hJ (-(1 / 4 : ℝ)))
  exact ⟨hc.trans hle, hr.trans hle, hrest⟩

/-- **(15.10) down to zero** (proof of Proposition 15.2) for a source `x'` of `𝒜_J(x)`, `J = J_j`, and both orientations, from the
bounds
about `x` at every level `k ≥ j`. -/
lemma sum_blocks (hB : 2 ≤ B) {j : ℕ} {x x' : Site} (hq : lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hstrip : ∀ k, j ≤ k → StripBounds Φ (Set.Icc a b) B ν₀ Cs (lengthJ M B k) x)
    (hx' : x' ∈ boxAround x (lengthJ M B j ^ (120 : ℝ))) {E : ℝ} (hE : E ∈ Set.Icc a b) (y : Site) :
    let G : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ :=
      fun η u v => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) u v
    let J := lengthJ M B j
    let e := 2 * max Cs 0 * J ^ (-(1 / 4 : ℝ))
    (∀ η : ℝ, 0 < η → η ≤ etaOf J →
        matOpNorm (G η y x' - G (etaOf J) y x') ≤ e ∧ matOpNorm (G η x' y - G (etaOf J) x' y) ≤ e) ∧
      (∃ L, IsBoundaryBlock Φ E y x' L ∧ matOpNorm (L - G (etaOf J) y x') ≤ e) ∧
      (∃ L, IsBoundaryBlock Φ E x' y L ∧ matOpNorm (L - G (etaOf J) x' y) ≤ e) := by
  intro G J e
  obtain ⟨hmono, h1⟩ := QD.Lib.BoundaryLevels.lengthJ_mono (M := M) (one_le_two.trans hB)
  have h0 : ∀ k, 0 ≤ lengthJ M B k := fun k => zero_le_one.trans (h1 k)
  have hmem : ∀ k, j ≤ k → x' ∈ boxAround x (lengthJ M B k ^ (120 : ℝ)) := fun k hk =>
    le_trans (α := ℝ) hx' (Real.rpow_le_rpow (h0 j) (hmono hk) (by norm_num))
  have hC : ∀ k, Cs * lengthJ M B k ^ (-(1 / 4 : ℝ)) ≤ max Cs 0 * lengthJ M B k ^ (-(1 / 4 : ℝ)) := fun k =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (h0 k) _)
  obtain ⟨Lc, hLc, hLcb, hc⟩ := QD.Lib.BoundaryLevels.boundary_of_levels hB (le_max_right Cs 0) j (fun η => G η y x') hq
    fun k hk η hη1 hη2 => (hstrip k hk E hE η hη1 hη2 x' (hmem k hk) y).1.trans (hC k)
  obtain ⟨Lr, hLr, hLrb, hr⟩ := QD.Lib.BoundaryLevels.boundary_of_levels hB (le_max_right Cs 0) j (fun η => G η x' y) hq
    fun k hk η hη1 hη2 => (hstrip k hk E hE η hη1 hη2 x' (hmem k hk) y).2.1.trans (hC k)
  exact ⟨fun η hη hη0 => ⟨hc η hη hη0, hr η hη hη0⟩, ⟨Lc, hLc, hLcb⟩, ⟨Lr, hLr, hLrb⟩⟩

/-- **The uniform Cauchy criterion** (proof of Proposition 15.2): every block converges uniformly on `I'` as `η ↓ 0`, to a
continuous limit. -/
lemma uniform_blocks (hΦ : IsBorelCalculus A Φ) (hB : 2 ≤ B) (hq : ∀ j, lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (x y : Site) (hstrip : ∀ᶠ j in atTop, StripBounds Φ (Set.Icc a b) B ν₀ Cs (lengthJ M B j) y) :
    ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ, ContinuousOn Bf (Set.Icc a b) ∧
      TendstoUniformlyOn (fun (η E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) Bf (𝓝[>] 0)
        (Set.Icc a b) := by
  set F : ℝ → ℝ → Matrix (Fin M) (Fin M) ℂ := fun η E =>
    latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y with hF
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hstrip
  have h1 := (QD.Lib.BoundaryLevels.lengthJ_mono (M := M) (one_le_two.trans hB)).2
  have h0 : ∀ k, 0 < lengthJ M B k := fun k => one_pos.trans_le (h1 k)
  have hU : TendstoUniformlyOn F (fun E => limUnder (𝓝[>] 0) fun η => F η E) (𝓝[>] 0) (Set.Icc a b) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have htend : Tendsto (fun k => 2 * (2 * max Cs 0 * lengthJ M B k ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
      have ht := (QD.Lib.BoundaryLevels.tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 1 / 4) 0
        (hq 0)).1.tendsto_atTop_zero
      simpa only [zero_add, mul_zero] using (ht.const_mul (2 * max Cs 0)).const_mul 2
    obtain ⟨k, hkε, hk⟩ := ((htend.eventually_lt_const hε).and (eventually_ge_atTop j₀)).exists
    have hy : y ∈ boxAround y (lengthJ M B k ^ (120 : ℝ)) := by
      have h : supDist y y = 0 := by simp [supDist]
      change (supDist y y : ℝ) ≤ _
      rw [h, Nat.cast_zero]
      exact Real.rpow_nonneg (h0 k).le _
    have hηk : 0 < etaOf (lengthJ M B k) := Real.rpow_pos_of_pos (h0 k) _
    filter_upwards [Ioc_mem_nhdsGT hηk] with η hη E hE
    obtain ⟨hc, ⟨L, hL, hLb⟩, -⟩ := sum_blocks hB (hq k) (fun i hi => hj₀ i (hk.trans hi)) hy hE x
    have hlim : limUnder (𝓝[>] 0) (fun η => F η E) = L := Tendsto.limUnder_eq hL
    have h2 : ‖F η E - F (etaOf (lengthJ M B k)) E‖ ≤ 2 * max Cs 0 * lengthJ M B k ^ (-(1 / 4 : ℝ)) :=
      (hc η hη.1 hη.2).1
    have h3 : ‖L - F (etaOf (lengthJ M B k)) E‖ ≤ 2 * max Cs 0 * lengthJ M B k ^ (-(1 / 4 : ℝ)) := hLb
    have h4 := norm_sub_le_norm_sub_add_norm_sub L (F (etaOf (lengthJ M B k)) E) (F η E)
    rw [norm_sub_rev (F (etaOf (lengthJ M B k)) E)] at h4
    rw [hlim, dist_eq_norm]
    linarith only [h2, h3, h4, hkε]
  refine ⟨_, hU.continuousOn (Eventually.frequently ?_), hU⟩
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (continuous_block hΦ hη x y).continuousOn

/-- **The claim on one path**, from the bounds about every source at all sufficiently large levels. -/
lemma of_levels (hΦ : IsBorelCalculus A Φ) (hB : 2 ≤ B) (hq : ∀ j, lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hstrip : ∀ x : Site, ∀ᶠ j in atTop, StripBounds Φ (Set.Icc a b) B ν₀ Cs (lengthJ M B j) x) :
    let G : ℝ → ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ :=
      fun E η u v => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) u v
    let C := 2 * max Cs 0
    (∀ x y : Site, ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ, ContinuousOn Bf (Set.Icc a b) ∧
      TendstoUniformlyOn (fun η E => G E η x y) Bf (𝓝[>] 0) (Set.Icc a b)) ∧
    ∀ x : Site, ∀ᶠ j in atTop,
      let J := lengthJ M B j
      StripBounds Φ (Set.Icc a b) B ν₀ C J x ∧
      ∀ E ∈ Set.Icc a b, ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), ∀ y : Site,
        (∀ η : ℝ, 0 < η → η ≤ etaOf J →
          matOpNorm (G E η y x' - G E (etaOf J) y x') ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
          matOpNorm (G E η x' y - G E (etaOf J) x' y) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
        (∀ Bc, IsBoundaryBlock Φ E y x' Bc → matOpNorm (Bc - G E (etaOf J) y x') ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
        (∀ Br, IsBoundaryBlock Φ E x' y Br → matOpNorm (Br - G E (etaOf J) x' y) ≤ C * J ^ (-(1 / 4 : ℝ))) := by
  intro G C
  refine ⟨fun x y => uniform_blocks hΦ hB hq x y (hstrip y), fun x => ?_⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hstrip x)
  filter_upwards [eventually_ge_atTop j₀] with j hj
  intro J
  have h0 : 0 ≤ J := zero_le_one.trans ((QD.Lib.BoundaryLevels.lengthJ_mono (M := M) (one_le_two.trans hB)).2 j)
  have hC : Cs ≤ C := (le_max_left _ _).trans (le_mul_of_one_le_left (le_max_right _ _) one_le_two)
  refine ⟨stripBounds_mono hC h0 (hj₀ j hj), fun E hE x' hx' y => ?_⟩
  obtain ⟨hη, ⟨Lc, hLc, hLcb⟩, ⟨Lr, hLr, hLrb⟩⟩ :=
    sum_blocks hB (hq j) (fun k hk => hj₀ k (hj.trans hk)) hx' hE y
  refine ⟨hη, fun Bc hBc => ?_, fun Br hBr => ?_⟩
  · rw [tendsto_nhds_unique hBc hLc]
    exact hLcb
  · rw [tendsto_nhds_unique hBr hLr]
    exact hLrb

/-- **Claim `BoundaryAsClaim`** (proof of Proposition 15.2). -/
theorem proof : QD.M10Strip.Stmt → QD.PCut.Stmt → QD.BoundaryAsClaim.Stmt := by
  intro hStrip _ cstar hc0 hc12 a b ha hab hb
  obtain ⟨νm, γm, hνm, hγm, Cemp₀, qStar₀, m₀, hS⟩ := hStrip cstar hc0 hc12 a b ha hab hb
  refine ⟨νm, γm, hνm, hγm, Cemp₀, qStar₀, m₀, fun p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10 => ?_⟩
  obtain ⟨Cs, C₀, c₀, C', -, hS⟩ := hS p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10
  intro ν₀ B
  obtain ⟨-, -, -, hb₃, -, -, -, -, -, -, -, -, hBmax, -, -⟩ := hp
  have hB : 2 ≤ B := by
    have h := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    change (2 : ℝ) ≤ p.B
    linarith only [h, hb₃]
  obtain ⟨MS, hS⟩ := hS 1 one_pos
  have hlen : ∀ᶠ J : ℝ in atTop, 1 ≤ J ∧ J ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
    (eventually_ge_atTop (1 : ℝ)).and
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((QD.Lib.LengthLarge.eventually_forall_lengthJ (one_le_two.trans hB) hlen).and (eventually_ge_atTop MS))
  refine ⟨2 * max Cs 0, M₀, fun M hM cf hc hdeg Ω mΩ P ℱ W hW => ?_⟩
  obtain ⟨hJ, hMS⟩ := hM₀ M hM
  -- Borel–Cantelli about each source
  have hBC : ∀ x : Site, ∀ᵐ ω ∂P, ∀ᶠ j in atTop,
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
        StripBounds Φ (Set.Icc a b) B p.ν₀ Cs (lengthJ M B j) x := by
    intro x
    have h01 : lengthJ M B 0 ^ (-(1 : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (hJ 0).1 (by norm_num)).trans (hJ 0).2
    have hsum := (QD.Lib.BoundaryLevels.tail_levels (M := M) hB zero_le_one 0 h01).1
    simp only [zero_add] at hsum
    have hP := fun j => hS M hMS cf hc hdeg Ω mΩ P ℱ W hW j x
    dsimp only at hP
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hP))]
      with ω hω
    filter_upwards [hω] with j hj Φ hΦ
    exact (not_not.1 hj Φ hΦ).1
  filter_upwards [ae_all_iff.2 hBC] with ω hω
  intro Φ hΦ
  exact of_levels hΦ hB (fun j => (hJ j).2) fun x => (hω x).mono fun j hj => hj Φ hΦ

end QD.BoundaryAsClaim
