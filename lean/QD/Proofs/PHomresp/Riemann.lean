module

public import QD.Proofs.PHomresp.Sample
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Proposition 16.3: the Riemann sum

"Integrating the first derivative bound over mesh cubes of side length `1/r` gives a Riemann sum error at most `P/r`."

`riemann_sum_le`: for a differentiable `F : ℝ³ → ℂ` with `|∇F| ≤ L`, vanishing outside the ball of radius `K`, and a finite set
`S` of sites containing every site of norm at most `r(K + 2)`,
`|r^{-3}∑_{x ∈ S} F(x/r) - ∫F| ≤ 2(2K + 5)³ L/r`. The mesh cube of `x` is `x/r + [0, 1/r)³` (`cell`).
-/

@[expose] public section

open MeasureTheory

namespace QD.PHomresp

open QD.Lib.ResponseWeight


/-- The mesh cube `x/r + [0, 1/r)³`. -/
def cell (r : ℝ) (x : Site) : Set (EuclideanSpace ℝ (Fin 3)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Ico ((x i : ℝ) / r) (((x i : ℝ) + 1) / r)

lemma mem_cell {r : ℝ} {x : Site} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ cell r x ↔ ∀ i, (x i : ℝ) / r ≤ y i ∧ y i < ((x i : ℝ) + 1) / r := by
  simp [cell, Set.mem_pi]

lemma measurableSet_cell (r : ℝ) (x : Site) : MeasurableSet (cell r x) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (WithLp.measurable_ofLp _ _)

lemma volume_cell {r : ℝ} (hr : 0 < r) (x : Site) : volume (cell r x) = ENNReal.ofReal ((r ^ 3)⁻¹) := by
  rw [cell, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have e : ∀ i : Fin 3, ((x i : ℝ) + 1) / r - (x i : ℝ) / r = r⁻¹ := fun i => by
    field_simp
    ring
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow]

lemma volume_real_cell {r : ℝ} (hr : 0 < r) (x : Site) : volume.real (cell r x) = (r ^ 3)⁻¹ := by
  rw [Measure.real, volume_cell hr, ENNReal.toReal_ofReal (by positivity)]

lemma cell_disjoint {r : ℝ} (hr : 0 < r) {x x' : Site} (h : x ≠ x') : Disjoint (cell r x) (cell r x') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  rw [mem_cell] at hy hy'
  apply h
  funext i
  have h1 := hy i
  have h2 := hy' i
  have key : ∀ z : ℤ, (z : ℝ) / r ≤ y i → y i < ((z : ℝ) + 1) / r → ⌊r * y i⌋ = z := fun z ha hb => by
    rw [Int.floor_eq_iff]
    constructor
    · rw [div_le_iff₀ hr] at ha
      linarith
    · rw [lt_div_iff₀ hr] at hb
      linarith
  rw [← key (x i) h1.1 h1.2, key (x' i) h2.1 h2.2]

lemma mem_cell_floor {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin 3)) : y ∈ cell r (fun i => ⌊r * y i⌋) := by
  rw [mem_cell]
  intro i
  constructor
  · rw [div_le_iff₀ hr]
    have := Int.floor_le (r * y i)
    linarith
  · rw [lt_div_iff₀ hr]
    have := Int.lt_floor_add_one (r * y i)
    linarith

lemma norm_le_two_of_coord {v : EuclideanSpace ℝ (Fin 3)} (hv : ∀ i, |v i| ≤ 1) : ‖v‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ i, ‖v i‖ ^ 2 ≤ 4 := by
    rw [Fin.sum_univ_three]
    have h0 : ‖v 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; exact (sq_le_one_iff_abs_le_one _).2 (hv 0)
    have h1 : ‖v 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; exact (sq_le_one_iff_abs_le_one _).2 (hv 1)
    have h2 : ‖v 2‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; exact (sq_le_one_iff_abs_le_one _).2 (hv 2)
    linarith
  calc √(∑ i, ‖v i‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt h
    _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)

lemma samplePt_apply (r : ℝ) (x : Site) (i : Fin 3) : samplePt r x i = r⁻¹ * x i := by
  simp [samplePt, Site.toE]

/-- A point of the mesh cube of `x` is within `2/r` of `x/r`. -/
lemma norm_sub_samplePt_le {r : ℝ} (hr : 0 < r) {x : Site} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ cell r x) :
    ‖y - samplePt r x‖ ≤ 2 / r := by
  have h : ‖r • (y - samplePt r x)‖ ≤ 2 := by
    refine norm_le_two_of_coord fun i => ?_
    have hi := (mem_cell.1 hy) i
    rw [div_le_iff₀ hr] at hi
    have hi2 := hi.2
    rw [lt_div_iff₀ hr] at hi2
    have e : (r • (y - samplePt r x)) i = r * y i - x i := by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, samplePt_apply]
      field_simp
    rw [e, abs_le]
    constructor <;> nlinarith [hi.1]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h
  rw [le_div_iff₀ hr]
  linarith

/-- A site whose mesh cube contains a point of norm at most `K` has norm at most `r(K + 2)`. -/
lemma site_norm_le_of_cell {r K : ℝ} (hr : 1 ≤ r) {x : Site} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ cell r x) (hyK : ‖y‖ ≤ K) :
    Site.norm x ≤ r * (K + 2) := by
  have hr0 : 0 < r := by linarith
  have h := norm_sub_samplePt_le hr0 hy
  have hx : Site.norm x = r * ‖samplePt r x‖ := by
    rw [samplePt, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul,
      Site.norm]
  have h2 : ‖samplePt r x‖ ≤ ‖y‖ + 2 / r := by
    have := norm_sub_norm_le (samplePt r x) y
    rw [norm_sub_rev] at this
    linarith
  rw [hx]
  have h3 : 2 / r ≤ 2 := div_le_self (by norm_num) hr
  nlinarith

/-- **The Riemann sum.** -/
theorem riemann_sum_le {F : EuclideanSpace ℝ (Fin 3) → ℂ} {L K r : ℝ} (hF : Differentiable ℝ F) (hL : ∀ y, ‖fderiv ℝ F y‖ ≤ L)
    (hK0 : 0 ≤ K) (hK : ∀ y, K < ‖y‖ → F y = 0) (hr : 1 ≤ r) (S : Finset Site)
    (hS : ∀ x, Site.norm x ≤ r * (K + 2) → x ∈ S) :
    ‖((r ^ 3)⁻¹ : ℝ) * ∑ x ∈ S, F (samplePt r x) - ∫ y, F y‖ ≤ 2 * (2 * K + 5) ^ 3 * L / r := by
  classical
  have hr0 : 0 < r := by linarith
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set X := S.filter fun x => Site.norm x ≤ r * (K + 2) with hX
  -- the integral is the sum over the mesh cubes of `X`
  have hsupp : ∀ y, y ∉ ⋃ x ∈ X, cell r x → F y = 0 := by
    intro y hy
    by_contra hne
    have hyK : ‖y‖ ≤ K := by
      by_contra h
      exact hne (hK y (lt_of_not_ge h))
    have hmem := mem_cell_floor hr0 y
    have hn := site_norm_le_of_cell hr hmem hyK
    exact hy (Set.mem_biUnion (Finset.mem_filter.2 ⟨hS _ hn, hn⟩) hmem)
  have hcont : Continuous F := hF.continuous
  have hcs : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall 0 K) fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact hK y hy
  have hint : ∀ x ∈ X, IntegrableOn F (cell r x) volume := fun x _ =>
    (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hI : ∫ y, F y = ∑ x ∈ X, ∫ y in cell r x, F y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      integral_biUnion_finset X (fun x _ => measurableSet_cell r x)
        (fun x _ x' _ h => cell_disjoint hr0 h) hint]
  -- the sum over `S` is the sum over `X`
  have hsum : ∑ x ∈ S, F (samplePt r x) = ∑ x ∈ X, F (samplePt r x) := by
    rw [hX, Finset.sum_filter_of_ne]
    intro x _ hx
    by_contra h
    refine hx (hK _ ?_)
    have e : ‖samplePt r x‖ = Site.norm x / r := by
      rw [samplePt, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, Site.norm, inv_mul_eq_div]
    rw [e, lt_div_iff₀ hr0]
    push Not at h
    nlinarith
  -- one mesh cube
  have hcell : ∀ x ∈ X, ‖((r ^ 3)⁻¹ : ℝ) * F (samplePt r x) - ∫ y in cell r x, F y‖ ≤ (r ^ 3)⁻¹ * (L * (2 / r)) := by
    intro x hx
    have hfin : volume (cell r x) < ⊤ := by rw [volume_cell hr0]; exact ENNReal.ofReal_lt_top
    have e : ((r ^ 3)⁻¹ : ℝ) * F (samplePt r x) - ∫ y in cell r x, F y =
        -∫ y in cell r x, (F y - F (samplePt r x)) := by
      rw [integral_sub (hint x hx) (integrableOn_const hfin.ne), setIntegral_const, volume_real_cell hr0,
        Complex.real_smul]
      ring
    rw [e, norm_neg]
    have hb : ∀ y ∈ cell r x, ‖F y - F (samplePt r x)‖ ≤ L * (2 / r) := by
      intro y hy
      have hmv := (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hF z) (fun z _ => hL z) (Set.mem_univ (samplePt r x)) (Set.mem_univ y)
      exact hmv.trans (mul_le_mul_of_nonneg_left (norm_sub_samplePt_le hr0 hy) hL0)
    have h := norm_setIntegral_le_of_norm_le_const hfin hb
    rw [volume_real_cell hr0] at h
    linarith
  -- the number of mesh cubes
  have hcard : (X.card : ℝ) ≤ (r * (2 * K + 5)) ^ 3 := by
    set m : ℤ := ⌊r * (K + 2)⌋ with hm
    have hsub : X ⊆ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-m) m := by
      intro x hx
      have hn := (Finset.mem_filter.1 hx).2
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have hi : |(x i : ℝ)| ≤ r * (K + 2) := (abs_coord_le_norm x i).trans hn
      rw [abs_le] at hi
      constructor
      · have : -(r * (K + 2)) ≤ ((x i : ℤ) : ℝ) := hi.1
        have h2 : -(x i) ≤ m := Int.le_floor.2 (by push_cast; linarith)
        omega
      · exact Int.le_floor.2 (by exact_mod_cast hi.2)
    have hc := Finset.card_le_card hsub
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at hc
    have hm0 : 0 ≤ m := Int.floor_nonneg.2 (by positivity)
    have hmr : (m : ℝ) ≤ r * (K + 2) := Int.floor_le _
    have e : ((m + 1 - -m).toNat : ℝ) = 2 * m + 1 := by
      rw [show m + 1 - -m = 2 * m + 1 by ring]
      have : (0 : ℤ) ≤ 2 * m + 1 := by omega
      exact_mod_cast Int.toNat_of_nonneg this
    calc (X.card : ℝ) ≤ (((m + 1 - -m).toNat ^ 3 : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (2 * m + 1) ^ 3 := by push_cast; rw [e]
      _ ≤ (r * (2 * K + 5)) ^ 3 := by
          have h0 : (0 : ℝ) ≤ 2 * m + 1 := by positivity
          exact pow_le_pow_left₀ h0 (by nlinarith) 3
  -- assemble
  rw [hsum, hI, Complex.ofReal_inv, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ x ∈ X, (((r ^ 3 : ℝ) : ℂ)⁻¹ * F (samplePt r x) - ∫ y in cell r x, F y)‖
      ≤ ∑ x ∈ X, ‖((r ^ 3 : ℝ) : ℂ)⁻¹ * F (samplePt r x) - ∫ y in cell r x, F y‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ X, (r ^ 3)⁻¹ * (L * (2 / r)) := Finset.sum_le_sum fun x hx => by
        have := hcell x hx
        rwa [Complex.ofReal_inv] at this
    _ = (X.card : ℝ) * ((r ^ 3)⁻¹ * (L * (2 / r))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r * (2 * K + 5)) ^ 3 * ((r ^ 3)⁻¹ * (L * (2 / r))) := by gcongr
    _ = 2 * (2 * K + 5) ^ 3 * L / r := by
        field_simp

end QD.PHomresp
