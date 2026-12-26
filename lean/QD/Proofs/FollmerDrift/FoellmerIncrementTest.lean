module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftProcess
import QD.Proofs.FollmerDrift.FoellmerIncrementStep

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint QD.FollmerDrift.BridgeLift
open scoped ENNReal NNReal BigOperators Topology
open Filter Set

namespace QD.FollmerDrift.Lit.Foellmer

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private noncomputable def gaussianFactor (θ : V ι) (s : ℝ) : ℂ :=
  (Real.exp (-(s * ‖θ‖ ^ 2 / 2)) : ℂ)

private theorem gaussianFactor_add (θ : V ι) (s t : ℝ) :
    gaussianFactor θ (s + t) = gaussianFactor θ s * gaussianFactor θ t := by
  unfold gaussianFactor
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private theorem norm_gaussianFactor_le (θ : V ι) {s : ℝ} (hs : 0 ≤ s) :
    ‖gaussianFactor θ s‖ ≤ 1 := by
  rw [gaussianFactor, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

private theorem weighted_kernel_error (hf : IsEndpointDensity f) {r r' : unitInterval}
    (hr : 0 < (r : ℝ)) (hrr' : r ≤ r') (hr' : (r' : ℝ) < 1) (θ : V ι)
    {H : WienerPath ι → ℂ} (hH : Measurable[wienerFiltration ι r] H)
    {M : ℝ} (hM : 0 ≤ M) (hHb : ∀ w, ‖H w‖ ≤ M) {D : ℝ} (hD : 0 ≤ D)
    (herr : ∫⁻ w, ‖phase (-(((r' : ℝ) - r) * inner ℝ (driftProcess f hf w r) θ)) *
          incrementCharKernel f r r' θ (w r) - gaussianFactor θ ((r' : ℝ) - r)‖ₑ
          ∂(endpointTilt ι f) ≤ ENNReal.ofReal D) :
    ‖(∫ w, H w * phase (-(((r' : ℝ) - r) * inner ℝ (driftProcess f hf w r) θ)) *
          phase (inner ℝ (w r' - w r) θ) ∂(endpointTilt ι f)) -
      (∫ w, H w ∂(endpointTilt ι f)) * gaussianFactor θ ((r' : ℝ) - r)‖ ≤ M * D := by
  let P := endpointTilt ι f
  let := hf.isProbabilityMeasure_endpointTilt (ι := ι)
  let d : ℝ := (r' : ℝ) - r
  let b := fun w : WienerPath ι => phase (-(d * inner ℝ (driftProcess f hf w r) θ))
  let K := fun w : WienerPath ι => incrementCharKernel f r r' θ (w r)
  let q := gaussianFactor θ d
  have hrmem := mem_unitInterval_Ioo_iff.2
    ⟨hr, (show (r : ℝ) ≤ r' from hrr').trans_lt hr'⟩
  have hb : Measurable[wienerFiltration ι r] b := by
    simp only [b, driftProcess_of_mem hf _ hrmem]
    refine continuous_phase.measurable.comp ((measurable_const.mul (?_)).neg)
    exact (continuous_id.inner continuous_const).measurable.comp
      (measurable_heatDrift_eval hf hrmem)
  have hk : Measurable K :=
    (measurable_incrementCharKernel hf r r' θ).comp
      ((measurable_eval_wienerFiltration le_rfl).mono ((wienerFiltration ι).le r) le_rfl)
  have hEq := integral_mul_exp_increment hf hr hrr' hr' θ (hH.mul hb)
    ⟨M, fun w => by simpa only [Pi.mul_apply, norm_mul, b, norm_phase, mul_one] using hHb w⟩
  change ‖(∫ w, H w * b w * phase (inner ℝ (w r' - w r) θ) ∂P) -
    (∫ w, H w ∂P) * q‖ ≤ _
  change (∫ w, H w * b w * phase (inner ℝ (w r' - w r) θ) ∂P) =
    (∫ w, H w * b w * K w ∂P) at hEq
  rw [hEq, ← integral_mul_const]
  have hH' := hH.mono ((wienerFiltration ι).le r) le_rfl
  have hb' := hb.mono ((wienerFiltration ι).le r) le_rfl
  have hInt : Integrable (fun w => H w * b w * K w) P :=
    Integrable.of_bound (μ := P) ((hH'.mul hb').mul hk).aestronglyMeasurable M
      (ae_of_all _ fun w => by
        rw [norm_mul, norm_mul, show ‖b w‖ = 1 from norm_phase _, mul_one]
        exact (mul_le_mul_of_nonneg_left (norm_incrementCharKernel_le_one hf hr hrr' hr' θ _)
          (norm_nonneg _)).trans (by simpa only [mul_one] using hHb w))
  have hIntq : Integrable (fun w => H w * q) P :=
    (Integrable.of_bound (μ := P) hH'.aestronglyMeasurable M (ae_of_all _ hHb)).mul_const q
  rw [← integral_sub hInt hIntq]
  simp_rw [mul_assoc, ← mul_sub]
  have hbound : ‖∫ w, H w * (b w * K w - q) ∂P‖ₑ ≤ ENNReal.ofReal (M * D) := calc
    _ ≤ ∫⁻ w, ‖H w * (b w * K w - q)‖ₑ ∂P := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ w, ENNReal.ofReal M * ‖b w * K w - q‖ₑ ∂P := by
      apply lintegral_mono
      intro w
      change ‖H w * (b w * K w - q)‖ₑ ≤ _
      rw [enorm_mul, ← ofReal_norm (H w)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hHb w)) le_rfl
    _ ≤ ENNReal.ofReal (M * D) := by
      have he : Measurable (fun w => ‖b w * K w - q‖ₑ) :=
        ((hb'.mul hk).sub measurable_const).enorm
      rw [lintegral_const_mul _ he,
        ENNReal.ofReal_mul hM]
      exact mul_le_mul' le_rfl herr
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hM hD)] using hreal

private noncomputable def mesh (u v : unitInterval) (n : ℕ) : ℝ :=
  ((v : ℝ) - u) / (n + 1 : ℝ)

private theorem mesh_nonneg {u v : unitInterval} (huv : u ≤ v) (n : ℕ) :
    0 ≤ mesh u v n := div_nonneg (sub_nonneg.mpr huv) (by positivity)

private theorem mesh_total (u v : unitInterval) (n : ℕ) :
    (n + 1 : ℝ) * mesh u v n = (v : ℝ) - u := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  unfold mesh
  field_simp

private theorem tendsto_mesh (u v : unitInterval) :
    Tendsto (mesh u v) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((v : ℝ) - u) / (n + 1 : ℝ)) atTop (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat ((v : ℝ) - u))

private noncomputable def grid (u v : unitInterval) (huv : u ≤ v) (n k : ℕ) :
    unitInterval :=
  ⟨(u : ℝ) + ((min k (n + 1) : ℕ) : ℝ) * mesh u v n, by
    have hstep := mesh_nonneg huv n
    have hk : ((min k (n + 1) : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast min_le_right k (n + 1)
    have hupper := mul_le_mul_of_nonneg_right hk hstep
    rw [mesh_total] at hupper
    exact ⟨by linarith [u.2.1, mul_nonneg (Nat.cast_nonneg (min k (n + 1))) hstep],
      by linarith [v.2.2]⟩⟩

private theorem grid_mono {u v : unitInterval} (huv : u ≤ v) (n : ℕ) :
    Monotone (grid u v huv n) := by
  intro k l hkl
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_min_right _ hkl)) (mesh_nonneg huv n)) _

@[simp] private theorem grid_zero {u v : unitInterval} (huv : u ≤ v) (n : ℕ) :
    grid u v huv n 0 = u := by
  apply Subtype.ext
  simp [grid]

@[simp] private theorem grid_last {u v : unitInterval} (huv : u ≤ v) (n : ℕ) :
    grid u v huv n (n + 1) = v := by
  apply Subtype.ext
  simp only [grid, min_self, Nat.cast_add, Nat.cast_one, mesh_total]
  ring

private theorem grid_mem {u v : unitInterval} (huv : u ≤ v) (n k : ℕ) :
    grid u v huv n k ∈ Icc u v := by
  constructor
  · simpa only [grid_zero] using grid_mono huv n (Nat.zero_le k)
  · have heq : grid u v huv n k = grid u v huv n (min k (n + 1)) := by
      apply Subtype.ext
      simp [grid]
    simpa only [heq, grid_last] using grid_mono huv n (min_le_right k (n + 1))

private theorem grid_diff {u v : unitInterval} (huv : u ≤ v) {n k : ℕ} (hk : k < n + 1) :
    ((grid u v huv n (k + 1) : unitInterval) : ℝ) - grid u v huv n k = mesh u v n := by
  change (u : ℝ) + _ * _ - ((u : ℝ) + _ * _) = _
  rw [min_eq_left (Nat.succ_le_of_lt hk), min_eq_left hk.le, Nat.cast_succ]
  ring

private noncomputable def driftSum {u v : unitInterval} (huv : u ≤ v)
    (β : unitInterval → V ι) (n k : ℕ) : V ι :=
  ∑ j ∈ Finset.range k, mesh u v n • β (grid u v huv n j)

private theorem measurable_driftSum (hf : IsEndpointDensity f) {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (huv : u ≤ v) (hv : (v : ℝ) < 1) (n k : ℕ) :
    Measurable[wienerFiltration ι (grid u v huv n k)]
      (fun w => driftSum huv (driftProcess f hf w) n k) := by
  unfold driftSum
  apply Finset.measurable_fun_sum
  intro j hj
  have hjmem := grid_mem huv n j
  have hjI := mem_unitInterval_Ioo_iff.2
    ⟨hu.trans_le hjmem.1, lt_of_le_of_lt hjmem.2 hv⟩
  have hm := measurable_heatDrift_eval hf hjI
  simp only [driftProcess_of_mem hf _ hjI]
  exact (hm.mono ((wienerFiltration ι).mono
    (grid_mono huv n (Finset.mem_range.mp hj).le)) le_rfl).const_smul (mesh u v n)

private theorem integral_grid_add {u v : unitInterval} (huv : u ≤ v)
    {β : unitInterval → V ι} (hβ : IntegrableOn β (Icc u v)) (n k : ℕ) :
    (∫ r in Ioc u (grid u v huv n k), β r) +
      (∫ r in Ioc (grid u v huv n k) (grid u v huv n (k + 1)), β r) =
      ∫ r in Ioc u (grid u v huv n (k + 1)), β r := by
  have hk := grid_mem huv n k
  have hnext := grid_mem huv n (k + 1)
  have hle := grid_mono huv n (Nat.le_succ k)
  rw [← Ioc_union_Ioc_eq_Ioc hk.1 hle]
  exact (setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hβ.mono_set fun _ hx => ⟨hx.1.le, hx.2.trans hk.2⟩)
    (hβ.mono_set fun _ hx => ⟨hk.1.trans hx.1.le, hx.2.trans hnext.2⟩)).symm

private theorem norm_grid_step_error {u v : unitInterval} (huv : u ≤ v)
    {β : unitInterval → V ι} (hβ : IntegrableOn β (Icc u v)) {ε : ℝ} {n k : ℕ}
    (hk : k < n + 1)
    (hε : ∀ r ∈ Ioc (grid u v huv n k) (grid u v huv n (k + 1)),
      ‖β (grid u v huv n k) - β r‖ ≤ ε) :
    ‖mesh u v n • β (grid u v huv n k) -
      ∫ r in Ioc (grid u v huv n k) (grid u v huv n (k + 1)), β r‖ ≤
      ε * mesh u v n := by
  let a := grid u v huv n k
  let b := grid u v huv n (k + 1)
  have hab : volume.real (Ioc a b) = mesh u v n := by
    rw [Measure.real, unitInterval.volume_Ioc, grid_diff huv hk,
      ENNReal.toReal_ofReal (mesh_nonneg huv n)]
  have hb : IntegrableOn β (Ioc a b) :=
    hβ.mono_set fun _ hx =>
      ⟨(grid_mem huv n k).1.trans hx.1.le, hx.2.trans (grid_mem huv n (k + 1)).2⟩
  change ‖mesh u v n • β a - ∫ r in Ioc a b, β r‖ ≤ _
  rw [← hab, ← setIntegral_const, ← integral_sub (integrable_const (β a)) hb]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hε

private theorem norm_driftSum_error {u v : unitInterval} (huv : u ≤ v)
    {β : unitInterval → V ι} (hβ : IntegrableOn β (Icc u v)) {ε : ℝ} {n : ℕ}
    (hε : ∀ k < n + 1, ∀ r ∈ Ioc (grid u v huv n k) (grid u v huv n (k + 1)),
      ‖β (grid u v huv n k) - β r‖ ≤ ε) :
    ∀ k ≤ n + 1, ‖driftSum huv β n k - ∫ r in Ioc u (grid u v huv n k), β r‖ ≤
      (k : ℝ) * (ε * mesh u v n) := by
  intro k
  induction k with
  | zero => simp [driftSum]
  | succ k ih =>
    intro hk
    unfold driftSum
    rw [Finset.sum_range_succ, ← integral_grid_add huv hβ n k, add_sub_add_comm]
    exact (norm_add_le _ _).trans (by
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (Nat.le_of_succ_le hk))
        (norm_grid_step_error huv hβ (Nat.lt_of_succ_le hk) (hε k (Nat.lt_of_succ_le hk))))

private theorem tendsto_driftSum {u v : unitInterval} (huv : u ≤ v)
    {β : unitInterval → V ι} (hβ : ContinuousOn β (Icc u v)) :
    Tendsto (fun n => driftSum huv β n (n + 1)) atTop (𝓝 (∫ r in Ioc u v, β r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hβ) (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_mesh u v).eventually_lt_const hδ] with n hn
  have hbound := norm_driftSum_error huv hβ.integrableOn_Icc (n := n) (ε := ε / 2) (by
    intro k hk r hr
    have ha := grid_mem huv n k
    have hb := grid_mem huv n (k + 1)
    have hrI : r ∈ Icc u v := ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩
    have hdist : dist (grid u v huv n k) r ≤ mesh u v n := by
      change |(grid u v huv n k : ℝ) - (r : ℝ)| ≤ _
      have har : (grid u v huv n k : ℝ) ≤ r := hr.1.le
      rw [abs_of_nonpos (sub_nonpos.mpr har), neg_sub, ← grid_diff huv hk]
      have hrb : (r : ℝ) ≤ grid u v huv n (k + 1) := hr.2
      exact sub_le_sub_right hrb _
    exact (huc _ ha _ hrI (hdist.trans_lt hn)).le) (n + 1) le_rfl
  rw [grid_last, Nat.cast_add, Nat.cast_one, mul_left_comm, mesh_total] at hbound
  rw [dist_eq_norm]
  have hlen : (v : ℝ) - u ≤ 1 := by linarith [u.2.1, v.2.2]
  exact hbound.trans_lt <| (mul_le_mul_of_nonneg_left hlen (half_pos hε).le).trans_lt
    (by linarith)

private noncomputable def gridTest (hf : IsEndpointDensity f) {u v : unitInterval}
    (huv : u ≤ v) (G : WienerPath ι → ℝ) (θ : V ι) (n k : ℕ) (w : WienerPath ι) : ℂ :=
  (G w : ℂ) * phase (inner ℝ (w (grid u v huv n k) - w u -
    driftSum huv (driftProcess f hf w) n k) θ)

private theorem measurable_gridTest (hf : IsEndpointDensity f) {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (huv : u ≤ v) (hv : (v : ℝ) < 1)
    {G : WienerPath ι → ℝ} (hG : Measurable[wienerFiltration ι u] G) (θ : V ι) (n k : ℕ) :
    Measurable[wienerFiltration ι (grid u v huv n k)] (gridTest hf huv G θ n k) := by
  have hle := (grid_mem huv n k).1
  have hW := (measurable_eval_wienerFiltration (ι := ι) le_rfl).sub
    (measurable_eval_wienerFiltration hle)
  have hX := hW.sub (measurable_driftSum hf hu huv hv n k)
  exact (Complex.continuous_ofReal.measurable.comp
    (hG.mono ((wienerFiltration ι).mono hle) le_rfl)).mul
    (continuous_phase.measurable.comp ((continuous_id.inner continuous_const).measurable.comp hX))

private theorem norm_gridTest (hf : IsEndpointDensity f) {u v : unitInterval}
    (huv : u ≤ v) (G : WienerPath ι → ℝ) (θ : V ι) (n k : ℕ) (w : WienerPath ι) :
    ‖gridTest hf huv G θ n k w‖ = |G w| := by
  simp only [gridTest, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem gridTest_succ (hf : IsEndpointDensity f) {u v : unitInterval}
    (huv : u ≤ v) (G : WienerPath ι → ℝ) (θ : V ι) (n k : ℕ) (w : WienerPath ι) :
    gridTest hf huv G θ n (k + 1) w =
      gridTest hf huv G θ n k w *
        phase (-(mesh u v n * inner ℝ (driftProcess f hf w (grid u v huv n k)) θ)) *
        phase (inner ℝ (w (grid u v huv n (k + 1)) - w (grid u v huv n k)) θ) := by
  rw [gridTest, gridTest]
  simp only [mul_assoc, ← phase_add]
  congr 2
  simp only [driftSum, Finset.sum_range_succ, inner_sub_left, inner_add_left,
    real_inner_smul_left]
  ring

private theorem telescoping_bound (hf : IsEndpointDensity f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {u v : unitInterval} (hu : 0 < (u : ℝ))
    (huv : u ≤ v) (hv : (v : ℝ) < 1) {G : WienerPath ι → ℝ}
    (hG : Measurable[wienerFiltration ι u] G) {M : ℝ} (hM : 0 ≤ M)
    (hGb : ∀ w, |G w| ≤ M) (θ : V ι) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(∫ w, gridTest hf huv G θ n (n + 1) w ∂(endpointTilt ι f)) -
        (∫ w, (G w : ℂ) ∂(endpointTilt ι f)) * gaussianFactor θ ((v : ℝ) - u)‖ ≤
        (M * C * ((v : ℝ) - u)) * Real.sqrt (mesh u v n) := by
  obtain ⟨C, hC, hstep⟩ := exists_lintegral_increment_error_le hf hB hv θ
  refine ⟨C, fun n => ?_⟩
  let P := endpointTilt ι f
  let d := mesh u v n
  let D := C * (d * Real.sqrt d)
  let E := fun k => ∫ w, gridTest hf huv G θ n k w ∂P
  let A := ∫ w, (G w : ℂ) ∂P
  have hd : 0 ≤ d := mesh_nonneg huv n
  have hD : 0 ≤ D := mul_nonneg hC (mul_nonneg hd (Real.sqrt_nonneg _))
  have hq := norm_gaussianFactor_le θ hd
  have hrec (k : ℕ) (hk : k < n + 1) : ‖E (k + 1) - E k * gaussianFactor θ d‖ ≤ M * D := by
    have hr := grid_mem huv n k
    have hr' := grid_mem huv n (k + 1)
    have hp : 0 < (grid u v huv n k : ℝ) := hu.trans_le hr.1
    have hl := grid_mono huv n (Nat.le_succ k)
    have ht : (grid u v huv n (k + 1) : ℝ) < 1 := lt_of_le_of_lt hr'.2 hv
    have he := hstep _ _ hp hl hr'.2
    rw [grid_diff huv hk] at he
    have he' := weighted_kernel_error hf hp hl ht θ
      (measurable_gridTest hf hu huv hv hG θ n k) hM
      (fun w => (norm_gridTest hf huv G θ n k w).trans_le (hGb w)) hD (by
        rw [grid_diff huv hk]
        simpa only [phase, gaussianFactor, Complex.ofReal_neg, neg_mul] using he)
    rw [grid_diff huv hk] at he'
    simpa only [E, P, d, ← gridTest_succ] using he'
  have hind (k : ℕ) (hk : k ≤ n + 1) :
      ‖E k - A * gaussianFactor θ ((k : ℝ) * d)‖ ≤ (k : ℝ) * (M * D) := by
    induction k with
    | zero => simp [E, A, gridTest, driftSum, phase, gaussianFactor]
    | succ k ih =>
      have hk' : k < n + 1 := Nat.lt_of_succ_le hk
      have heq : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by
        rw [Nat.cast_succ, add_mul, one_mul]
      rw [heq, gaussianFactor_add, ← mul_assoc]
      calc
        _ = ‖(E (k + 1) - E k * gaussianFactor θ d) +
            (E k - A * gaussianFactor θ ((k : ℝ) * d)) * gaussianFactor θ d‖ := by
          congr 1
          ring
        _ ≤ ‖E (k + 1) - E k * gaussianFactor θ d‖ +
            ‖E k - A * gaussianFactor θ ((k : ℝ) * d)‖ * ‖gaussianFactor θ d‖ := by
          rw [← norm_mul]
          exact norm_add_le _ _
        _ ≤ M * D + (k : ℝ) * (M * D) := by
          refine add_le_add (hrec k hk') ?_
          simpa only [mul_one] using mul_le_mul (ih hk'.le) hq (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM hD))
        _ = ((k + 1 : ℕ) : ℝ) * (M * D) := by rw [Nat.cast_succ]; ring
  have hfinal := hind (n + 1) le_rfl
  have htotal : (n + 1 : ℝ) * d = (v : ℝ) - u := mesh_total u v n
  rw [Nat.cast_add, Nat.cast_one, htotal] at hfinal
  refine hfinal.trans_eq ?_
  calc
    (n + 1 : ℝ) * (M * D) = (M * C * ((n + 1 : ℝ) * d)) * Real.sqrt d := by
      dsimp [D]
      ring
    _ = _ := by rw [htotal]

/-- Conditional increment test for the compensated path on an interior interval,
for bounded endpoint densities. -/
theorem integral_mul_exp_compensated_increment_of_bounded (hf : IsEndpointDensity f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {u v : unitInterval} (hu : 0 < (u : ℝ))
    (huv : u ≤ v) (hv : (v : ℝ) < 1) {G : WienerPath ι → ℝ}
    (hG : Measurable[wienerFiltration ι u] G) (hGb : ∃ C, ∀ w, |G w| ≤ C)
    (θ : EuclideanSpace ℝ ι) :
    ∫ w, (G w : ℂ) * Complex.exp (((inner ℝ ((w v - w u) -
        ∫ r in Set.Ioc u v, driftProcess f hf w r) θ : ℝ) : ℂ) * Complex.I)
        ∂(endpointTilt ι f) =
      (∫ w, (G w : ℂ) ∂(endpointTilt ι f)) *
        Complex.exp (-((((v : ℝ) - u) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  obtain ⟨M, hM⟩ := hGb
  let := hf.isProbabilityMeasure_endpointTilt (ι := ι)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨C, hC⟩ := telescoping_bound hf hB hu huv hv hG hM₀ hM θ
  have hlim := tendsto_integral_of_dominated_convergence (μ := endpointTilt ι f)
    (F := fun n => gridTest hf huv G θ n (n + 1))
    (f := fun w => (G w : ℂ) * phase
      (inner ℝ (w v - w u - ∫ r in Set.Ioc u v, driftProcess f hf w r) θ))
    (fun _ => M)
    (fun n => ((measurable_gridTest hf hu huv hv hG θ n (n + 1)).mono
      ((wienerFiltration ι).le _) le_rfl).aestronglyMeasurable)
    (integrable_const M) (fun n => ae_of_all _ fun w =>
      (norm_gridTest hf huv G θ n (n + 1) w).trans_le (hM w)) (ae_of_all _ fun w => by
      have hcont := (continuousOn_driftProcess hf w).mono
        (fun r hr => mem_unitInterval_Ioo_iff.2
          ⟨hu.trans_le hr.1, lt_of_le_of_lt hr.2 hv⟩ : Icc u v ⊆ Ioo 0 1)
      have hsum := tendsto_driftSum huv hcont
      have hin := (tendsto_const_nhds (x := w v - w u)).sub hsum
      have hi := hin.inner (𝕜 := ℝ) (tendsto_const_nhds (x := θ))
      simpa only [gridTest, grid_last, Function.comp_apply] using
        (tendsto_const_nhds (x := (G w : ℂ))).mul (continuous_phase.continuousAt.tendsto.comp hi))
  have hq : Tendsto (fun n => ∫ w, gridTest hf huv G θ n (n + 1) w ∂(endpointTilt ι f)) atTop
      (𝓝 ((∫ w, (G w : ℂ) ∂(endpointTilt ι f)) * gaussianFactor θ ((v : ℝ) - u))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    have hzero := (tendsto_mesh u v).sqrt.const_mul (M * C * ((v : ℝ) - u))
    rw [Real.sqrt_zero, mul_zero] at hzero
    exact tendsto_const_nhds.squeeze hzero (fun _ => norm_nonneg _) hC
  simpa only [phase, gaussianFactor, Complex.ofReal_exp, Complex.ofReal_neg] using
    tendsto_nhds_unique hlim hq

end QD.FollmerDrift.Lit.Foellmer
