module

public import QD.Statements.Background.SchattenInequalities
public import QD.Statements.M2.M2Interp
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QD.Lib.Displacement

/-!
# Proof of lemma 6.4: interpolation of displacements

Paper proof. A multiplier `φ((x - y)/b)` with `φ ∈ C_c^∞` is an integral of
multiplications by diagonal unitaries, hence bounded in every unitarily invariant seminorm; a dyadic decomposition and
division by `(xᵢ - yᵢ)^q` give the two-term bound, which is then balanced in `b`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ContDiff RealInnerProductSpace

open MeasureTheory Filter Topology

open QD.Lib

namespace QD.M2Interp

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Entrywise multiplication of `Z` by the weights `w`. -/
def mult (w : m → n → ℂ) (Z : Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun p r => w p r * Z p r

/-- A seminorm which does not increase under multiplication by contractions on both sides. -/
def IsContractive (N : Seminorm ℂ (Matrix m n ℂ)) : Prop :=
  ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ) (Z : Matrix m n ℂ), ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → N (A * Z * B) ≤ N Z

lemma norm_diagonal_le_one {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖Matrix.diagonal v‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hv

lemma isContractive_opNorm : IsContractive (normSeminorm ℂ (Matrix m n ℂ)) := by
  intro A B Z hA hB
  change ‖A * Z * B‖ ≤ ‖Z‖
  calc ‖A * Z * B‖ ≤ ‖A * Z‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ * ‖Z‖ * ‖B‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖Z‖ * 1 := by gcongr
    _ = ‖Z‖ := by ring

lemma exists_schattenSeminorm (hS : SchattenInequalities.Stmt) {p : ℝ} (hp : 1 ≤ p) :
    ∃ N : Seminorm ℂ (Matrix m n ℂ), (∀ Z, N Z = schattenNorm p Z) ∧ IsContractive N := by
  obtain ⟨hadd, -, -, -, -, hl, -, hop⟩ := hS m m n
  obtain ⟨-, -, -, -, -, -, hr, -⟩ := hS m n n
  have hnn : ∀ Z : Matrix m n ℂ, 0 ≤ schattenNorm p Z := fun Z => (norm_nonneg Z).trans (hop p hp Z)
  have hzero : schattenNorm p (0 : Matrix m n ℂ) = 0 := by
    have h := hl p hp 0 0
    rw [Matrix.zero_mul, norm_zero, zero_mul] at h
    exact le_antisymm h (hnn 0)
  have hsmul : ∀ (c : ℂ) (Z : Matrix m n ℂ), schattenNorm p (c • Z) ≤ ‖c‖ * schattenNorm p Z := by
    intro c Z
    have h := hl p hp (Matrix.diagonal fun _ => c) Z
    have hc : (Matrix.diagonal fun _ : m => c) * Z = c • Z := by
      ext a b
      simp [Matrix.diagonal_mul]
    rw [hc, Matrix.l2_opNorm_diagonal] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (hnn Z))
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun _ => le_rfl
  refine ⟨Seminorm.ofSMulLE (schattenNorm p) hzero (hadd p hp) hsmul, fun _ => rfl, ?_⟩
  intro A B Z hA hB
  change schattenNorm p (A * Z * B) ≤ schattenNorm p Z
  calc schattenNorm p (A * Z * B) ≤ schattenNorm p (A * Z) * ‖B‖ := hr p hp _ _
    _ ≤ (‖A‖ * schattenNorm p Z) * ‖B‖ := by gcongr; exact hl p hp _ _
    _ ≤ (1 * schattenNorm p Z) * 1 := by
      have := hnn Z
      gcongr
    _ = schattenNorm p Z := by ring

omit [DecidableEq m] in
/-- A seminorm on matrices passes under the integral sign. -/
lemma seminorm_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (N : Seminorm ℂ (Matrix m n ℂ))
    {f : α → Matrix m n ℂ} (hf : Integrable f μ) {g : α → ℝ} (hg : Integrable g μ) (hfg : ∀ a, N (f a) ≤ g a) :
    N (∫ a, f a ∂μ) ≤ ∫ a, g a ∂μ := by
  set v := ∫ a, f a ∂μ with hv
  have hex : ∃ l : Matrix m n ℂ →ₗ[ℝ] ℝ, l v = N v ∧ ∀ x, l x ≤ N x := by
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0], fun x => apply_nonneg N x⟩
    have hsm : ∀ (c : ℝ) (x : Matrix m n ℂ), N (c • x) = |c| * N x := by
      intro c x
      rw [← Complex.coe_smul, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨l, hl, hle⟩ := exists_extension_of_le_sublinear
      (LinearPMap.mkSpanSingleton (K := ℝ) v (N v) hv0) N
      (fun c hc x => by rw [hsm, abs_of_pos hc]) (fun x y => map_add_le_add N x y) (by
        rintro ⟨x, hx⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [LinearPMap.mkSpanSingleton'_apply, hsm, RingHom.id_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg N v))
    refine ⟨l, ?_, hle⟩
    have h := hl ⟨v, Submodule.mem_span_singleton_self v⟩
    exact h.trans (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  obtain ⟨l, hlv, hle⟩ := hex
  have h1 : l v = ∫ a, l (f a) ∂μ := (l.toContinuousLinearMap.integral_comp_comm hf).symm
  rw [← hlv, h1]
  exact integral_mono (l.toContinuousLinearMap.integrable_comp hf) hg fun a => (hle _).trans (hfg a)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The multiplier `φ((v₁ p - v₂ r)/b)` is bounded, uniformly in everything but `φ`. -/
lemma exists_multiplier_bound {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (N : Seminorm ℂ (Matrix m n ℂ)), IsContractive N → ∀ (v₁ : m → E) (v₂ : n → E) (b : ℝ) (Z : Matrix m n ℂ),
      N (mult (fun p r => φ (b⁻¹ • (v₁ p - v₂ r))) Z) ≤ C * N Z := by
  set f : SchwartzMap E ℂ := hc.toSchwartzMap hφ with hf
  set g : SchwartzMap E ℂ := FourierTransform.fourier f with hg
  have hgint : Integrable (g : E → ℂ) := g.integrable
  refine ⟨∫ ξ, ‖g ξ‖, integral_nonneg fun _ => norm_nonneg _, ?_⟩
  intro m n _ _ _ _ N hN v₁ v₂ b Z
  have hinv : ∀ x : E, φ x = ∫ ξ, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * g ξ := by
    intro x
    have hcoe : FourierTransform.fourier (f : E → ℂ) = (g : E → ℂ) := by rw [hg, SchwartzMap.fourier_coe]
    have h := congrFun (Continuous.fourierInv_fourier_eq (f := (f : E → ℂ)) f.continuous f.integrable
      (by rw [hcoe]; exact hgint)) x
    rw [hcoe, Real.fourierInv_eq] at h
    exact h.symm
  let D₁ : E → Matrix m m ℂ := fun ξ => Matrix.diagonal fun p => (Real.fourierChar ⟪ξ, b⁻¹ • v₁ p⟫ : ℂ)
  let D₂ : E → Matrix n n ℂ := fun ξ => Matrix.diagonal fun r => (Real.fourierChar (-⟪ξ, b⁻¹ • v₂ r⟫) : ℂ)
  have hD₁ : ∀ ξ, ‖D₁ ξ‖ ≤ 1 := fun ξ => norm_diagonal_le_one fun _ => (Circle.norm_coe _).le
  have hD₂ : ∀ ξ, ‖D₂ ξ‖ ≤ 1 := fun ξ => norm_diagonal_le_one fun _ => (Circle.norm_coe _).le
  let F : E → Matrix m n ℂ := fun ξ => g ξ • (D₁ ξ * Z * D₂ ξ)
  have hchar : Continuous fun t : ℝ => (Real.fourierChar t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  have hFcont : Continuous F := by
    have h1 : Continuous D₁ := Continuous.matrix_diagonal <| continuous_pi fun p =>
      hchar.comp (continuous_id.inner continuous_const)
    have h2 : Continuous D₂ := Continuous.matrix_diagonal <| continuous_pi fun r =>
      hchar.comp (continuous_id.inner continuous_const).neg
    exact g.continuous.smul ((h1.matrix_mul continuous_const).matrix_mul h2)
  have hFint : Integrable F := by
    refine (hgint.norm.mul_const ‖Z‖).mono' hFcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (isContractive_opNorm _ _ Z (hD₁ ξ) (hD₂ ξ)) (norm_nonneg _)
  have hrep : mult (fun p r => φ (b⁻¹ • (v₁ p - v₂ r))) Z = ∫ ξ, F ξ := by
    ext p r
    have h := ((Matrix.entryLinearMap ℂ ℂ p r).toContinuousLinearMap.integral_comp_comm hFint).symm
    change _ = (Matrix.entryLinearMap ℂ ℂ p r).toContinuousLinearMap (∫ ξ, F ξ)
    rw [h]
    change φ (b⁻¹ • (v₁ p - v₂ r)) * Z p r = ∫ ξ, F ξ p r
    rw [hinv, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have he : (Real.fourierChar ⟪ξ, b⁻¹ • (v₁ p - v₂ r)⟫ : ℂ) =
        Real.fourierChar ⟪ξ, b⁻¹ • v₁ p⟫ * Real.fourierChar (-⟪ξ, b⁻¹ • v₂ r⟫) := by
      rw [smul_sub, inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
    simp only [F, D₁, D₂, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, he]
    ring
  rw [hrep, ← integral_mul_const]
  refine seminorm_integral_le N hFint (hgint.norm.mul_const _) fun ξ => ?_
  rw [map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hN _ _ Z (hD₁ ξ) (hD₂ ξ)) (norm_nonneg _)

/-- A smooth function vanishing near `0` may be divided by a smooth function vanishing only at `0`. -/
lemma contDiff_div_of_eventually_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h0 : f =ᶠ[𝓝 0] 0) (hne : ∀ x, x ≠ 0 → g x ≠ 0) :
    ContDiff ℝ ∞ fun x => f x / g x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]
  · exact hf.contDiffAt.div hg.contDiffAt (hne x hx)

/-- A dyadic partition: `ψ` is a cutoff equal to one on the ball of radius `r`, and `ψ (x/2) - ψ x` are the annuli. -/
lemma sum_annuli {F : Type*} [AddCommGroup F] [Module ℝ F] (ψ : F → ℝ) (x : F) (J : ℕ) :
    ∑ j ∈ Finset.range J, (ψ ((2 : ℝ)⁻¹ • ((2 : ℝ) ^ j)⁻¹ • x) - ψ (((2 : ℝ) ^ j)⁻¹ • x)) =
      ψ (((2 : ℝ) ^ J)⁻¹ • x) - ψ x := by
  have h := Finset.sum_range_sub (fun j => ψ (((2 : ℝ) ^ j)⁻¹ • x)) J
  simp only [pow_zero, inv_one, one_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← mul_inv, ← pow_succ']

lemma exists_annulus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {r : ℝ}
    (hr : 0 < r) :
    ∃ ψ : F → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, ‖x‖ ≤ r → ψ x = 1) ∧
      (∀ x, 2 * r ≤ ‖x‖ → ψ x = 0) ∧
      ContDiff ℝ ∞ (fun x => ψ ((2 : ℝ)⁻¹ • x) - ψ x) ∧
      HasCompactSupport (fun x => ψ ((2 : ℝ)⁻¹ • x) - ψ x) ∧
      (fun x => ψ ((2 : ℝ)⁻¹ • x) - ψ x) =ᶠ[𝓝 0] 0 := by
  let β : ContDiffBump (0 : F) := ⟨r, 2 * r, hr, by linarith⟩
  have h1 : ∀ x : F, ‖x‖ ≤ r → β x = 1 := fun x hx =>
    β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
  refine ⟨β, β.contDiff, β.hasCompactSupport, h1, fun x hx => β.zero_of_le_dist (by rwa [dist_zero_right]),
    (β.contDiff.comp (contDiff_const_smul _)).sub β.contDiff,
    (β.hasCompactSupport.comp_smul (inv_ne_zero two_ne_zero)).sub β.hasCompactSupport, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : F) hr] with x hx
  rw [mem_closedBall_zero_iff] at hx
  have hx2 : ‖(2 : ℝ)⁻¹ • x‖ ≤ r := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith [norm_nonneg x]
  simp [h1 x hx, h1 _ hx2]

lemma sum_dyadic_le {b : ℝ} (hb : 0 < b) {s q : ℕ} (hsq : s < q) (J : ℕ) :
    ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j * b) ^ s / ((2 : ℝ) ^ j * b) ^ q ≤ 2 * (b ^ s / b ^ q) := by
  have h : ∀ j, ((2 : ℝ) ^ j * b) ^ s / ((2 : ℝ) ^ j * b) ^ q ≤ (1 / 2) ^ j * (b ^ s / b ^ q) := by
    intro j
    have h2 : ((2 : ℝ) ^ j) ^ s * 2 ^ j ≤ ((2 : ℝ) ^ j) ^ q := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (one_le_pow₀ one_le_two) hsq
    have h3 : ((2 : ℝ) ^ j) ^ s / ((2 : ℝ) ^ j) ^ q ≤ (1 / 2) ^ j := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact h2
    rw [mul_pow, mul_pow, mul_div_mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le J) (by positivity)

/-- Balancing the two terms in `b`, with limits if either quantity vanishes. -/
lemma le_of_forall_balance {L C X A : ℝ} {s q : ℕ} (hs : 0 < s) (hsq : s < q) (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hA : 0 ≤ A) (h : ∀ b : ℝ, 0 < b → L ≤ C * (b ^ s * X + b ^ s / b ^ q * A)) :
    L ≤ 2 * C * X ^ (1 - (s : ℝ) / q) * A ^ ((s : ℝ) / q) := by
  have hq : 0 < q := hs.trans hsq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set t : ℝ := (s : ℝ) / q with ht
  have ht0 : 0 < t := div_pos (by exact_mod_cast hs) hq'
  have ht1 : 0 < 1 - t := by
    have : t < 1 := (div_lt_one hq').2 (by exact_mod_cast hsq)
    linarith
  have hrhs : 0 ≤ 2 * C * X ^ (1 - t) * A ^ t := by positivity
  rcases hX.eq_or_lt with hX0 | hX0
  · refine le_trans ?_ hrhs
    have hlim : Tendsto (fun b : ℝ => C * A * (b ^ (q - s))⁻¹) atTop (𝓝 (C * A * 0)) :=
      (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hsq)).inv_tendsto_atTop.const_mul _
    rw [mul_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    refine (h b hb).trans_eq ?_
    rw [← hX0, pow_sub₀ b hb.ne' hsq.le]
    field_simp
    ring
  rcases hA.eq_or_lt with hA0 | hA0
  · refine le_trans ?_ hrhs
    have hlim : Tendsto (fun b : ℝ => C * X * b ^ s) (𝓝[>] 0) (𝓝 (C * X * 0 ^ s)) :=
      ((continuous_pow s).tendsto 0 |>.mono_left nhdsWithin_le_nhds).const_mul _
    rw [zero_pow hs.ne', mul_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    refine (h b hb).trans_eq ?_
    rw [← hA0]
    ring
  set b : ℝ := (A / X) ^ ((q : ℝ)⁻¹) with hb
  have hAX : 0 < A / X := div_pos hA0 hX0
  have hb0 : 0 < b := Real.rpow_pos_of_pos hAX _
  have hbq : b ^ q = A / X := Real.rpow_inv_natCast_pow hAX.le hq.ne'
  have hbs : b ^ s = (A / X) ^ t := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hAX.le, ht, inv_mul_eq_div]
  have hmain : b ^ s * X = X ^ (1 - t) * A ^ t := by
    rw [hbs, Real.div_rpow hA0.le hX0.le, Real.rpow_sub hX0, Real.rpow_one]
    ring
  have hsecond : b ^ s / b ^ q * A = b ^ s * X := by
    rw [hbq]
    field_simp
  refine (h b hb0).trans_eq ?_
  rw [hsecond, hmain]
  ring

/-- The monomial `x^k` on `ℝ³`. -/
def mon (k : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ i, x i ^ k i

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_mon (k : Fin 3 → ℕ) : ContDiff ℝ ∞ (mon k) :=
  contDiff_prod fun i _ => (contDiff_coord i).pow _

lemma mon_smul (k : Fin 3 → ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    mon k (R • x) = R ^ multiIndexAbs k * mon k x := by
  simp only [mon, multiIndexAbs, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- The two-term bound for one multi-index. -/
lemma exists_twoTerm {k : Fin 3 → ℕ} {q : ℕ} (hkq : multiIndexAbs k < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (N : Seminorm ℂ (Matrix m n ℂ)), IsContractive N →
      ∀ (v₁ : m → EuclideanSpace ℝ (Fin 3)) (v₂ : n → EuclideanSpace ℝ (Fin 3)) (Z : Matrix m n ℂ) (A : ℝ),
      (∀ i, N (mult (fun p r => ((v₁ p - v₂ r) i ^ q : ℝ)) Z) ≤ A) → ∀ b : ℝ, 0 < b →
      N (mult (fun p r => (mon k (v₁ p - v₂ r) : ℂ)) Z) ≤
        C * (b ^ multiIndexAbs k * N Z + b ^ multiIndexAbs k / b ^ q * A) := by
  obtain ⟨ψ, hψ, hψc, hψ1, -, hθ, hθc, hθ0⟩ :=
    exists_annulus (F := EuclideanSpace ℝ (Fin 3)) (r := 1) one_pos
  set θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ψ ((2 : ℝ)⁻¹ • x) - ψ x with hθdef
  set S : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∑ i, x i ^ (2 * q) with hSdef
  have hS : ∀ x, x ≠ 0 → S x ≠ 0 := by
    intro x hx h
    refine hx (PiLp.ext fun i => ?_)
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (even_two_mul q).pow_nonneg (x j)).1 h i
      (Finset.mem_univ i)
    exact eq_zero_of_pow_eq_zero h'
  set η : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i x => θ x * x i ^ q / S x with hηdef
  have hη : ∀ i, ContDiff ℝ ∞ (η i) := by
    intro i
    refine contDiff_div_of_eventually_zero (hθ.mul ((contDiff_coord i).pow _))
      (ContDiff.sum fun j _ => (contDiff_coord j).pow _) ?_ hS
    filter_upwards [hθ0] with x hx
    simp [hx]
  have hηc : ∀ i, HasCompactSupport (η i) := fun i =>
    hθc.mono fun x hx h => hx (by simp [hηdef, h])
  have hsum : ∀ x, θ x = ∑ i, η i x * x i ^ q := by
    intro x
    by_cases hx : x = 0
    · have h0 : θ x = 0 := by rw [hx]; exact hθ0.self_of_nhds
      simp [hηdef, h0]
    have : ∀ i, η i x * x i ^ q = θ x * x i ^ (2 * q) / S x := by
      intro i
      simp only [hηdef]
      ring
    simp only [this]
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self (hS x hx), mul_one]
  have hof : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  obtain ⟨C₀, hC₀, h0⟩ := exists_multiplier_bound (φ := fun x => ((mon k x * ψ x : ℝ) : ℂ))
    (hof.comp ((contDiff_mon k).mul hψ)) ((hψc.mul_left (f := mon k)).comp_left Complex.ofReal_zero)
  have hex := fun i => exists_multiplier_bound (φ := fun x => ((mon k x * η i x : ℝ) : ℂ))
    (hof.comp ((contDiff_mon k).mul (hη i))) (((hηc i).mul_left (f := mon k)).comp_left Complex.ofReal_zero)
  choose C₁ hC₁ h1 using hex
  have hC₁s : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ => hC₁ i
  refine ⟨C₀ + 2 * ∑ i, C₁ i, by positivity, ?_⟩
  intro m n _ _ _ _ N hN v₁ v₂ Z A hA b hb
  set s := multiIndexAbs k with hs
  have hA0 : 0 ≤ A := (apply_nonneg N _).trans (hA 0)
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (∑ p, ∑ r, ‖b⁻¹ • (v₁ p - v₂ r)‖) (one_lt_two (α := ℝ))
  set R : ℕ → ℝ := fun j => 2 ^ j * b with hR
  have hR0 : ∀ j, 0 < R j := fun j => by positivity
  have hdec : mult (fun p r => (mon k (v₁ p - v₂ r) : ℂ)) Z =
      ((b ^ s : ℝ) : ℂ) • mult (fun p r => ((mon k (b⁻¹ • (v₁ p - v₂ r)) * ψ (b⁻¹ • (v₁ p - v₂ r)) : ℝ) : ℂ)) Z +
      ∑ j ∈ Finset.range J, ∑ i, ((R j ^ s / R j ^ q : ℝ) : ℂ) •
        mult (fun p r => ((mon k ((R j)⁻¹ • (v₁ p - v₂ r)) * η i ((R j)⁻¹ • (v₁ p - v₂ r)) : ℝ) : ℂ))
          (mult (fun p r => ((v₁ p - v₂ r) i ^ q : ℝ)) Z) := by
    ext p r
    simp only [mult, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    set d := v₁ p - v₂ r with hd
    set x := b⁻¹ • d with hx
    have hxJ : ‖x‖ ≤ 2 ^ J := by
      refine le_trans ?_ hJ.le
      refine le_trans ?_ (Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun r' _ => norm_nonneg _)
        (Finset.mem_univ p))
      exact Finset.single_le_sum (f := fun r' => ‖b⁻¹ • (v₁ p - v₂ r')‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ r)
    have hone : ψ x + ∑ j ∈ Finset.range J, θ (((2 : ℝ) ^ j)⁻¹ • x) = 1 := by
      rw [sum_annuli ψ x J, add_sub_cancel]
      refine hψ1 _ ?_
      rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hxJ
    have hmon : ∀ c : ℝ, 0 < c → mon k d = c ^ s * mon k (c⁻¹ • d) := by
      intro c hc
      rw [hs, ← mon_smul, smul_inv_smul₀ hc.ne']
    have hterm : ∀ j, mon k d * θ (((2 : ℝ) ^ j)⁻¹ • x) =
        ∑ i, R j ^ s / R j ^ q * (mon k ((R j)⁻¹ • d) * η i ((R j)⁻¹ • d)) * d i ^ q := by
      intro j
      have hy : ((2 : ℝ) ^ j)⁻¹ • x = (R j)⁻¹ • d := by
        rw [hx, smul_smul, ← mul_inv]
      rw [hy, hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmon _ (hR0 j), PiLp.smul_apply, smul_eq_mul]
      simp only [hR]
      ring
    have hreal : mon k d = b ^ s * (mon k x * ψ x) +
        ∑ j ∈ Finset.range J, ∑ i, R j ^ s / R j ^ q * (mon k ((R j)⁻¹ • d) * η i ((R j)⁻¹ • d)) * d i ^ q := by
      simp only [← hterm]
      rw [← Finset.mul_sum, ← mul_assoc, ← hmon b hb, ← mul_add, hone, mul_one]
    conv_lhs => rw [hreal]
    push_cast
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ W : Matrix m n ℂ, N ((c : ℂ) • W) = c * N W := by
    intro c hc W
    rw [map_smul_eq_mul, Complex.norm_of_nonneg hc]
  have hfirst : N (((b ^ s : ℝ) : ℂ) • mult (fun p r =>
      ((mon k (b⁻¹ • (v₁ p - v₂ r)) * ψ (b⁻¹ • (v₁ p - v₂ r)) : ℝ) : ℂ)) Z) ≤ b ^ s * (C₀ * N Z) := by
    rw [hsm _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (h0 m n N hN v₁ v₂ b Z) (by positivity)
  have hrest : ∀ j, N (∑ i, ((R j ^ s / R j ^ q : ℝ) : ℂ) •
      mult (fun p r => ((mon k ((R j)⁻¹ • (v₁ p - v₂ r)) * η i ((R j)⁻¹ • (v₁ p - v₂ r)) : ℝ) : ℂ))
        (mult (fun p r => ((v₁ p - v₂ r) i ^ q : ℝ)) Z)) ≤ R j ^ s / R j ^ q * ((∑ i, C₁ i) * A) := by
    intro j
    have := hR0 j
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hsm _ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (h1 i m n N hN v₁ v₂ (R j) _).trans (mul_le_mul_of_nonneg_left (hA i) (hC₁ i))
  rw [hdec]
  refine (map_add_le_add N _ _).trans ?_
  have htail := (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) (Finset.range J) _).trans
    (Finset.sum_le_sum fun j _ => hrest j)
  rw [← Finset.sum_mul] at htail
  have hgeo := htail.trans (mul_le_mul_of_nonneg_right (sum_dyadic_le hb hkq J) (mul_nonneg hC₁s hA0))
  refine (add_le_add hfirst hgeo).trans ?_
  have hNZ := apply_nonneg N Z
  have h2 : 0 ≤ C₀ * (b ^ s / b ^ q * A) := by positivity
  have h3 : 0 ≤ 2 * (∑ i, C₁ i) * (b ^ s * N Z) := by positivity
  linear_combination h2 + h3

/-- The separation bound in the single coordinate `t`. -/
lemma exists_separation {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (N : Seminorm ℂ (Matrix m n ℂ)), IsContractive N → ∀ (t₁ : m → ℝ) (t₂ : n → ℝ) (S : m → Prop) (T : n → Prop)
      [DecidablePred S] [DecidablePred T] (Z : Matrix m n ℂ) (b : ℝ), 0 < b →
      (∀ p r, S p → T r → b ≤ |t₁ p - t₂ r|) →
      N (Matrix.of fun p r => if S p ∧ T r then Z p r else 0) ≤
        C * b ^ (-(q : ℝ)) * N (mult (fun p r => ((t₁ p - t₂ r) ^ q : ℝ)) Z) := by
  obtain ⟨ρ, -, -, hρ1, hρ0, hθ, hθc, hθ0⟩ := exists_annulus (F := ℝ) (r := 1 / 2) (by norm_num)
  set θ : ℝ → ℝ := fun x => ρ ((2 : ℝ)⁻¹ • x) - ρ x with hθdef
  set η : ℝ → ℝ := fun x => θ x / x ^ q with hηdef
  have hη : ContDiff ℝ ∞ η :=
    contDiff_div_of_eventually_zero hθ (contDiff_id.pow q) hθ0 fun x hx => pow_ne_zero _ hx
  have hηc : HasCompactSupport η := hθc.mono fun x hx h => hx (by simp [hηdef, h])
  have hsum : ∀ x, θ x = η x * x ^ q := by
    intro x
    by_cases hx : x = 0
    · have h0 : θ x = 0 := by rw [hx]; exact hθ0.self_of_nhds
      simp [hηdef, h0]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hx)).symm
  obtain ⟨C₁, hC₁, h1⟩ := exists_multiplier_bound (φ := fun x => (η x : ℂ))
    ((show ContDiff ℝ ∞ ((↑) : ℝ → ℂ) from Complex.ofRealCLM.contDiff).comp hη)
    (hηc.comp_left Complex.ofReal_zero)
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro m n _ _ _ _ N hN t₁ t₂ S T _ _ Z b hb hsep
  set W : Matrix m n ℂ := Matrix.of fun p r => if S p ∧ T r then Z p r else 0 with hW
  set Y : Matrix m n ℂ := mult (fun p r => ((t₁ p - t₂ r) ^ q : ℝ)) Z with hY
  set R : ℕ → ℝ := fun j => 2 ^ j * b with hR
  have hR0 : ∀ j, 0 < R j := fun j => by positivity
  have hWY : N (mult (fun p r => ((t₁ p - t₂ r) ^ q : ℝ)) W) ≤ N Y := by
    have heq : mult (fun p r => ((t₁ p - t₂ r) ^ q : ℝ)) W =
        Matrix.diagonal (fun p => if S p then (1 : ℂ) else 0) * Y *
          Matrix.diagonal (fun r => if T r then (1 : ℂ) else 0) := by
      ext p r
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hp : S p <;> by_cases hr : T r <;> simp [mult, hW, hY, hp, hr]
    rw [heq]
    refine hN _ _ _ (norm_diagonal_le_one fun p => ?_) (norm_diagonal_le_one fun r => ?_)
    · split <;> simp
    · split <;> simp
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * ∑ p, ∑ r, |b⁻¹ * (t₁ p - t₂ r)|) (one_lt_two (α := ℝ))
  have hdec : W = ∑ j ∈ Finset.range J, ((R j ^ 0 / R j ^ q : ℝ) : ℂ) •
      mult (fun p r => (η ((R j)⁻¹ • (t₁ p - t₂ r)) : ℂ)) (mult (fun p r => ((t₁ p - t₂ r) ^ q : ℝ)) W) := by
    ext p r
    simp only [mult, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases h : S p ∧ T r
    swap
    · simp [hW, h]
    set d := t₁ p - t₂ r with hd
    set x := b⁻¹ * d with hx
    have hx1 : 1 ≤ |x| := by
      rw [hx, abs_mul, abs_inv, abs_of_pos hb, le_inv_mul_iff₀ hb, mul_one]
      exact hsep p r h.1 h.2
    have hxJ : 2 * |x| ≤ 2 ^ J := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) hJ.le
      refine le_trans ?_ (Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun r' _ => abs_nonneg _)
        (Finset.mem_univ p))
      exact Finset.single_le_sum (f := fun r' => |b⁻¹ * (t₁ p - t₂ r')|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ r)
    have hone : ∑ j ∈ Finset.range J, θ (((2 : ℝ) ^ j)⁻¹ • x) = 1 := by
      rw [sum_annuli ρ x J, hρ1, hρ0, sub_zero]
      · rw [Real.norm_eq_abs]
        linarith
      · rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat, Real.norm_eq_abs, inv_mul_le_iff₀ (by positivity)]
        linarith
    have hreal : ∑ j ∈ Finset.range J, R j ^ 0 / R j ^ q * η ((R j)⁻¹ • d) * d ^ q = 1 := by
      rw [← hone]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hy : ((2 : ℝ) ^ j)⁻¹ • x = (R j)⁻¹ • d := by
        rw [hx, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv]
      rw [hy, hsum, smul_eq_mul]
      simp only [hR]
      ring_nf
    calc W p r = ((∑ j ∈ Finset.range J, R j ^ 0 / R j ^ q * η ((R j)⁻¹ • d) * d ^ q : ℝ) : ℂ) * W p r := by
          rw [hreal, Complex.ofReal_one, one_mul]
      _ = _ := by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          ring_nf
  have hbound : ∀ j, N (((R j ^ 0 / R j ^ q : ℝ) : ℂ) • mult (fun p r => (η ((R j)⁻¹ • (t₁ p - t₂ r)) : ℂ))
      (mult (fun p r => ((t₁ p - t₂ r) ^ q : ℝ)) W)) ≤ R j ^ 0 / R j ^ q * (C₁ * N Y) := by
    intro j
    have := hR0 j
    have h0 : 0 ≤ R j ^ 0 / R j ^ q := by positivity
    rw [map_smul_eq_mul, Complex.norm_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    exact (h1 m n N hN t₁ t₂ (R j) _).trans (mul_le_mul_of_nonneg_left hWY hC₁)
  have htail := (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) (Finset.range J) _).trans
    (Finset.sum_le_sum fun j _ => hbound j)
  rw [← hdec, ← Finset.sum_mul] at htail
  have hNY := apply_nonneg N Y
  refine htail.trans ((mul_le_mul_of_nonneg_right (sum_dyadic_le hb (s := 0) hq J)
    (mul_nonneg hC₁ hNY)).trans_eq ?_)
  rw [Real.rpow_neg hb.le, Real.rpow_natCast]
  ring

/-- Lemma 6.4 from the Schatten inequalities. -/
theorem proof : QD.SchattenInequalities.Stmt → QD.M2Interp.Stmt := by
  intro hSch q hq
  set K : Finset (Fin 3 → ℕ) := (Fintype.piFinset fun _ => Finset.range q).filter fun k => multiIndexAbs k < q
    with hK
  have htwo : ∀ k : K, _ := fun k => exists_twoTerm (k := k.1) (q := q) (Finset.mem_filter.1 k.2).2
  choose C₁ hC₁ h1 using htwo
  obtain ⟨C₂, hC₂, h2⟩ := exists_separation hq
  have hsum : 0 ≤ ∑ k, C₁ k := Finset.sum_nonneg fun k _ => hC₁ k
  set C := 2 * ∑ k, C₁ k + C₂ + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro m n _ _ _ _ π₁ π₂ Z
  let v₁ : m → EuclideanSpace ℝ (Fin 3) := fun p => WithLp.toLp 2 fun i => (π₁ p i : ℝ)
  let v₂ : n → EuclideanSpace ℝ (Fin 3) := fun r => WithLp.toLp 2 fun i => (π₂ r i : ℝ)
  have hcoord : ∀ p r i, (v₁ p - v₂ r) i = (((π₁ p - π₂ r) i : ℤ) : ℝ) := by
    intro p r i
    simp [v₁, v₂]
  have hmono : ∀ (k : Fin 3 → ℕ),
      (Matrix.of fun p r => (displacementMonomial k (π₁ p - π₂ r) : ℂ) * Z p r) =
        mult (fun p r => (mon k (v₁ p - v₂ r) : ℂ)) Z := by
    intro k
    ext p r
    simp only [mult, mon, displacementMonomial, Matrix.of_apply, hcoord]
    push_cast
    rfl
  have hsingle : ∀ (i : Fin 3),
      (Matrix.of fun p r => (displacementMonomial (Pi.single i q) (π₁ p - π₂ r) : ℂ) * Z p r) =
        mult (fun p r => ((v₁ p - v₂ r) i ^ q : ℝ)) Z := by
    intro i
    ext p r
    simp only [mult, Matrix.of_apply, displacementMonomial_single, hcoord]
    push_cast
    rfl
  -- the two displays for one contractive seminorm
  have hinterp : ∀ N : Seminorm ℂ (Matrix m n ℂ), IsContractive N → ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k →
      multiIndexAbs k < q →
      N (Matrix.of fun p r => (displacementMonomial k (π₁ p - π₂ r) : ℂ) * Z p r) ≤
        C * N Z ^ (1 - (multiIndexAbs k : ℝ) / q) *
          (max (max (N (Matrix.of fun p r => (displacementMonomial (Pi.single 0 q) (π₁ p - π₂ r) : ℂ) * Z p r))
                    (N (Matrix.of fun p r => (displacementMonomial (Pi.single 1 q) (π₁ p - π₂ r) : ℂ) * Z p r)))
                (N (Matrix.of fun p r => (displacementMonomial (Pi.single 2 q) (π₁ p - π₂ r) : ℂ) * Z p r))) ^
            ((multiIndexAbs k : ℝ) / q) := by
    intro N hN k hk0 hkq
    have hkK : k ∈ K := by
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_, hkq⟩
      exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hkq
    rw [hmono, hsingle, hsingle, hsingle]
    set A := max (max (N (mult (fun p r => ((v₁ p - v₂ r) 0 ^ q : ℝ)) Z))
      (N (mult (fun p r => ((v₁ p - v₂ r) 1 ^ q : ℝ)) Z)))
      (N (mult (fun p r => ((v₁ p - v₂ r) 2 ^ q : ℝ)) Z)) with hAdef
    have hA : ∀ i : Fin 3, N (mult (fun p r => ((v₁ p - v₂ r) i ^ q : ℝ)) Z) ≤ A := by
      intro i
      fin_cases i
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_right _ _
    have hA0 : 0 ≤ A := (apply_nonneg N _).trans (hA 0)
    have hbal := le_of_forall_balance hk0 hkq (hC₁ ⟨k, hkK⟩) (apply_nonneg N Z) hA0
      (h1 ⟨k, hkK⟩ m n N hN v₁ v₂ Z A hA)
    refine hbal.trans ?_
    have hle : C₁ ⟨k, hkK⟩ ≤ ∑ k, C₁ k :=
      Finset.single_le_sum (fun k _ => hC₁ k) (Finset.mem_univ _)
    have hCle : 2 * C₁ ⟨k, hkK⟩ ≤ C := by linarith
    have hNZ := apply_nonneg N Z
    gcongr
  have hsepar : ∀ N : Seminorm ℂ (Matrix m n ℂ), IsContractive N → ∀ (Q Q' : Finset (Fin 3 → ℤ)) (i : Fin 3)
      (b : ℝ), 0 < b → (∀ x ∈ Q, ∀ y ∈ Q', b ≤ |((x i - y i : ℤ) : ℝ)|) →
      N (Matrix.of fun p r => if π₁ p ∈ Q ∧ π₂ r ∈ Q' then Z p r else 0) ≤
        C * b ^ (-(q : ℝ)) *
          N (Matrix.of fun p r => (displacementMonomial (Pi.single i q) (π₁ p - π₂ r) : ℂ) * Z p r) := by
    intro N hN Q Q' i b hb hsep
    have h := h2 m n N hN (fun p => (π₁ p i : ℝ)) (fun r => (π₂ r i : ℝ)) (fun p => π₁ p ∈ Q)
      (fun r => π₂ r ∈ Q') Z b hb (fun p r hp hr => by simpa using hsep _ hp _ hr)
    have heq : (Matrix.of fun p r => (displacementMonomial (Pi.single i q) (π₁ p - π₂ r) : ℂ) * Z p r) =
        mult (fun p r => (((π₁ p i : ℝ) - (π₂ r i : ℝ)) ^ q : ℝ)) Z := by
      ext p r
      simp only [mult, Matrix.of_apply, displacementMonomial_single, Pi.sub_apply]
      push_cast
      rfl
    rw [heq]
    refine h.trans ?_
    have hCle : C₂ ≤ C := by linarith
    have := apply_nonneg N (mult (fun p r => (((π₁ p i : ℝ) - (π₂ r i : ℝ)) ^ q : ℝ)) Z)
    gcongr
  refine ⟨hinterp _ isContractive_opNorm, fun p hp => ?_, fun Q Q' i b _ _ hb hsep =>
    ⟨hsepar _ isContractive_opNorm Q Q' i b hb hsep, fun p hp => ?_⟩⟩
  · obtain ⟨N, hN, hNc⟩ := exists_schattenSeminorm (m := m) (n := n) hSch hp
    simp only [← hN]
    exact hinterp N hNc
  · obtain ⟨N, hN, hNc⟩ := exists_schattenSeminorm (m := m) (n := n) hSch hp
    simp only [← hN]
    exact hsepar N hNc Q Q' i b hb hsep

end QD.M2Interp
