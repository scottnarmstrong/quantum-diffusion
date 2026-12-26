module

public import QD.Statements.M3.M3Separated
public import QD.Lib.Semicircle
public import QD.Lib.Walk

/-!
# Library: the walk kernel at every time `t < 1 + η` and its moments
-/

/-!
## The walk kernel `K_t = (λ - tS)⁻¹` at every time `t < 1 + η`

The scalar `λ = |m|⁻² = 1 + η/|Im m| ≥ 1 + η` gives `‖K_t‖ ≤ (λ - t)⁻¹ ≤ h²` for `0 ≤ t < 1 + η`. For `1 < t < 1 + η` the kernel is a
rescaled kernel at time one, `K_t = t⁻¹ K_1(m')` with `m' = msc(E + iη')`, `|m'|⁻² = λ/t`, `0 < η' ≤ η` and `η'⁻¹ ≤ C h²`; this
reduces the walk moments (7.45) at such times to the case `s = 1` of `QD.M3Separated.Stmt`.
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.Moment

/-- `h² = (τ + η)⁻¹` for `τ + η > 0`. -/
lemma heightLength_sq {τ η : ℝ} (h : 0 < τ + η) : heightLength τ η ^ 2 = (τ + η)⁻¹ := by
  rw [heightLength, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num [Real.rpow_neg_one]

lemma heightLength_pos {τ η : ℝ} (h : 0 < τ + η) : 0 < heightLength τ η :=
  Real.rpow_pos_of_pos h _

/-- The semicircle value of the statements, at the upper parameter `E + iη`. -/
noncomputable def mval (E η : ℝ) : ℂ :=
  if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E

lemma mval_eq (E η : ℝ) : mval E η = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E := by
  unfold mval
  rfl

/-- The scalar facts: `m` solves the semicircle equation, `Im m > 0`, `‖m‖ ≤ 1`, `|m|⁻² = 1 + η/Im m` and
`(Im m)² ≥ (4 - A²)/64`. -/
lemma mval_facts {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    mval E η * mval E η + (⟨E, η⟩ : ℂ) * mval E η + 1 = 0 ∧ 0 < (mval E η).im ∧ ‖mval E η‖ ≤ 1 ∧
      (‖mval E η‖ ^ 2)⁻¹ = 1 + η / (mval E η).im ∧ (4 - A ^ 2) / 64 ≤ (mval E η).im ^ 2 := by
  have hE2 : |E| < 2 := hE.trans_lt hA
  obtain ⟨hroot, hsign, hne, hpos⟩ := QD.Lib.Semicircle.param_root hE2 hη true ⟨E, η⟩ (mval E η)
    (by simp) (by simp [mval])
  simp only [ite_true] at hpos
  have hb := QD.Lib.Semicircle.root_bounds hroot (A := A) (by simpa using hE) hA
    (by simpa [abs_of_nonneg hη] using hη1) hsign hne
  refine ⟨hroot, hpos, hb.1, ?_, hb.2.2⟩
  rw [hb.2.1]
  simp [abs_of_nonneg hη, abs_of_pos hpos]

/-- `λ = (m m̄)⁻¹ = |m|⁻²`, a real number. -/
lemma walkLambda_conj (m : ℂ) : walkLambda m (conj m) = (((‖m‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- `λ ≥ 1 + η`. -/
lemma one_add_le_lam {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    1 + η ≤ (‖mval E η‖ ^ 2)⁻¹ := by
  obtain ⟨-, hpos, hm1, hlam, -⟩ := mval_facts hE hA hη hη1
  rw [hlam]
  have him : (mval E η).im ≤ 1 := (Complex.im_le_norm _).trans hm1
  have : η ≤ η / (mval E η).im := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The walk matrix has norm at most one. -/
lemma norm_cplx_walkMatrix_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    ‖cplx (walkMatrix c Λ)‖ ≤ 1 :=
  QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ QD.Lib.Walk.walkMatrix_symm
    (QD.Lib.Walk.walkMatrix_nonneg hc hdeg) QD.Lib.Walk.walkMatrix_row_sum

/-- `‖(λ - tS)⁻¹‖ ≤ (λ - t)⁻¹` and invertibility, for real `0 ≤ t < λ`. -/
lemma walkKernel_bound {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {lam t : ℝ}
    (ht : 0 ≤ t) (hlt : t < lam) :
    IsUnit ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ)) ∧
      ‖((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ))⁻¹‖ ≤ (lam - t)⁻¹ := by
  have hS := norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg
  have hA : ‖(t : ℂ) • cplx (walkMatrix c Λ)‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hS
  have hlam : ‖(lam : ℂ)‖ = lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht.trans_lt hlt)]
  have := QD.Lib.Walk.isUnit_and_norm_inv_le hA (by rw [hlam]; exact hlt)
  rwa [hlam] at this

/-- `‖K_t‖ ≤ h²` for `0 ≤ t < 1 + η` (and `K_t` is a genuine inverse). -/
lemma walkKernel_norm_le {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 ≤ η) (hη1 : η ≤ 1) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) (hlt : 0 < 1 - t + η) :
    IsUnit (walkLambda (mval E η) (conj (mval E η)) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ)) ∧
      ‖walkKernel (walkMatrix c Λ) t (mval E η) (conj (mval E η))‖ ≤ heightLength (1 - t) η ^ 2 := by
  have hlam := one_add_le_lam hE hA hη hη1
  have hb := walkKernel_bound (Λ := Λ) hc hdeg ht (show t < (‖mval E η‖ ^ 2)⁻¹ by linarith)
  rw [walkKernel, walkLambda_conj]
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [heightLength_sq hlt]
  exact inv_anti₀ hlt (by linarith)

/-- Displacement commutes with scalars. -/
lemma siteDisplace_smul (k : Fin 3 → ℕ) (a : ℂ) (Z : Matrix Λ Λ ℂ) :
    siteDisplace k (a • Z) = a • siteDisplace k Z := by
  ext x y
  simp only [siteDisplace, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The coordinates of a root `m = x + iy` of `m² + (E + iη) m + 1 = 0`: `E N = -x (N + 1)` and `η N = y (1 - N)`,
`N = x² + y²`. -/
lemma root_coords {E η : ℝ} {m : ℂ} (hroot : m * m + (⟨E, η⟩ : ℂ) * m + 1 = 0) :
    E * (m.re ^ 2 + m.im ^ 2) = -(m.re * (m.re ^ 2 + m.im ^ 2 + 1)) ∧
      η * (m.re ^ 2 + m.im ^ 2) = m.im * (1 - (m.re ^ 2 + m.im ^ 2)) := by
  have hre : m.re * m.re - m.im * m.im + (E * m.re - η * m.im) + 1 = 0 := by
    have h := congrArg Complex.re hroot
    simpa using h
  have him : m.re * m.im + m.im * m.re + (E * m.im + η * m.re) = 0 := by
    have h := congrArg Complex.im hroot
    simpa using h
  constructor
  · linear_combination m.re * hre + m.im * him
  · linear_combination (-m.im) * hre + m.re * him

/-- `G(N) = η²` in polynomial form: `η² N (1 + N)² = ((1 + N)² - E² N)(1 - N)²`, `N = x² + y²`. -/
lemma eta_sq_poly {E η x y N : ℝ} (hN : N = x ^ 2 + y ^ 2) (hEN : E * N = -(x * (N + 1)))
    (hηN : η * N = y * (1 - N)) (hN0 : 0 < N) :
    η ^ 2 * (N * (1 + N) ^ 2) = ((1 + N) ^ 2 - E ^ 2 * N) * (1 - N) ^ 2 := by
  have e1 : (η * N) ^ 2 * (1 + N) ^ 2 = (y * (1 - N)) ^ 2 * (1 + N) ^ 2 := by rw [hηN]
  have e2 : (E * N) ^ 2 = (x * (N + 1)) ^ 2 := by rw [hEN]; ring
  have e3 : y ^ 2 = N - x ^ 2 := by rw [hN]; ring
  have : N * (η ^ 2 * (N * (1 + N) ^ 2)) = N * (((1 + N) ^ 2 - E ^ 2 * N) * (1 - N) ^ 2) := by
    linear_combination e1 + (1 - N) ^ 2 * (1 + N) ^ 2 * e3 + (1 - N) ^ 2 * e2
  exact mul_left_cancel₀ hN0.ne' this

/-- `G` is decreasing on `(0, 1)`. -/
lemma G_anti {E u v a b : ℝ} (hE2 : E ^ 2 < 4) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (ha : a ^ 2 * (u * (1 + u) ^ 2) = ((1 + u) ^ 2 - E ^ 2 * u) * (1 - u) ^ 2)
    (hb : b ^ 2 * (v * (1 + v) ^ 2) = ((1 + v) ^ 2 - E ^ 2 * v) * (1 - v) ^ 2) : b ^ 2 ≤ a ^ 2 := by
  have hv0 : 0 < v := hu.trans huv
  have hpv : 0 < (1 + v) ^ 2 - E ^ 2 * v := by nlinarith [sq_nonneg (1 - v)]
  have hk : 0 ≤ (v - u) * (1 - u * v) := mul_nonneg (by linarith) (by nlinarith)
  have h1 : ((1 + v) ^ 2 - E ^ 2 * v) * (1 + u) ^ 2 ≤ ((1 + u) ^ 2 - E ^ 2 * u) * (1 + v) ^ 2 := by
    nlinarith [sq_nonneg E]
  have h2 : (1 - v) ^ 2 * u ≤ (1 - u) ^ 2 * v := by nlinarith
  have hD : 0 < u * (1 + u) ^ 2 := by positivity
  have hD' : 0 < v * (1 + v) ^ 2 := by positivity
  have e1 : b ^ 2 = ((1 + v) ^ 2 - E ^ 2 * v) * (1 - v) ^ 2 / (v * (1 + v) ^ 2) := by
    rw [← hb]; field_simp
  have e2 : a ^ 2 = ((1 + u) ^ 2 - E ^ 2 * u) * (1 - u) ^ 2 / (u * (1 + u) ^ 2) := by
    rw [← ha]; field_simp
  rw [e1, e2, div_le_div_iff₀ hD' hD]
  have hpu : 0 ≤ (1 + u) ^ 2 - E ^ 2 * u := by nlinarith [sq_nonneg (1 - u)]
  have h3 := mul_le_mul h1 h2 (mul_nonneg (sq_nonneg _) hu.le) (mul_nonneg hpu (sq_nonneg _))
  have e3 : ((1 + v) ^ 2 - E ^ 2 * v) * (1 - v) ^ 2 * (u * (1 + u) ^ 2) =
      ((1 + v) ^ 2 - E ^ 2 * v) * (1 + u) ^ 2 * ((1 - v) ^ 2 * u) := by ring
  have e4 : ((1 + u) ^ 2 - E ^ 2 * u) * (1 - u) ^ 2 * (v * (1 + v) ^ 2) =
      ((1 + u) ^ 2 - E ^ 2 * u) * (1 + v) ^ 2 * ((1 - u) ^ 2 * v) := by ring
  rw [e3, e4]
  exact h3

/-- A root on a prescribed circle: for `0 < N' < 1` and `E² < 4` there is `m'` with `‖m'‖² = N'`, `Im m' > 0`, solving the
semicircle equation at `E + iη'` with `η' = Im m' (N'⁻¹ - 1)`. -/
lemma exists_root_on_circle {E N' : ℝ} (hE2 : E ^ 2 < 4) (hN'0 : 0 < N') (hN'1 : N' < 1) :
    ∃ m' : ℂ, 0 < m'.im ∧ m'.re ^ 2 + m'.im ^ 2 = N' ∧
      m' * m' + (⟨E, m'.im * (N'⁻¹ - 1)⟩ : ℂ) * m' + 1 = 0 := by
  set x' := -(E * N') / (1 + N') with hx'
  have h1 : 0 < 1 + N' := by linarith
  have hdisc : 0 < N' - x' ^ 2 := by
    rw [hx', div_pow, neg_pow_two, mul_pow, sub_pos, div_lt_iff₀ (pow_pos h1 2)]
    nlinarith [sq_nonneg (1 - N'), mul_pos hN'0 hN'0]
  set y' := Real.sqrt (N' - x' ^ 2) with hy'
  have hy'0 : 0 < y' := Real.sqrt_pos.2 hdisc
  have hy'2 : y' ^ 2 = N' - x' ^ 2 := Real.sq_sqrt hdisc.le
  have hEx' : E * N' = -(x' * (1 + N')) := by
    rw [hx']
    field_simp
  refine ⟨⟨x', y'⟩, hy'0, by simp only; linarith, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    field_simp
    linear_combination (-1 : ℝ) * hy'2 + x' * hEx'
  · simp only [Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    field_simp
    linear_combination y' * hEx'

/-- **The rescaling.** For `1 < t < 1 + η` there is `0 < η' ≤ 1` with `K_t = t⁻¹ K_1(m')`, `m' = msc(E + iη')`, and
`c₁ (1 + η - t) ≤ 2 η'` with `c₁² = (4 - A²)/64`. -/
lemma rescale {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 ≤ η) (hη1 : η ≤ 1) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {t : ℝ} (ht1 : 1 < t) (hlt : 0 < 1 - t + η) :
    ∃ η' : ℝ, 0 < η' ∧ η' ≤ 1 ∧ Real.sqrt ((4 - A ^ 2) / 64) * (1 - t + η) ≤ 2 * η' ∧
      walkKernel (walkMatrix c Λ) t (mval E η) (conj (mval E η)) =
        ((t : ℂ)⁻¹) • walkKernel (walkMatrix c Λ) 1 (mval E η') (conj (mval E η')) := by
  obtain ⟨hroot, hpos, -, -, -⟩ := mval_facts hE hA hη hη1
  have hlam1 : 1 + η ≤ (‖mval E η‖ ^ 2)⁻¹ := one_add_le_lam hE hA hη hη1
  have hNxy : ‖mval E η‖ ^ 2 = (mval E η).re ^ 2 + (mval E η).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  obtain ⟨hEN, hηN⟩ := root_coords hroot
  set N := ‖mval E η‖ ^ 2 with hN
  have hN0 : 0 < N := by rw [hNxy]; positivity
  have ht0 : 0 < t := by linarith
  have hNt : N * t < 1 := by
    have : t < N⁻¹ := by linarith
    calc N * t < N * N⁻¹ := mul_lt_mul_of_pos_left this hN0
      _ = 1 := mul_inv_cancel₀ hN0.ne'
  have hNN' : N < N * t := by nlinarith
  have hE2 : E ^ 2 < 4 := by
    have := sq_le_sq' (abs_le.1 hE).1 (abs_le.1 hE).2
    have hA0 : 0 ≤ A := (abs_nonneg E).trans hE
    nlinarith
  obtain ⟨m', hy'0, hnorm', hroot'⟩ := exists_root_on_circle hE2 (mul_pos hN0 ht0) hNt
  set N' := N * t with hN'
  have hNinv : 1 < N'⁻¹ := (one_lt_inv₀ (mul_pos hN0 ht0)).2 hNt
  set η' := m'.im * (N'⁻¹ - 1) with hη'
  have hη'0 : 0 < η' := mul_pos hy'0 (by linarith)
  have hm'n : ‖m'‖ ^ 2 = N' := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← hnorm']
    ring
  have hm'1 : ‖m'‖ < 1 := by
    have : ‖m'‖ ^ 2 < 1 := by rw [hm'n]; exact hNt
    nlinarith [norm_nonneg m']
  have hsc : scStieltjes ⟨E, η'⟩ = m' :=
    QD.Lib.Semicircle.scStieltjes_eq_small_root (by simpa using hη'0) hroot' hm'1
  have hmval' : mval E η' = m' := by simp [mval, hη'0, hsc]
  obtain ⟨hEN', hηN'⟩ := root_coords hroot'
  rw [← hNxy] at hEN hηN
  rw [hnorm'] at hEN' hηN'
  have hη2 := eta_sq_poly hNxy hEN hηN hN0
  have hη'2 := eta_sq_poly hnorm'.symm hEN' hηN' (mul_pos hN0 ht0)
  have hcmp : η' ^ 2 ≤ η ^ 2 := G_anti hE2 hN0 hNN' hNt hη2 hη'2
  have hη'1 : η' ≤ 1 := by
    have : η' ≤ η := (pow_le_pow_iff_left₀ hη'0.le hη two_ne_zero).1 hcmp
    linarith
  refine ⟨η', hη'0, hη'1, ?_, ?_⟩
  · obtain ⟨-, -, -, -, hlow'⟩ := mval_facts hE hA hη'0.le hη'1
    rw [hmval'] at hlow'
    have hc1 : Real.sqrt ((4 - A ^ 2) / 64) ≤ m'.im :=
      (Real.sqrt_le_sqrt hlow').trans_eq (Real.sqrt_sq hy'0.le)
    have hgap : 1 - t + η ≤ 2 * (N'⁻¹ - 1) := by
      have h1 : N'⁻¹ = N⁻¹ / t := by rw [hN', mul_inv, div_eq_mul_inv, mul_comm]
      have h2 : (1 - t + η) * t ≤ 2 * (N⁻¹ - t) := by
        have : (1 - t + η) * t ≤ (1 - t + η) * 2 := mul_le_mul_of_nonneg_left (by linarith) hlt.le
        linarith
      rw [h1, mul_sub, mul_one, ← sub_nonneg]
      have h3 : 2 * (N⁻¹ / t) - 2 - (1 - t + η) = (2 * (N⁻¹ - t) - (1 - t + η) * t) / t := by
        field_simp
      rw [h3]
      exact div_nonneg (by linarith) ht0.le
    have hc0 : 0 ≤ Real.sqrt ((4 - A ^ 2) / 64) := Real.sqrt_nonneg _
    have := mul_le_mul hc1 hgap hlt.le hy'0.le
    rw [hη']
    linarith
  · have hb := walkKernel_bound (Λ := Λ) hc hdeg zero_le_one
      (show (1 : ℝ) < (‖m'‖ ^ 2)⁻¹ by rw [hm'n]; exact hNinv)
    rw [walkKernel, walkKernel, walkLambda_conj, hmval', walkLambda_conj]
    have hfac : (((‖mval E η‖ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ) =
        (t : ℂ) • ((((‖m'‖ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - ((1 : ℝ) : ℂ) • cplx (walkMatrix c Λ)) := by
      rw [smul_sub, smul_smul, Complex.ofReal_one, one_smul, hm'n, ← hN]
      congr 2
      rw [hN']
      push_cast
      field_simp
    rw [hfac]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have : Invertible (t : ℂ) := invertibleOfNonzero ht'
    rw [Matrix.inv_smul _ (t : ℂ) ((Matrix.isUnit_iff_isUnit_det _).1 hb.1), invOf_eq_inv, Complex.ofReal_one]

/-- `matOpNorm` is the Euclidean operator norm. -/
lemma matOpNorm_eq_norm {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) : matOpNorm Z = ‖Z‖ := rfl

/-- **Walk moments at every live time** ((7.45) for `0 ≤ t < 1 + η`): from `QD.M3Separated.Stmt` at `s = t` for
`t ≤ 1`, and through the rescaling to `s = 1` for `1 < t < 1 + η`. -/
lemma walk_moments (hSep : QD.M3Separated.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ t : ℝ, 0 ≤ t → 0 < 1 - t + η →
        heightLength (1 - t) η ≤ C₀ * n → ∀ (i : Fin 3) (j : ℕ), j ≤ 200 →
          ‖siteDisplace (Pi.single i j) (walkKernel (walkMatrix c Λ) t (mval E η) (conj (mval E η)))‖ ≤
            C₂ * heightLength (1 - t) η ^ (j + 2) := by
  obtain ⟨-, -, -, hcls⟩ := hSep cstar hc0 hc12 a b ha hab hb
  set A := max |a| |b| with hAdef
  have hA : A < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hEA : ∀ E ∈ Set.Icc a b, |E| ≤ A := fun E hE =>
    abs_le.2 ⟨by have := neg_abs_le a; have := le_max_left |a| |b|; linarith [hE.1],
      by have := le_abs_self b; have := le_max_right |a| |b|; linarith [hE.2]⟩
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  set c₁ := Real.sqrt ((4 - A ^ 2) / 64) with hc₁
  have hc₁0 : 0 < c₁ := Real.sqrt_pos.2 (by nlinarith)
  set κ := max 1 (Real.sqrt (2 / c₁)) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  obtain ⟨C₁, hC₁, h1⟩ := hcls C₀ hC₀
  obtain ⟨C₁', hC₁', h1'⟩ := hcls (κ * C₀) (one_le_mul_of_one_le_of_one_le hκ1 hC₀)
  refine ⟨max C₁ (C₁' * κ ^ 202), lt_max_of_lt_left hC₁, ?_⟩
  intro n Λ hΛ c hc hdeg E η hE hη hη1 t ht0 hlt hhn i j hj
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hh0 : 0 < heightLength (1 - t) η := heightLength_pos hlt
  by_cases ht1 : t ≤ 1
  · have := h1 n Λ hΛ c hc hdeg t ht0 ht1 E η hE hη hη1 hlt hhn i j hj
    refine this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at ht1
    obtain ⟨η', hη'0, hη'1, hgap, hK⟩ := rescale (Λ := Λ) (hEA E hE) hA hη hη1 hc' hdeg ht1 hlt
    have hlt' : 0 < (1 - 1 : ℝ) + η' := by simpa using hη'0
    set h := heightLength (1 - t) η with hh
    set h' := heightLength (1 - 1) η' with hh'
    have hh'0 : 0 < h' := heightLength_pos hlt'
    have hsq : h' ^ 2 ≤ (2 / c₁) * h ^ 2 := by
      rw [hh', hh, heightLength_sq hlt', heightLength_sq hlt, sub_self, zero_add]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁0, inv_mul_eq_div, div_le_iff₀ hη'0]
      rw [show 2 * (1 - t + η)⁻¹ * η' = 2 * η' / (1 - t + η) by ring, le_div_iff₀ hlt]
      linarith
    have hle : h' ≤ κ * h := by
      have h2 : h' ≤ Real.sqrt (2 / c₁) * h := by
        rw [← Real.sqrt_sq hh'0.le, ← Real.sqrt_sq hh0.le, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hsq
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh0.le)
    have hhn' : h' ≤ κ * C₀ * n := by
      rw [mul_assoc]
      exact hle.trans (mul_le_mul_of_nonneg_left hhn (by linarith))
    have := h1' n Λ hΛ c hc hdeg 1 zero_le_one le_rfl E η' hE hη'0.le hη'1 hlt' hhn' i j hj
    rw [hK, siteDisplace_smul, norm_smul]
    have ht : ‖((t : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact inv_le_one_of_one_le₀ ht1.le
    calc ‖((t : ℂ))⁻¹‖ * ‖siteDisplace (Pi.single i j) (walkKernel (walkMatrix c Λ) 1 (mval E η') (conj (mval E η')))‖
        ≤ 1 * (C₁' * h' ^ (j + 2)) := mul_le_mul ht this (norm_nonneg _) zero_le_one
      _ ≤ C₁' * (κ * h) ^ (j + 2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh'0.le hle _) hC₁'.le
      _ = C₁' * κ ^ (j + 2) * h ^ (j + 2) := by ring
      _ ≤ C₁' * κ ^ 202 * h ^ (j + 2) := by
          gcongr
          · omega
      _ ≤ max C₁ (C₁' * κ ^ 202) * h ^ (j + 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QD.Lib.Moment

end
