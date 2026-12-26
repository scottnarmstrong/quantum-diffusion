module

public import QD.Lib.Walk
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The trace of the exponential of a matrix: first derivative and the endpoint mean bound on the second
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator Topology Nat
open NormedSpace Filter

namespace QD.M2Maximal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real part of the trace, as a continuous real linear map. -/
noncomputable def trRe : Matrix ι ι ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Complex.reLm.comp (Matrix.traceLinearMap ι ℝ ℂ))

omit [DecidableEq ι] in
lemma trRe_apply (A : Matrix ι ι ℂ) : trRe A = ∑ i, (A i i).re := by
  simp [trRe, Matrix.trace, Matrix.diag]

omit [DecidableEq ι] in
lemma trRe_mul_comm (A B : Matrix ι ι ℂ) : trRe (A * B) = trRe (B * A) := by
  change (Matrix.trace (A * B)).re = (Matrix.trace (B * A)).re
  rw [Matrix.trace_mul_comm]

lemma contDiff_matExp {k : WithTop ℕ∞} : ContDiff ℝ k (exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
  contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

lemma differentiable_matExp : Differentiable ℝ (exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
  (contDiff_matExp (k := 1)).differentiable one_ne_zero

lemma hasDerivAt_line (y K : Matrix ι ι ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => y + s • K) K t := by
  simpa using ((hasDerivAt_id t).smul_const K).const_add y

lemma hasDerivAt_matExp_line (y K : Matrix ι ι ℂ) :
    HasDerivAt (fun s : ℝ => exp (y + s • K)) (fderiv ℝ exp y K) 0 := by
  have h : HasFDerivAt (exp : Matrix ι ι ℂ → Matrix ι ι ℂ) (fderiv ℝ exp y) (y + (0 : ℝ) • K) := by
    rw [zero_smul, add_zero]
    exact (differentiable_matExp y).hasFDerivAt
  exact h.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y K 0)

lemma norm_pow_mul_le' (x K : Matrix ι ι ℂ) (n : ℕ) : ‖x ^ n * K‖ ≤ ‖x‖ ^ n * ‖K‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

lemma hasDerivAt_trRe_pow (y K : Matrix ι ι ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => trRe ((y + s • K) ^ n)) (n * trRe ((y + t • K) ^ (n - 1) * K)) t := by
  have h := (hasDerivAt_line y K t).fun_pow' n
  have h' := (trRe (ι := ι)).hasFDerivAt.comp_hasDerivAt t h
  have e : trRe (∑ i ∈ Finset.range n, (y + t • K) ^ (n.pred - i) * K * (y + t • K) ^ i)
      = n * trRe ((y + t • K) ^ (n - 1) * K) := by
    rw [map_sum, Finset.sum_congr rfl (g := fun _ => trRe ((y + t • K) ^ (n - 1) * K)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [trRe_mul_comm, ← mul_assoc, ← pow_add]
    congr 3
    rw [Nat.pred_eq_sub_one]
    omega
  rw [e] at h'
  exact h'

lemma trRe_exp_eq_tsum (x : Matrix ι ι ℂ) : trRe (exp x) = ∑' n : ℕ, (n ! : ℝ)⁻¹ * trRe (x ^ n) := by
  rw [← (exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq,
    (trRe (ι := ι)).map_tsum (expSeries_summable' (𝕂 := ℝ) x)]
  simp only [map_smul, smul_eq_mul]

lemma hasDerivAt_trRe_exp (y K : Matrix ι ι ℂ) :
    HasDerivAt (fun s : ℝ => trRe (exp (y + s • K))) (trRe (exp y * K)) 0 := by
  set R : ℝ := ‖y‖ + ‖K‖ with hR
  set c : ℝ := ‖(trRe : Matrix ι ι ℂ →L[ℝ] ℝ)‖ * ‖K‖ with hc
  let u : ℕ → ℝ := fun n => (n ! : ℝ)⁻¹ * (n * (c * R ^ (n - 1)))
  have hsucc : ∀ (n : ℕ) (a : ℝ), ((n + 1) ! : ℝ)⁻¹ * ((n + 1 : ℕ) * a) = (n ! : ℝ)⁻¹ * a := by
    intro n a
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    field_simp
  have hu : Summable u := by
    refine (summable_nat_add_iff 1).1 ?_
    have : (fun n => u (n + 1)) = fun n => c * (R ^ n / n !) := by
      funext n
      simp only [u, hsucc, Nat.add_sub_cancel]
      ring
    rw [this]
    exact (Real.summable_pow_div_factorial R).mul_left c
  have hder : ∀ (n : ℕ), ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (n ! : ℝ)⁻¹ * trRe ((y + s • K) ^ n))
        ((n ! : ℝ)⁻¹ * (n * trRe ((y + t • K) ^ (n - 1) * K))) t :=
    fun n t _ => (hasDerivAt_trRe_pow y K n t).const_mul _
  have hbd : ∀ (n : ℕ), ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖(n ! : ℝ)⁻¹ * (n * trRe ((y + t • K) ^ (n - 1) * K))‖ ≤ u n := by
    intro n t ht
    rw [mem_ball_zero_iff] at ht
    have hx : ‖y + t • K‖ ≤ R := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.le
    have h1 : ‖trRe ((y + t • K) ^ (n - 1) * K)‖ ≤ c * R ^ (n - 1) := by
      refine ((trRe (ι := ι)).le_opNorm _).trans ?_
      rw [hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_pow_mul_le' _ _ _).trans ?_) (norm_nonneg _)
      rw [mul_comm]
      gcongr
    rw [norm_mul, norm_mul, norm_inv, RCLike.norm_natCast, RCLike.norm_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (by positivity)
  have h0 : Summable fun n : ℕ => (n ! : ℝ)⁻¹ * trRe ((y + (0 : ℝ) • K) ^ n) := by
    have := (trRe (ι := ι)).summable (expSeries_summable' (𝕂 := ℝ) y)
    simpa only [map_smul, smul_eq_mul, zero_smul, add_zero] using this
  have hmem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self one_pos
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball (0 : ℝ) 1).isPreconnected
    hder hbd hmem h0 hmem
  have e1 : (fun s : ℝ => trRe (exp (y + s • K))) = fun s => ∑' n : ℕ, (n ! : ℝ)⁻¹ * trRe ((y + s • K) ^ n) :=
    funext fun s => trRe_exp_eq_tsum _
  have e2 : (∑' n : ℕ, (n ! : ℝ)⁻¹ * (n * trRe ((y + (0 : ℝ) • K) ^ (n - 1) * K))) = trRe (exp y * K) := by
    simp only [zero_smul, add_zero]
    have hs : Summable fun n : ℕ => (n ! : ℝ)⁻¹ * (n * trRe (y ^ (n - 1) * K)) := by
      refine Summable.of_norm_bounded hu fun n => ?_
      simpa only [zero_smul, add_zero] using hbd n 0 hmem
    rw [hs.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, hsucc]
    have hm := (exp_series_hasSum_exp' (𝕂 := ℝ) y).mul_right K
    have := hm.mapL (trRe (ι := ι))
    simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using this.tsum_eq
  rw [e1, ← e2]
  exact h

lemma trRe_exp_deriv (y K : Matrix ι ι ℂ) : trRe (fderiv ℝ exp y K) = trRe (exp y * K) :=
  ((trRe (ι := ι)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_matExp_line y K)).unique
    (hasDerivAt_trRe_exp y K)

/-- Symmetry of the second derivative of the trace exponential. -/
lemma trRe_fderiv_exp_symm (H K L : Matrix ι ι ℂ) :
    trRe (fderiv ℝ exp H K * L) = trRe (fderiv ℝ exp H L * K) := by
  let T : Matrix ι ι ℂ → ℝ := fun y => trRe (exp y)
  have hT : ContDiff ℝ 2 T := (trRe (ι := ι)).contDiff.comp contDiff_matExp
  have hsym : IsSymmSndFDerivAt ℝ T H := hT.contDiffAt.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ T) H :=
    ((hT.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) H
  have key : ∀ K L : Matrix ι ι ℂ, fderiv ℝ (fderiv ℝ T) H K L = trRe (fderiv ℝ exp H K * L) := by
    intro K L
    have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const L H)).fderiv
    have h2 : (fun y => fderiv ℝ T y L) =
        fun y => (trRe.comp ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip L)) (exp y) := by
      funext y
      have : HasFDerivAt T (trRe.comp (fderiv ℝ exp y)) y :=
        (trRe (ι := ι)).hasFDerivAt.comp y (differentiable_matExp y).hasFDerivAt
      rw [this.fderiv]
      exact trRe_exp_deriv y L
    have h3 := (trRe.comp ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip L)).hasFDerivAt.comp H
      (differentiable_matExp H).hasFDerivAt
    rw [h2] at h1
    have h4 := h3.fderiv.symm.trans h1
    simpa using (DFunLike.congr_fun h4 K).symm
  rw [← key, ← key]
  exact hsym K L

/-- The divided difference of `exp` is at most the mean of its endpoint values. -/
lemma exp_divided_le {a b : ℝ} (h : a ≠ b) :
    (Real.exp a - Real.exp b) / (a - b) ≤ (Real.exp a + Real.exp b) / 2 := by
  wlog hab : b < a generalizing a b
  · have := this h.symm (lt_of_le_of_ne (not_lt.1 hab) h)
    rw [← neg_div_neg_eq, neg_sub, neg_sub, add_comm]
    exact this
  have hg : MonotoneOn (fun x : ℝ => x * (Real.exp x + 1) - 2 * Real.exp x) (Set.Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * (Real.exp x + 1) - 2 * Real.exp x)
        (1 * (Real.exp x + 1) + x * Real.exp x - 2 * Real.exp x) x := fun x =>
      ((hasDerivAt_id x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub ((Real.hasDerivAt_exp x).const_mul 2)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt) fun x _ => ?_
    have h1 := Real.add_one_le_exp (-x)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hx : 0 ≤ a - b := by linarith
  have h1 := hg Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
  simp only [Real.exp_zero, zero_mul, zero_sub] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
  have e : Real.exp b * Real.exp (a - b) = Real.exp a := by
    rw [← Real.exp_add, add_sub_cancel]
  have e' : Real.exp b * ((a - b) * (Real.exp (a - b) + 1) - 2 * Real.exp (a - b))
      = (a - b) * (Real.exp a + Real.exp b) - 2 * Real.exp a := by
    rw [← e]
    ring
  rw [e'] at h2
  rw [div_le_div_iff₀ (by linarith) two_pos]
  linarith

lemma exp_diagonal_ofReal (μ : ι → ℝ) :
    exp (Matrix.diagonal fun i => (μ i : ℂ)) = Matrix.diagonal fun i => (Real.exp (μ i) : ℂ) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

lemma fderiv_exp_diagonal (μ : ι → ℝ) (k : ι → ℂ) :
    fderiv ℝ exp (Matrix.diagonal fun i => (μ i : ℂ)) (Matrix.diagonal k)
      = Matrix.diagonal fun i => (Real.exp (μ i) : ℂ) * k i := by
  have h1 := hasDerivAt_matExp_line (Matrix.diagonal fun i => (μ i : ℂ)) (Matrix.diagonal k)
  let D : (ι → ℂ) →L[ℝ] Matrix ι ι ℂ := LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap ι ℝ ℂ)
  have h2 : HasDerivAt (fun s : ℝ => fun i => Complex.exp ((μ i : ℂ) + s • k i))
      (fun i => (Real.exp (μ i) : ℂ) * k i) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    have := (((hasDerivAt_id (0 : ℝ)).smul_const (k i)).const_add (μ i : ℂ)).cexp
    simpa [Complex.ofReal_exp] using this
  have h3 := D.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have e : (fun s : ℝ => exp ((Matrix.diagonal fun i => (μ i : ℂ)) + s • Matrix.diagonal k))
      = D ∘ fun s : ℝ => fun i => Complex.exp ((μ i : ℂ) + s • k i) := by
    funext s
    rw [← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.exp_diagonal]
    change _ = Matrix.diagonal _
    congr 1
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply]
  rw [e] at h1
  exact h1.unique h3

/-- Off the diagonal, the derivative of `exp` at a diagonal matrix is given by divided differences. -/
lemma fderiv_exp_diagonal_apply (μ : ι → ℝ) (K : Matrix ι ι ℂ) {p q : ι} (h : μ p ≠ μ q) :
    fderiv ℝ exp (Matrix.diagonal fun i => (μ i : ℂ)) K p q
      = K p q * (((Real.exp (μ p) - Real.exp (μ q)) / (μ p - μ q) : ℝ) : ℂ) := by
  set H : Matrix ι ι ℂ := Matrix.diagonal fun i => (μ i : ℂ) with hH
  have h0 := (differentiable_matExp H).hasFDerivAt
  have h1 := h0.mul' (hasFDerivAt_id (𝕜 := ℝ) H)
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) H).mul' h0
  have e : (fun x : Matrix ι ι ℂ => exp x * x) = fun x => x * exp x :=
    funext fun x => ((Commute.refl x).exp_left).eq
  have h3 : HasFDerivAt (fun x : Matrix ι ι ℂ => exp x * x) _ H := h2.congr_of_eventuallyEq (by rw [e]; rfl)
  have h4 := DFunLike.congr_fun (h1.unique h3) K
  have h5 : exp H * K + fderiv ℝ exp H K * H = H * fderiv ℝ exp H K + K * exp H := by
    simpa using h4
  have h6 := congrFun (congrFun h5 p) q
  rw [hH, exp_diagonal_ofReal] at h6
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h6
  rw [← hH] at h6
  have hne : ((μ p : ℂ) - μ q) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast h
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub, mul_div_assoc', eq_div_iff hne]
  linear_combination -h6

lemma secondDeriv_le_diag (μ : ι → ℝ) (hμ : Function.Injective μ) (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    trRe (fderiv ℝ exp (Matrix.diagonal fun i => (μ i : ℂ)) K * K)
      ≤ trRe (exp (Matrix.diagonal fun i => (μ i : ℂ)) * (K * K)) := by
  set H : Matrix ι ι ℂ := Matrix.diagonal fun i => (μ i : ℂ) with hH
  set Kd : Matrix ι ι ℂ := Matrix.diagonal fun i => K i i with hKd
  set Ko : Matrix ι ι ℂ := K - Kd with hKo
  have hsplit : K = Kd + Ko := by rw [hKo, add_sub_cancel]
  have hKoapp : ∀ p q, Ko p q = if p = q then 0 else K p q := by
    intro p q
    by_cases h : p = q
    · subst h
      simp [hKo, hKd]
    · simp [hKo, hKd, h]
  have hsym : ∀ p q, K q p = (starRingEnd ℂ) (K p q) := fun p q => (hK.apply q p).symm
  have hnq : ∀ p q, (K p q * K q p).re = Complex.normSq (K p q) := by
    intro p q
    rw [hsym p q, Complex.mul_conj, Complex.ofReal_re]
  have hEd : fderiv ℝ exp H Kd = Matrix.diagonal fun i => (Real.exp (μ i) : ℂ) * K i i :=
    fderiv_exp_diagonal μ _
  have hmix : trRe (fderiv ℝ exp H Kd * Ko) = 0 := by
    rw [trRe_apply, hEd]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.diagonal_mul, hKoapp, ite_eq_left rfl, mul_zero, Complex.zero_re]
  have hmix' : trRe (fderiv ℝ exp H Ko * Kd) = 0 := by
    rw [trRe_fderiv_exp_symm, hmix]
  have hdd : trRe (fderiv ℝ exp H Kd * Kd) = ∑ p, Real.exp (μ p) * Complex.normSq (K p p) := by
    rw [trRe_apply, hEd]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.diagonal_mul, hKd, Matrix.diagonal_apply_eq, mul_assoc, Complex.re_ofReal_mul, hnq]
  let c : ι → ι → ℝ := fun p q => if p = q then Real.exp (μ p)
    else (Real.exp (μ p) - Real.exp (μ q)) / (μ p - μ q)
  have htot : trRe (fderiv ℝ exp H K * K) = ∑ p, ∑ q, c p q * Complex.normSq (K p q) := by
    have h1 : trRe (fderiv ℝ exp H K * K)
        = trRe (fderiv ℝ exp H Kd * Kd) + trRe (fderiv ℝ exp H Ko * Ko) := by
      conv_lhs => rw [hsplit]
      rw [map_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hmix, hmix']
      ring
    have h2 : trRe (fderiv ℝ exp H Ko * Ko)
        = ∑ p, ∑ q, if p = q then 0 else c p q * Complex.normSq (K p q) := by
      rw [trRe_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hKoapp q p]
      by_cases h : p = q
      · subst h
        simp
      · have hq : fderiv ℝ exp H Ko p q = K p q * (c p q : ℂ) := by
          rw [hH, fderiv_exp_diagonal_apply μ Ko (hμ.ne h), hKoapp, ite_eq_right h]
          simp only [c, ite_eq_right h]
        rw [ite_eq_right (Ne.symm h), ite_eq_right h, hq, mul_right_comm, Complex.re_mul_ofReal, hnq, mul_comm]
    have h3 : ∀ p, Real.exp (μ p) * Complex.normSq (K p p)
        = ∑ q, if p = q then c p q * Complex.normSq (K p q) else 0 := by
      intro p
      rw [Finset.sum_ite_eq Finset.univ p, ite_eq_left (Finset.mem_univ _)]
      simp only [c, ite_eq_left]
    rw [h1, h2, hdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h3 p, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  have hR : trRe (exp H * (K * K)) = ∑ p, ∑ q, Real.exp (μ p) * Complex.normSq (K p q) := by
    rw [trRe_apply, hH, exp_diagonal_ofReal]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.diagonal_mul, Complex.re_ofReal_mul, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    simp only [hnq]
  have hswap : ∑ p, ∑ q, Real.exp (μ q) * Complex.normSq (K p q)
      = ∑ p, ∑ q, Real.exp (μ p) * Complex.normSq (K p q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsym p q, Complex.normSq_conj]
  have hle : ∀ p q, c p q ≤ (Real.exp (μ p) + Real.exp (μ q)) / 2 := by
    intro p q
    by_cases h : p = q
    · subst h
      simp only [c, ite_eq_left]
      linarith
    · simp only [c, ite_eq_right h]
      exact exp_divided_le (hμ.ne h)
  rw [htot, hR]
  calc ∑ p, ∑ q, c p q * Complex.normSq (K p q)
      ≤ ∑ p, ∑ q, (Real.exp (μ p) + Real.exp (μ q)) / 2 * Complex.normSq (K p q) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_right (hle p q) (Complex.normSq_nonneg _)
    _ = ((∑ p, ∑ q, Real.exp (μ p) * Complex.normSq (K p q))
          + ∑ p, ∑ q, Real.exp (μ q) * Complex.normSq (K p q)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p, ∑ q, Real.exp (μ p) * Complex.normSq (K p q) := by
        rw [hswap]
        ring

/-- The same without distinct eigenvalues, by perturbation. -/
lemma secondDeriv_le_diag' (μ : ι → ℝ) (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    trRe (fderiv ℝ exp (Matrix.diagonal fun i => (μ i : ℂ)) K * K)
      ≤ trRe (exp (Matrix.diagonal fun i => (μ i : ℂ)) * (K * K)) := by
  let e : ι → ℝ := fun i => ((Fintype.equivFin ι i : ℕ) : ℝ)
  have he : Function.Injective e := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  let H : ℝ → Matrix ι ι ℂ := fun ε => Matrix.diagonal fun i => ((μ i + ε * e i : ℝ) : ℂ)
  have hH : Continuous H := by
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fun_prop
  have h0 : H 0 = Matrix.diagonal fun i => (μ i : ℂ) := by simp [H]
  have hL : Continuous fun ε => trRe (fderiv ℝ exp (H ε) K * K) := by
    have : Continuous fun ε => fderiv ℝ (exp : Matrix ι ι ℂ → Matrix ι ι ℂ) (H ε) K :=
      (((contDiff_matExp (ι := ι) (k := 1)).continuous_fderiv one_ne_zero).comp hH).clm_apply continuous_const
    exact trRe.continuous.comp (this.mul continuous_const)
  have hR : Continuous fun ε => trRe (exp (H ε) * (K * K)) :=
    trRe.continuous.comp (((contDiff_matExp (ι := ι) (k := 0)).continuous.comp hH).mul continuous_const)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Function.Injective fun i => μ i + ε * e i := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : ι, i ≠ j → μ i + ε * e i ≠ μ j + ε * e j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      have hne : e i - e j ≠ 0 := sub_ne_zero.2 (he.ne hij)
      set x : ℝ := (μ j - μ i) / (e i - e j) with hx
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≠ x := by
        by_cases h0x : 0 < x
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h0x)] with ε h
          exact h.ne
        · filter_upwards [self_mem_nhdsWithin] with ε h heq
          exact h0x (heq ▸ h)
      filter_upwards [this] with ε h _ heq
      refine h ?_
      rw [hx, eq_div_iff hne]
      linear_combination heq
    filter_upwards [this] with ε h i j hij
    by_contra hc
    exact h i j hc hij
  rw [← h0]
  refine le_of_tendsto_of_tendsto (hL.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (hR.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [hev] with ε hε
  exact secondDeriv_le_diag _ hε K hK

/-- Conjugation by a unitary. -/
noncomputable def conjU (U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip (star (U : Matrix ι ι ℂ))).comp
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (U : Matrix ι ι ℂ))

lemma conjU_apply (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    conjU U A = (U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ) := rfl

lemma conjU_mul (U : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) : conjU U (A * B) = conjU U A * conjU U B := by
  simp only [conjU_apply, mul_assoc]
  rw [← mul_assoc (star (U : Matrix ι ι ℂ)), Unitary.coe_star_mul_self, one_mul]

lemma trRe_conjU (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) : trRe (conjU U A) = trRe A := by
  rw [conjU_apply, trRe_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

lemma exp_conjU (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) : exp (conjU U A) = conjU U (exp A) :=
  Matrix.exp_units_conj (Unitary.toUnits U) A

lemma fderiv_exp_conjU (U : Matrix.unitaryGroup ι ℂ) (A K : Matrix ι ι ℂ) :
    fderiv ℝ exp (conjU U A) (conjU U K) = conjU U (fderiv ℝ exp A K) := by
  have h1 := (differentiable_matExp (conjU U A)).hasFDerivAt.comp A (conjU U).hasFDerivAt
  have h2 := (conjU U).hasFDerivAt.comp A (differentiable_matExp A).hasFDerivAt
  have e : (exp : Matrix ι ι ℂ → Matrix ι ι ℂ) ∘ conjU U = conjU U ∘ exp := funext fun x => exp_conjU U x
  rw [e] at h1
  exact DFunLike.congr_fun (h1.unique h2) K

lemma eq_conjU_diagonal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = conjU hH.eigenvectorUnitary (Matrix.diagonal fun i => (hH.eigenvalues i : ℂ)) := by
  conv_lhs => rw [hH.spectral_theorem]
  rfl

/-- The second derivative of the trace exponential is at most the endpoint mean. -/
lemma secondDeriv_le {H K : Matrix ι ι ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    trRe (fderiv ℝ exp H K * K) ≤ trRe (exp H * (K * K)) := by
  set U := hH.eigenvectorUnitary
  set K' : Matrix ι ι ℂ := star (U : Matrix ι ι ℂ) * K * (U : Matrix ι ι ℂ) with hK'
  have hKK : K = conjU U K' := by
    rw [conjU_apply, hK']
    simp only [← mul_assoc]
    rw [Unitary.mul_star_self_of_mem U.2, one_mul, mul_assoc, Unitary.mul_star_self_of_mem U.2, mul_one]
  have hK'h : K'.IsHermitian := by
    rw [hK', Matrix.star_eq_conjTranspose]
    exact Matrix.isHermitian_conjTranspose_mul_mul _ hK
  rw [eq_conjU_diagonal hH, hKK, fderiv_exp_conjU, exp_conjU, ← conjU_mul, ← conjU_mul, ← conjU_mul,
    trRe_conjU, trRe_conjU]
  exact secondDeriv_le_diag' _ K' hK'h

lemma trRe_exp_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    trRe (exp H) = ∑ i, Real.exp (hH.eigenvalues i) := by
  conv_lhs => rw [eq_conjU_diagonal hH]
  rw [exp_conjU, trRe_conjU, exp_diagonal_ofReal, trRe_apply]
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re]

lemma trRe_exp_mul_le {H S : Matrix ι ι ℂ} (hH : H.IsHermitian) {v : ℝ} (hS : ‖S‖ ≤ v) :
    trRe (exp H * S) ≤ v * trRe (exp H) := by
  set U := hH.eigenvectorUnitary
  set S' : Matrix ι ι ℂ := star (U : Matrix ι ι ℂ) * S * (U : Matrix ι ι ℂ) with hS'
  have hSS : S = conjU U S' := by
    rw [conjU_apply, hS']
    simp only [← mul_assoc]
    rw [Unitary.mul_star_self_of_mem U.2, one_mul, mul_assoc, Unitary.mul_star_self_of_mem U.2, mul_one]
  have hn : ‖S'‖ = ‖S‖ := by
    rw [hS', ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have h1 : trRe (exp H * S) = ∑ i, Real.exp (hH.eigenvalues i) * (S' i i).re := by
    conv_lhs => rw [eq_conjU_diagonal hH, hSS]
    rw [exp_conjU, ← conjU_mul, trRe_conjU, exp_diagonal_ofReal, trRe_apply]
    simp only [Matrix.diagonal_mul, Complex.re_ofReal_mul]
  rw [h1, trRe_exp_eq_sum hH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm v]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (Complex.re_le_norm _).trans ((QD.Lib.Walk.norm_entry_le_norm S' i i).trans (hn.le.trans hS))

end QD.M2Maximal
