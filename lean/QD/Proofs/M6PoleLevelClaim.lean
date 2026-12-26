module

public import QD.Statements.M6.M6PoleLevelClaim
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import QD.Lib.EigenNorm

/-!
# The level of (10.9) (`M6PoleLevelClaim`, §10.2)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff

namespace QD.M6PoleLevelClaim

open QD.Lib.EigenNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma matOpNorm_eq_norm (A : Matrix n n ℂ) : matOpNorm A = ‖A‖ := rfl

/-- The sum `∑ᵢ (λ - μᵢ)⁻²` over the eigenvalues. -/
private noncomputable def eigSum (μ : n → ℝ) (lam : ℝ) : ℝ := ∑ i, ((lam - μ i) ^ 2)⁻¹

private lemma exists_abs_eigenvalue_eq [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ∃ i, |hK.eigenvalues i| = ‖K‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |hK.eigenvalues i|)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm (abs_eigenvalue_le hK i) ?_⟩
  rw [norm_eq_norm_eigenvalues hK, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro j
  simpa using hi j (Finset.mem_univ j)

private lemma sub_eigenvalue_pos {K : Matrix n n ℂ} (hK : K.IsHermitian) {lam : ℝ} (h : ‖K‖ < lam)
    (i : n) : 0 < lam - hK.eigenvalues i := by
  have := (le_abs_self _).trans (abs_eigenvalue_le hK i)
  linarith

private lemma trace_resolvent_sq {K : Matrix n n ℂ} (hK : K.IsHermitian) {lam : ℝ}
    (h : ‖K‖ < lam) :
    (((lam : ℂ) • (1 : Matrix n n ℂ) - K)⁻¹ ^ 2).trace = (eigSum hK.eigenvalues lam : ℂ) := by
  set U := hK.eigenvectorUnitary
  set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  set d : n → ℂ := fun i => (lam : ℂ) - (hK.eigenvalues i : ℂ)
  have hd : ∀ i, d i ≠ 0 := fun i => by
    have := (sub_eigenvalue_pos hK h i).ne'
    simp only [d]
    exact_mod_cast this
  have hsub : (lam : ℂ) • (1 : Matrix n n ℂ) - K = φ (Matrix.diagonal d) := by
    have e : Matrix.diagonal d = (lam : ℂ) • (1 : Matrix n n ℂ)
        - Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      rfl
    rw [e, map_sub, map_smul, map_one, ← hK.spectral_theorem]
  have hinv : (φ (Matrix.diagonal d))⁻¹ = φ (Matrix.diagonal fun i => (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have : (fun i => d i * (d i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (hd i)
    rw [this, Matrix.diagonal_one, map_one]
  have htr : ∀ X : Matrix n n ℂ, (φ X).trace = X.trace := fun X => by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul]
  rw [hsub, hinv, ← map_pow, htr, Matrix.diagonal_pow, Matrix.trace_diagonal, eigSum]
  push_cast
  simp [d, inv_pow]

private lemma eigSum_strictAnti [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) {a b : ℝ}
    (ha : ‖K‖ < a) (hab : a < b) : eigSum hK.eigenvalues b < eigSum hK.eigenvalues a := by
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have h1 := sub_eigenvalue_pos hK ha i
  refine inv_strictAnti₀ (by positivity) ?_
  exact pow_lt_pow_left₀ (by linarith) h1.le two_ne_zero

private lemma hasDerivAt_eigSum {K : Matrix n n ℂ} (hK : K.IsHermitian) {lam : ℝ}
    (h : ‖K‖ < lam) : HasDerivAt (eigSum hK.eigenvalues)
      (∑ i, -(2 * (lam - hK.eigenvalues i)) / ((lam - hK.eigenvalues i) ^ 2) ^ 2) lam := by
  unfold eigSum
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 := sub_eigenvalue_pos hK h i
  have h2 : HasDerivAt (fun x => (x - hK.eigenvalues i) ^ 2) (2 * (lam - hK.eigenvalues i))
      lam := by
    have := ((hasDerivAt_id lam).sub_const (hK.eigenvalues i)).fun_pow 2
    simpa using this
  exact h2.inv (by positivity)

variable {M : ℕ}

private lemma isHermitian_dil (B : Matrix (Fin M) (Fin M) ℂ) : (dilation B).IsHermitian := by
  unfold dilation
  exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl Matrix.isHermitian_zero

/-- The spectrum of a dilation is symmetric. -/
private lemma eigSum_neg (B : Matrix (Fin M) (Fin M) ℂ) {lam : ℝ} (h : ‖dilation B‖ < lam) :
    eigSum (fun i => -(isHermitian_dil B).eigenvalues i) lam
      = eigSum (isHermitian_dil B).eigenvalues lam := by
  have hK := isHermitian_dil B
  have hneg : (-(dilation B)).IsHermitian := hK.neg
  set J : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ := Matrix.fromBlocks 1 0 0 (-1)
  have hJJ : J * J = 1 := by
    simp [J, Matrix.fromBlocks_multiply]
  have hJK : J * ((lam : ℂ) • 1 - dilation B) * J = (lam : ℂ) • 1 + dilation B := by
    have e : J * dilation B * J = -dilation B := by
      simp [J, dilation, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hJJ, e, sub_neg_eq_add]
  have hJinv : J⁻¹ = J := Matrix.inv_eq_right_inv hJJ
  have hinv : ((lam : ℂ) • 1 + dilation B)⁻¹ = J * ((lam : ℂ) • 1 - dilation B)⁻¹ * J := by
    rw [← hJK, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hJinv, mul_assoc]
  have htr : ((((lam : ℂ) • 1 + dilation B)⁻¹ ^ 2)).trace
      = ((((lam : ℂ) • 1 - dilation B)⁻¹ ^ 2)).trace := by
    rw [hinv]
    set X := ((lam : ℂ) • 1 - dilation B)⁻¹
    have : (J * X * J) ^ 2 = J * X ^ 2 * J := by
      rw [sq, sq]
      calc J * X * J * (J * X * J) = J * X * (J * J) * X * J := by noncomm_ring
        _ = J * (X * X) * J := by rw [hJJ]; noncomm_ring
    rw [this, Matrix.trace_mul_cycle, hJJ, one_mul]
  rw [trace_resolvent_sq hK h] at htr
  have hpos : ∀ i, 0 < lam + hK.eigenvalues i := fun i => by
    have := (neg_le_abs _).trans (abs_eigenvalue_le hK i)
    linarith
  have key : ((((lam : ℂ) • 1 + dilation B)⁻¹ ^ 2)).trace
      = (eigSum (fun i => -hK.eigenvalues i) lam : ℂ) := by
    set U := hK.eigenvectorUnitary
    set φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) U
    set d : Fin M ⊕ Fin M → ℂ := fun i => (lam : ℂ) + (hK.eigenvalues i : ℂ)
    have hd : ∀ i, d i ≠ 0 := fun i => by
      have := (hpos i).ne'
      simp only [d]
      exact_mod_cast this
    have hsub : (lam : ℂ) • 1 + dilation B = φ (Matrix.diagonal d) := by
      have e : Matrix.diagonal d = (lam : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)
          + Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues) := by
        rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_add]
        rfl
      rw [e, map_add, map_smul, map_one, ← hK.spectral_theorem]
    have hinv' : (φ (Matrix.diagonal d))⁻¹ = φ (Matrix.diagonal fun i => (d i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← map_mul, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * (d i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (hd i)
      rw [this, Matrix.diagonal_one, map_one]
    have htr' : ∀ X, (φ X).trace = X.trace := fun X => by
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
        one_mul]
    rw [hsub, hinv', ← map_pow, htr', Matrix.diagonal_pow, Matrix.trace_diagonal, eigSum]
    push_cast
    simp [d, inv_pow]
  rw [key] at htr
  exact_mod_cast htr

private lemma isPoleLevel_iff {Cop lam : ℝ} (B : Matrix (Fin M) (Fin M) ℂ) :
    M6.IsPoleLevel Cop (dilation B) lam ↔ ‖dilation B‖ < lam ∧
      (2 * (M : ℝ))⁻¹ * eigSum (isHermitian_dil B).eigenvalues lam = ((Cop / 16) ^ 2)⁻¹ := by
  unfold M6.IsPoleLevel
  rw [matOpNorm_eq_norm]
  refine and_congr_right fun h => ?_
  rw [trace_resolvent_sq (isHermitian_dil B) h, ← Complex.ofReal_inj]
  push_cast
  rfl

private lemma eigSum_const (lam a : ℝ) (μ : Fin M ⊕ Fin M → ℝ) (h : ∀ i, ((lam - μ i) ^ 2)⁻¹ ≤ a) :
    eigSum μ lam ≤ 2 * M * a := by
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  simp [two_mul]

private lemma level_bounds (hM : 1 ≤ M) {Cop lam : ℝ} (hC : 16 < Cop)
    (B : Matrix (Fin M) (Fin M) ℂ) (h : M6.IsPoleLevel Cop (dilation B) lam) :
    Cop / 16 ≤ lam ∧ lam ≤ Cop / 16 + ‖dilation B‖ := by
  rw [isPoleLevel_iff] at h
  obtain ⟨h1, h2⟩ := h
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hK := isHermitian_dil B
  set c := Cop / 16 with hc
  have hc0 : 0 < c := by
    rw [hc]
    linarith
  have hM0 : (0 : ℝ) < 2 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hlam : 0 < lam := (norm_nonneg _).trans_lt h1
  have hS : eigSum hK.eigenvalues lam = 2 * M * (c ^ 2)⁻¹ := by
    rw [← h2, mul_inv_cancel_left₀ hM0.ne']
  constructor
  · have hJ : 2 * M * (lam ^ 2)⁻¹ * 2 ≤ eigSum hK.eigenvalues lam
        + eigSum (fun i => -hK.eigenvalues i) lam := by
      unfold eigSum
      rw [← Finset.sum_add_distrib]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun _ => 2 * (lam ^ 2)⁻¹)
        fun i _ => ?_)
      · simp
        ring
      · have hi := (abs_eigenvalue_le hK i).trans_lt h1
        rw [abs_lt] at hi
        set m := hK.eigenvalues i
        have a : 0 < lam - m := by linarith
        have b : 0 < lam - -m := by linarith
        have e : ((lam - m) ^ 2)⁻¹ + ((lam - -m) ^ 2)⁻¹ - 2 * (lam ^ 2)⁻¹
            = 2 * m ^ 2 * (3 * lam ^ 2 - m ^ 2)
              / (lam ^ 2 * ((lam - m) ^ 2 * (lam - -m) ^ 2)) := by
          have a' := a.ne'
          have b' := b.ne'
          have l' := hlam.ne'
          field_simp
          ring
        have hm : m ^ 2 ≤ lam ^ 2 := by nlinarith only [hi.1, hi.2]
        have : 0 ≤ 2 * m ^ 2 * (3 * lam ^ 2 - m ^ 2)
              / (lam ^ 2 * ((lam - m) ^ 2 * (lam - -m) ^ 2)) :=
          div_nonneg (mul_nonneg (by positivity) (by nlinarith only [hm, sq_nonneg lam]))
            (by positivity)
        linarith
    rw [eigSum_neg B h1, hS] at hJ
    have h3 : (lam ^ 2)⁻¹ ≤ (c ^ 2)⁻¹ := by
      refine le_of_mul_le_mul_left (a := 2 * (M : ℝ) * 2) ?_ (by positivity)
      linarith
    rw [inv_le_inv₀ (by positivity) (by positivity)] at h3
    exact le_of_pow_le_pow_left₀ two_ne_zero hlam.le h3
  · by_contra hlt
    rw [not_le] at hlt
    have h3 : eigSum hK.eigenvalues lam < eigSum hK.eigenvalues (c + ‖dilation B‖) :=
      eigSum_strictAnti hK (by linarith) hlt
    have h4 : eigSum hK.eigenvalues (c + ‖dilation B‖) ≤ 2 * M * (c ^ 2)⁻¹ := by
      refine eigSum_const _ _ _ fun i => ?_
      have := (le_abs_self _).trans (abs_eigenvalue_le hK i)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc0.le (by linarith) 2)
    linarith

private lemma existsUnique_level (hM : 1 ≤ M) {Cop : ℝ} (hC : 16 < Cop)
    (B : Matrix (Fin M) (Fin M) ℂ) : ∃! lam : ℝ, M6.IsPoleLevel Cop (dilation B) lam := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hK := isHermitian_dil B
  set c := Cop / 16 with hc
  have hc1 : 1 < c := by
    rw [hc]
    linarith
  have hc0 : 0 < c := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < 2 * M := by linarith
  set s := √(2 * M) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hM0
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt]
    linarith
  set a := ‖dilation B‖ + c / s with ha
  set b := ‖dilation B‖ + c with hb
  have haK : ‖dilation B‖ < a := by
    have : 0 < c / s := div_pos hc0 hs0
    linarith
  have hab : a ≤ b := by
    have : c / s ≤ c := div_le_self hc0.le hs1
    linarith
  have hcont : ContinuousOn (eigSum hK.eigenvalues) (Set.Icc a b) := fun x hx =>
    (hasDerivAt_eigSum hK (haK.trans_le hx.1)).continuousAt.continuousWithinAt
  have hb' : eigSum hK.eigenvalues b ≤ 2 * M * (c ^ 2)⁻¹ := by
    refine eigSum_const _ _ _ fun i => ?_
    have := (le_abs_self _).trans (abs_eigenvalue_le hK i)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc0.le (by linarith) 2)
  have ha' : 2 * M * (c ^ 2)⁻¹ ≤ eigSum hK.eigenvalues a := by
    have e : 2 * (M : ℝ) * (c ^ 2)⁻¹ = (((c / s) ^ 2)⁻¹ : ℝ) := by
      have hs2 : s ^ 2 = 2 * M := Real.sq_sqrt hM0.le
      rw [div_pow c s, inv_div, hs2, div_eq_mul_inv]
    obtain ⟨i, hi⟩ := exists_abs_eigenvalue_eq hK
    rw [e]
    rcases le_total 0 (hK.eigenvalues i) with h0 | h0
    · rw [abs_of_nonneg h0] at hi
      have e1 : a - hK.eigenvalues i = c / s := by
        rw [hi, ha]
        ring
      rw [← e1]
      exact Finset.single_le_sum (f := fun i => ((a - hK.eigenvalues i) ^ 2)⁻¹)
        (fun j _ => by positivity) (Finset.mem_univ i)
    · rw [abs_of_nonpos h0] at hi
      have e1 : a - -hK.eigenvalues i = c / s := by
        rw [hi, ha]
        ring
      rw [← e1, ← eigSum_neg B haK]
      exact Finset.single_le_sum (f := fun i => ((a - -hK.eigenvalues i) ^ 2)⁻¹)
        (fun j _ => by positivity) (Finset.mem_univ i)
  obtain ⟨lam, hl, hlv⟩ := intermediate_value_Icc' hab hcont ⟨hb', ha'⟩
  have hl1 : ‖dilation B‖ < lam := haK.trans_le hl.1
  have hL : M6.IsPoleLevel Cop (dilation B) lam := by
    rw [isPoleLevel_iff]
    exact ⟨hl1, by rw [hlv, ← hc, inv_mul_cancel_left₀ hM0.ne']⟩
  refine ⟨lam, hL, fun y hy' => ?_⟩
  have hy : M6.IsPoleLevel Cop (dilation B) y := hy'
  rw [isPoleLevel_iff] at hy hL
  have he : eigSum hK.eigenvalues y = eigSum hK.eigenvalues lam :=
    mul_left_cancel₀ (inv_ne_zero hM0.ne') (hy.2.trans hL.2.symm)
  rcases lt_trichotomy y lam with h | h | h
  · exact absurd he (eigSum_strictAnti hK hy.1 h).ne'
  · exact h
  · exact absurd he (eigSum_strictAnti hK hl1 h).ne

/-- The dilation as a continuous real-linear map. -/
private noncomputable def dilCLM (M : ℕ) :
    Matrix (Fin M) (Fin M) ℂ →L[ℝ] Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := dilation
      map_add' := fun A B => by
        simp [dilation, Matrix.fromBlocks_add, Matrix.conjTranspose_add]
      map_smul' := fun r A => by
        simp [dilation, Matrix.fromBlocks_smul, Matrix.conjTranspose_smul] }

private lemma exists_smooth_level (hM : 1 ≤ M) {Cop : ℝ} (hC : 16 < Cop) :
    ∃ F : Matrix (Fin M) (Fin M) ℂ → ℝ,
      (∀ B : Matrix (Fin M) (Fin M) ℂ, M6.IsPoleLevel Cop (dilation B) (F B)) ∧
        ContDiff ℝ (⊤ : ℕ∞) F := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hex := fun B : Matrix (Fin M) (Fin M) ℂ => existsUnique_level hM hC B
  choose F hF huniq using hex
  refine ⟨F, hF, contDiff_iff_contDiffAt.2 fun B₀ => ?_⟩
  have hM0 : (0 : ℝ) < 2 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  set A : Matrix (Fin M) (Fin M) ℂ × ℝ → Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
    fun p => (p.2 : ℂ) • 1 - dilation p.1
  set T : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Complex.reLm.comp
      ((Matrix.traceLinearMap (Fin M ⊕ Fin M) ℂ ℂ).restrictScalars ℝ))
  set Φ : Matrix (Fin M) (Fin M) ℂ × ℝ → ℝ :=
    fun p => (2 * (M : ℝ))⁻¹ * T (Ring.inverse (A p) ^ 2)
  set u : Matrix (Fin M) (Fin M) ℂ × ℝ := (B₀, F B₀)
  have hΦ : ∀ (B : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ), ‖dilation B‖ < lam →
      Φ (B, lam) = (2 * (M : ℝ))⁻¹ * eigSum (isHermitian_dil B).eigenvalues lam := by
    intro B lam h
    have := trace_resolvent_sq (isHermitian_dil B) h
    rw [Matrix.nonsing_inv_eq_ringInverse] at this
    change (2 * (M : ℝ))⁻¹ * (Matrix.trace (Ring.inverse ((lam : ℂ) • 1 - dilation B) ^ 2)).re = _
    rw [this, Complex.ofReal_re]
  have h0 := (isPoleLevel_iff B₀).1 (hF B₀)
  have hunit : IsUnit (A u) := by
    have hK := isHermitian_dil B₀
    have hdet : IsUnit (A u).det := by
      have hne : (A u).det ≠ 0 := by
        intro hz
        obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
        have e : dilation B₀ *ᵥ v = (F B₀ : ℂ) • v := by
          simp only [A, u, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            sub_eq_zero] at hv0
          exact hv0.symm
        have hn : ‖WithLp.toLp 2 (dilation B₀ *ᵥ v)‖ ≤ ‖dilation B₀‖ * ‖WithLp.toLp 2 v‖ :=
          Matrix.l2_opNorm_mulVec (dilation B₀) (WithLp.toLp 2 v)
        rw [e, WithLp.toLp_smul, norm_smul, Complex.norm_real,
          Real.norm_eq_abs] at hn
        have hv' : 0 < ‖WithLp.toLp 2 v‖ := by
          rw [norm_pos_iff]
          simpa using hv
        have := le_of_mul_le_mul_right hn hv'
        exact absurd ((le_abs_self _).trans this) (not_le.2 h0.1)
      exact isUnit_iff_ne_zero.2 hne
    exact (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hAsm : ContDiff ℝ (⊤ : ℕ∞) A := by
    have e : A = fun p => p.2 • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)
        - dilCLM M p.1 := by
      funext p
      simp only [A, Complex.coe_smul]
      rfl
    rw [e]
    exact (contDiff_snd.smul contDiff_const).sub ((dilCLM M).contDiff.comp contDiff_fst)
  have hΦsm : ContDiffAt ℝ (⊤ : ℕ∞) Φ u := by
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => Ring.inverse (A p)) u := by
      have h1 := contDiffAt_ringInverse ℝ (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hunit.unit
      rw [hunit.unit_spec] at h1
      exact h1.comp u hAsm.contDiffAt
    exact contDiffAt_const.mul (T.contDiff.contDiffAt.comp u (hinv.pow 2))
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  set d : ℝ := (2 * (M : ℝ))⁻¹ * ∑ i, -(2 * (F B₀ - (isHermitian_dil B₀).eigenvalues i))
    / ((F B₀ - (isHermitian_dil B₀).eigenvalues i) ^ 2) ^ 2 with hd
  have hd0 : d ≠ 0 := by
    refine (mul_neg_of_pos_of_neg (inv_pos.2 hM0) ?_).ne
    refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
    have := sub_eigenvalue_pos (isHermitian_dil B₀) h0.1 i
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hder : HasDerivAt (fun lam => Φ (B₀, lam)) d (F B₀) := by
    refine ((hasDerivAt_eigSum (isHermitian_dil B₀) h0.1).const_mul _).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h0.1] with lam hl
    exact hΦ B₀ lam hl
  have hpart : HasDerivAt (fun lam => Φ (B₀, lam)) (fderiv ℝ Φ u (0, 1)) (F B₀) :=
    (hΦsm.differentiableAt hn).hasFDerivAt.comp_hasDerivAt (F B₀)
      ((hasDerivAt_const (F B₀) B₀).prodMk (hasDerivAt_id (F B₀)))
  have if₂ : (fderiv ℝ Φ u ∘L .inr ℝ (Matrix (Fin M) (Fin M) ℂ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    simp [hpart.unique hder]
  set ψ := hΦsm.implicitFunction hn if₂
  have hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ B₀ := hΦsm.contDiffAt_implicitFunction hn if₂
  refine hψ.congr_of_eventuallyEq ?_
  have hψ0 : ψ B₀ = F B₀ := hΦsm.implicitFunction_apply_self hn if₂
  have hlt : ∀ᶠ B in 𝓝 B₀, ‖dilation B‖ < ψ B := by
    have c1 : ContinuousAt (fun B => ‖dilation B‖) B₀ :=
      (dilCLM M).continuous.norm.continuousAt
    refine c1.eventually_lt hψ.continuousAt ?_
    rw [hψ0]
    exact h0.1
  filter_upwards [hlt, hΦsm.eventually_apply_implicitFunction hn if₂] with B h1 h2
  refine (huniq B (ψ B) ((isPoleLevel_iff B).2 ⟨h1, ?_⟩)).symm
  rw [← hΦ B _ h1]
  refine h2.trans ?_
  rw [hΦ B₀ (F B₀) h0.1]
  exact h0.2

private lemma norm_le_norm_dilation (Z : Matrix (Fin M) (Fin M) ℂ) : ‖Z‖ ≤ ‖dilation Z‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set w : Fin M ⊕ Fin M → ℂ := Sum.elim 0 (WithLp.ofLp v)
  have hw : ‖WithLp.toLp 2 w‖ = ‖v‖ := by
    simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type, w]
  have hz : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z v‖ = ‖WithLp.toLp 2 (dilation Z *ᵥ w)‖ := by
    have e : dilation Z *ᵥ w = Sum.elim (Z *ᵥ WithLp.ofLp v) 0 := by
      simp [dilation, Matrix.fromBlocks_mulVec, w, Function.comp_def]
      exact congrArg _ (Matrix.mulVec_zero _)
    rw [e]
    simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type, Matrix.ofLp_toEuclideanCLM]
  rw [hz]
  have := Matrix.l2_opNorm_mulVec (dilation Z) (WithLp.toLp 2 w)
  rw [WithLp.ofLp_toLp, hw] at this
  exact this

theorem proof : Stmt := by
  intro M hM Cop hC
  refine ⟨?_, exists_smooth_level hM hC, ?_⟩
  · intro r B hr
    have e : ((r : ℝ) : ℂ) • dilation B = dilation (((r : ℝ) : ℂ) • B) := by
      simp [dilation, Matrix.fromBlocks_smul, Matrix.conjTranspose_smul]
    change (∃! lam : ℝ, M6.IsPoleLevel Cop (((r : ℝ) : ℂ) • dilation B) lam) ∧ _
    rw [e]
    exact ⟨existsUnique_level hM hC _, fun lam h => level_bounds hM hC _ h⟩
  · intro Λ Cpr q h hCpr hq hh G x y lam hl hle
    have hp : 0 < profile Cpr q h x.1 y.1 := by
      unfold profile
      have : 0 ≤ (supDist x.1 y.1 : ℝ) / (Cpr * q * h) := by positivity
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (by linarith) _)
    set p := profile Cpr q h x.1 y.1 with hpd
    have h1 : ‖M6.scaledDilation Cpr q h G x y‖ < lam := hl.1
    unfold M6.scaledDilation at h1
    rw [← hpd, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hp.le),
      inv_mul_eq_div, div_lt_iff₀ hp] at h1
    rw [matOpNorm_eq_norm]
    exact (norm_le_norm_dilation _).trans (h1.le.trans (mul_le_mul_of_nonneg_right hle hp.le))

end QD.M6PoleLevelClaim
