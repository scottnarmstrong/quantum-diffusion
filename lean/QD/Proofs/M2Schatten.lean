module

public import QD.Proofs.M2Schatten.Deriv
public import QD.Proofs.M2Schatten.Converge
public import QD.Statements.M2.M2DilationClaim
public import QD.Statements.Background.ItoFormula
public import QD.Lib.Ito
public import QD.Lib.ItoTools
public import QD.Lib.SchattenZero
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Proof of `QD.M2Schatten.Stmt` (Lemma 6.7) 

`F = F_q^{1/q}` with `F_q(Z) = Tr (Z^*Z)^q`. The derivatives are taken of the polynomial `F_q` directly (the dilation claim is
not used); the second-order terms are estimated in eigenbases of `Z^*Z` and `ZZ^*`. The integrated inequality follows from
Itô's formula for `(F_q + ε)^{1/q}` and `ε → 0`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal ENNReal Topology ComplexOrder

namespace QD.M2Schatten

open QD.Lib.SchattenZero

section Pointwise

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma sqSchatten_eq_reg {q : ℕ} (hq : 1 ≤ q) : (sqSchatten q : (m → n → ℂ) → ℝ) = reg q 0 := by
  funext Z
  change schattenNorm (2 * q) (Matrix.of Z) ^ 2 = (Fq q Z + 0) ^ (1 / q : ℝ)
  rw [add_zero]
  exact schattenNorm_sq_eq hq _

lemma Fq_nonneg (q : ℕ) (Z : m → n → ℂ) : 0 ≤ Fq q Z :=
  trPow_nonneg _ _

lemma eq_zero_of_Fq_eq_zero {q : ℕ} (hq : 1 ≤ q) {Z : m → n → ℂ} (h : Fq q Z = 0) : Z = 0 :=
  Matrix.of.injective (eq_zero_of_trPow_eq_zero hq h)

omit [DecidableEq m] [DecidableEq n] in
lemma hs2_of_le (H : m → n → ℂ) : hs2 (Matrix.of H) ≤ (Fintype.card m * Fintype.card n : ℕ) * ‖H‖ ^ 2 := by
  have h : ∀ i j, ‖H i j‖ ^ 2 ≤ ‖H‖ ^ 2 := fun i j =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)) 2
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp [mul_assoc]

omit [DecidableEq m] [DecidableEq n] in
lemma sqrt_hs2_of_le (H : m → n → ℂ) :
    √(hs2 (Matrix.of H)) ≤ √((Fintype.card m * Fintype.card n : ℕ) : ℝ) * ‖H‖ := by
  refine (Real.sqrt_le_sqrt (hs2_of_le H)).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma hasFDerivAt_sqSchatten_zero {q : ℕ} (hq : 1 ≤ q) :
    HasFDerivAt (sqSchatten q : (m → n → ℂ) → ℝ) (0 : (m → n → ℂ) →L[ℝ] ℝ) 0 := by
  have hb : ∀ Z : m → n → ℂ, ‖sqSchatten q Z‖ ≤ (Fintype.card m * Fintype.card n : ℕ) * ‖‖Z‖ ^ 2‖ := by
    intro Z
    have e : sqSchatten q Z = Fq q Z ^ (1 / q : ℝ) := by
      rw [sqSchatten_eq_reg hq]
      simp only [reg, add_zero]
    rw [e, Real.norm_of_nonneg (Real.rpow_nonneg (Fq_nonneg _ _) _), Real.norm_of_nonneg (sq_nonneg _)]
    exact (trPow_rpow_le_hs2 hq _).trans (hs2_of_le Z)
  have h0 : sqSchatten q (0 : m → n → ℂ) = 0 := by
    have := hb 0
    simpa using this
  have h1 : (sqSchatten q : (m → n → ℂ) → ℝ) =O[𝓝 0] fun Z => ‖Z‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound _ (Eventually.of_forall hb)
  have h2 := h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (E' := m → n → ℂ) one_lt_two)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa [h0] using h2

omit [DecidableEq m] in
lemma dReg_zero {q : ℕ} (ε : ℝ) (H : m → n → ℂ) : dReg q ε (0 : m → n → ℂ) H = 0 := by
  have h : Matrix.of (0 : m → n → ℂ) = 0 := rfl
  simp [dReg, h]

lemma differentiableAt_sqSchatten {q : ℕ} (hq : 1 ≤ q) (Z : m → n → ℂ) :
    DifferentiableAt ℝ (sqSchatten q) Z := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · exact (hasFDerivAt_sqSchatten_zero hq).differentiableAt
  rw [sqSchatten_eq_reg hq]
  refine (contDiffAt_reg q 0 Z ?_).differentiableAt (by norm_num)
  rw [add_zero]
  exact fun h => hZ (eq_zero_of_Fq_eq_zero hq h)

lemma fderiv_sqSchatten {q : ℕ} (hq : 1 ≤ q) (Z H : m → n → ℂ) : fderiv ℝ (sqSchatten q) Z H = dReg q 0 Z H := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · rw [(hasFDerivAt_sqSchatten_zero hq).fderiv, dReg_zero, zero_apply]
  rw [sqSchatten_eq_reg hq]
  refine fderiv_reg hq 0 Z H ?_
  rw [add_zero]
  exact fun h => hZ (eq_zero_of_Fq_eq_zero hq h)

/-! ### (i) The gradient -/

lemma exists_gradient {q : ℕ} (hq : 1 ≤ q) (Z : m → n → ℂ) :
    ∃ (L : (m → n → ℂ) →L[ℝ] ℝ) (Γ : Matrix m n ℂ),
      HasFDerivAt (sqSchatten q) L Z ∧ (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm ((2 * q) / (2 * q - 1)) Γ = 2 * schattenNorm (2 * q) (Matrix.of Z) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * q : ℝ)) * schattenNorm (2 * q) (Matrix.of Z) := by
  set M := Matrix.of Z with hM
  set c : ℝ := 2 * Fq q Z ^ ((1 / q : ℝ) - 1) with hc
  set Γ : Matrix m n ℂ := (c : ℂ) • (M * (Mᴴ * M) ^ (q - 1)) with hΓ
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  set r : ℝ := (2 * q) / (2 * q - 1) with hr
  have h2q : (0 : ℝ) < 2 * q - 1 := by linarith
  have hr0 : 0 < r := div_pos (by positivity) h2q
  refine ⟨fderiv ℝ (sqSchatten q) Z, Γ, (differentiableAt_sqSchatten hq Z).hasFDerivAt, fun Z' => ?_, ?_⟩
  · rw [fderiv_sqSchatten hq]
    have hh : ((Mᴴ * M) ^ (q - 1))ᴴ = (Mᴴ * M) ^ (q - 1) :=
      ((Matrix.isHermitian_conjTranspose_mul_self M).pow (q - 1)).eq
    have e : Γᴴ * Matrix.of Z' = (c : ℂ) • ((Mᴴ * M) ^ (q - 1) * (Mᴴ * Matrix.of Z')) := by
      rw [hΓ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hh, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [e, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [dReg, add_zero, ← hM, hc]
  rcases eq_or_ne Z 0 with hZ | hZ
  · have hM0 : M = 0 := by rw [hM, hZ]; rfl
    have hΓ0 : Γ = 0 := by rw [hΓ, hM0, Matrix.zero_mul, smul_zero]
    have h2 : (0 : ℝ) < 2 * q := by positivity
    rw [hΓ0, hM0, schattenNorm_zero' hr0, schattenNorm_zero' one_pos, schattenNorm_zero' h2]
    simp
  have hF : 0 < Fq q Z := (Fq_nonneg q Z).lt_of_ne' fun h => hZ (eq_zero_of_Fq_eq_zero hq h)
  obtain ⟨d⟩ := nonempty_diag M
  have hFd : Fq q Z = ∑ i, d.a i ^ q := d.trPow_eq q
  have hc0 : 0 ≤ c := mul_nonneg zero_le_two (Real.rpow_nonneg hF.le _)
  have hN : schattenNorm (2 * q) M = Fq q Z ^ (1 / (2 * q : ℝ)) := by
    rw [schattenNorm_of_udiag M d.U d.a d.hA, hFd]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
  have hgram : Γᴴ * Γ = udiag d.U (fun i => c ^ 2 * d.a i ^ (2 * q - 1)) := d.gram_grad q hq c
  have hterm : ∀ (s : ℝ) (i : n), (c ^ 2 * d.a i ^ (2 * q - 1)) ^ (s / 2) =
      c ^ s * d.a i ^ ((2 * q - 1 : ℝ) * (s / 2)) := by
    intro s i
    have h1 : (c ^ 2) ^ (s / 2) = c ^ s := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc0]
      congr 1
      push_cast
      ring
    have h2 : (d.a i ^ (2 * q - 1)) ^ (s / 2) = d.a i ^ ((2 * q - 1 : ℝ) * (s / 2)) := by
      rw [← Real.rpow_natCast (d.a i), ← Real.rpow_mul (d.ha i), Nat.cast_sub (by omega : 1 ≤ 2 * q)]
      push_cast
      rfl
    rw [Real.mul_rpow (sq_nonneg _) (pow_nonneg (d.ha i) _), h1, h2]
  have hFp : c * Fq q Z ^ (1 / r) = 2 * Fq q Z ^ (1 / (2 * q : ℝ)) := by
    rw [hc, mul_assoc, ← Real.rpow_add hF]
    congr 2
    rw [hr, one_div_div]
    field_simp
    ring
  constructor
  · have he : (2 * q - 1 : ℝ) * (r / 2) = q := by
      rw [hr]
      field_simp
    rw [schattenNorm_of_udiag Γ d.U _ hgram, hN]
    have hs : ∑ i, (c ^ 2 * d.a i ^ (2 * q - 1)) ^ (r / 2) = c ^ r * Fq q Z := by
      rw [hFd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hterm, he, Real.rpow_natCast]
    rw [hs, Real.mul_rpow (Real.rpow_nonneg hc0 _) hF.le, one_div r, Real.rpow_rpow_inv hc0 hr0.ne',
      ← one_div, hFp]
  · rw [schattenNorm_of_udiag Γ d.U _ hgram, hN, div_one, Real.rpow_one]
    set t := Finset.univ.filter fun i => d.a i ≠ 0 with ht
    have hrank : M.rank = t.card := by
      have hU : IsUnit (d.U : Matrix n n ℂ).det :=
        Matrix.isUnit_det_of_left_inverse (unitary_star_mul d.U)
      have hU' : IsUnit ((d.U : Matrix n n ℂ)ᴴ).det :=
        Matrix.isUnit_det_of_left_inverse (unitary_mul_star d.U)
      rw [← Matrix.rank_conjTranspose_mul_self, d.hA, udiag,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU', Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU,
        Matrix.rank_diagonal, Fintype.card_subtype, ht]
      simp only [ne_eq, Complex.ofReal_eq_zero]
    have hsum : ∑ i, (c ^ 2 * d.a i ^ (2 * q - 1)) ^ ((1 : ℝ) / 2) = c * ∑ i ∈ t, d.a i ^ ((q : ℝ) / r) := by
      have he : (2 * q - 1 : ℝ) * (1 / 2) = q / r := by
        rw [hr]
        field_simp
      simp only [hterm, Real.rpow_one, ← Finset.mul_sum, he]
      congr 1
      rw [ht, Finset.sum_filter_of_ne]
      intro i _ h h0
      apply h
      rw [h0, Real.zero_rpow (div_ne_zero hq0 hr0.ne')]
    have hconj : Real.HolderConjugate (2 * q) r := by
      rw [Real.holderConjugate_iff]
      refine ⟨by linarith, ?_⟩
      rw [hr, inv_div]
      field_simp
      ring
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg t (f := fun _ => (1 : ℝ)) (g := fun i => d.a i ^ ((q : ℝ) / r))
      hconj (fun _ _ => zero_le_one) (fun i _ => Real.rpow_nonneg (d.ha i) _)
    have h1 : ∑ i ∈ t, (d.a i ^ ((q : ℝ) / r)) ^ r = ∑ i ∈ t, d.a i ^ q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (d.ha i), div_mul_cancel₀ _ hr0.ne', Real.rpow_natCast]
    have h2 : ∑ i ∈ t, d.a i ^ q ≤ Fq q Z := by
      rw [hFd]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => pow_nonneg (d.ha i) _
    simp only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, h1] at hH
    rw [hsum, hrank]
    have h3 : (∑ i ∈ t, d.a i ^ q) ^ (1 / r) ≤ Fq q Z ^ (1 / r) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (d.ha i) _) h2 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_left h3
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hc0
    refine h4.trans_eq ?_
    rw [mul_left_comm, hFp]
    ring

/-! ### (ii) The second derivatives -/

/-- The bound `4 q max(‖∑B^*B‖_q, ‖∑BB^*‖_q)`. -/
noncomputable def bnd {κ : Type} [Fintype κ] (q : ℕ) (B : κ → Matrix m n ℂ) : ℝ :=
  4 * q * max (schattenNorm q (∑ i, (B i)ᴴ * B i)) (schattenNorm q (∑ i, B i * (B i)ᴴ))

lemma half_sum_fderiv2_le (hS : QD.SchattenInequalities.Stmt) {κ : Type} [Fintype κ] {q : ℕ} (hq : 1 ≤ q)
    (ε : ℝ) (hε : 0 ≤ ε) (B : κ → Matrix m n ℂ) (Z : m → n → ℂ) (h : 0 < Fq q Z + ε) :
    (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ (reg q ε)) Z (B i : m → n → ℂ) (B i : m → n → ℂ) ≤ bnd q B := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  set X := max (schattenNorm q (∑ i, (B i)ᴴ * B i)) (schattenNorm q (∑ i, B i * (B i)ᴴ)) with hX
  have hX0 : 0 ≤ X := by
    refine le_trans ?_ (le_max_left _ _)
    unfold schattenNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg _ _) _) _
  set p : ℝ := (1 / q : ℝ) - 1 with hp
  set e : ℝ := (q - 1 : ℝ) / q with he
  have hp0 : (Fq q Z + ε) ^ p * Fq q Z ^ e ≤ 1 := by
    have h1 : Fq q Z ^ e ≤ (Fq q Z + ε) ^ e :=
      Real.rpow_le_rpow (Fq_nonneg _ _) (by linarith) (div_nonneg (by linarith) (by positivity))
    have h2 : p + e = 0 := by
      rw [hp, he]
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h.le _)).trans_eq ?_
    rw [← Real.rpow_add h, h2, Real.rpow_zero]
  have hsum := sum_secondBound_le hS hq (Matrix.of Z) B
  change _ ≤ 2 * Fq q Z ^ e * X at hsum
  have h1 : ∑ i, fderiv ℝ (fderiv ℝ (reg q ε)) Z (B i : m → n → ℂ) (B i : m → n → ℂ) ≤
      (1 / q : ℝ) * (Fq q Z + ε) ^ p * (4 * (q : ℝ) ^ 2 * ∑ i, secondBound q (Matrix.of Z) (B i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => fderiv2_reg_le hq ε Z _ h
  have h2 : (1 / q : ℝ) * (Fq q Z + ε) ^ p * (4 * (q : ℝ) ^ 2 * ∑ i, secondBound q (Matrix.of Z) (B i)) =
      4 * q * ((Fq q Z + ε) ^ p * ∑ i, secondBound q (Matrix.of Z) (B i)) := by
    field_simp
  have h3 : (Fq q Z + ε) ^ p * ∑ i, secondBound q (Matrix.of Z) (B i) ≤ 2 * X := by
    refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg h.le _)).trans ?_
    have := mul_le_mul_of_nonneg_right hp0 (show 0 ≤ 2 * X by linarith)
    linarith only [this]
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 * q by positivity)
  unfold bnd
  rw [← hX]
  linarith only [h1, h2, h4]

/-! ### The bound and the dominator -/

lemma schattenNorm_le_trace {T : Matrix n n ℂ} (hT : T.PosSemidef) {q : ℕ} (hq : 1 ≤ q) :
    schattenNorm q T ≤ T.trace.re := by
  obtain ⟨U, hU⟩ := exists_udiag hT.isHermitian
  set μ := hT.isHermitian.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := hT.eigenvalues_nonneg
  rw [hU, schattenNorm_udiag U μ hμ0 q, trace_udiag, Complex.ofReal_re]
  have hs : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ => hμ0 i
  have h : ∑ i, μ i ^ q ≤ (∑ i, μ i) ^ q := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [pow_succ', Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hμ0 i)
      (Finset.single_le_sum (fun j _ => hμ0 j) (Finset.mem_univ i)) k) (hμ0 i)
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (hμ0 i) _) h (by positivity)).trans_eq ?_
  rw [one_div, Real.pow_rpow_inv_natCast hs (by omega)]

variable {κ : Type} [Fintype κ]

lemma bnd_nonneg (q : ℕ) (B : κ → Matrix m n ℂ) : 0 ≤ bnd q B := by
  refine mul_nonneg (by positivity) (le_trans ?_ (le_max_left _ _))
  unfold schattenNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg _ _) _) _

lemma bnd_le {q : ℕ} (hq : 1 ≤ q) (B : κ → Matrix m n ℂ) : bnd q B ≤ 4 * q * ∑ i, hs2 (B i) := by
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)
  · refine (schattenNorm_le_trace (Matrix.posSemidef_sum _ fun i _ =>
      Matrix.posSemidef_conjTranspose_mul_self _) hq).trans_eq ?_
    simp only [Matrix.trace_sum, Complex.re_sum, re_trace_conjTranspose_mul_self]
  · refine (schattenNorm_le_trace (Matrix.posSemidef_sum _ fun i _ =>
      Matrix.posSemidef_self_mul_conjTranspose _) hq).trans_eq ?_
    simp only [Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm, re_trace_conjTranspose_mul_self]

lemma continuous_bnd (q : ℕ) : Continuous fun x : κ → (m → n → ℂ) => bnd q fun i => Matrix.of (x i) := by
  have hm : ∀ i : κ, Continuous fun x : κ → (m → n → ℂ) => Matrix.of (x i) := fun i => continuous_apply i
  have h1 : Continuous fun x : κ → (m → n → ℂ) => ∑ i, (Matrix.of (x i))ᴴ * Matrix.of (x i) :=
    continuous_finsetSum _ fun i _ => (hm i).matrix_conjTranspose.matrix_mul (hm i)
  have h2 : Continuous fun x : κ → (m → n → ℂ) => ∑ i, Matrix.of (x i) * (Matrix.of (x i))ᴴ :=
    continuous_finsetSum _ fun i _ => (hm i).matrix_mul (hm i).matrix_conjTranspose
  have e : (fun x : κ → (m → n → ℂ) => bnd q fun i => Matrix.of (x i)) = fun x : κ → (m → n → ℂ) =>
      4 * q * max (((∑ i, (Matrix.of (x i))ᴴ * Matrix.of (x i)) ^ q).trace.re ^ (1 / q : ℝ))
        (((∑ i, Matrix.of (x i) * (Matrix.of (x i))ᴴ) ^ q).trace.re ^ (1 / q : ℝ)) := by
    funext x
    unfold bnd
    rw [schattenNorm_posSemidef (Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_conjTranspose_mul_self _),
      schattenNorm_posSemidef (Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_self_mul_conjTranspose _)]
  rw [e]
  refine continuous_const.mul (Continuous.max ?_ ?_)
  · exact (Complex.continuous_re.comp (h1.pow q).matrix_trace).rpow_const fun _ => Or.inr (by positivity)
  · exact (Complex.continuous_re.comp (h2.pow q).matrix_trace).rpow_const fun _ => Or.inr (by positivity)

/-- The bound of the gradients, uniform in `ε ∈ [0, 1]`. -/
noncomputable def gradBound (q : ℕ) (Z : m → n → ℂ) : ℝ :=
  2 * √(Fintype.card n) * (Fq q Z + 1) ^ ((1 / q : ℝ) / 2)

omit [DecidableEq m] in
lemma continuous_gradBound (q : ℕ) : Continuous (gradBound q : (m → n → ℂ) → ℝ) :=
  continuous_const.mul (((contDiff_Fq q).continuous.add continuous_const).rpow_const
    fun _ => Or.inr (by positivity))

lemma gradBound_nonneg (q : ℕ) (Z : m → n → ℂ) : 0 ≤ gradBound q Z :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (add_nonneg (Fq_nonneg _ _) zero_le_one) _)

lemma abs_dReg_le {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (Z H : m → n → ℂ) :
    |dReg q ε Z H| ≤ gradBound q Z * √(hs2 (Matrix.of H)) := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · rw [dReg_zero, abs_zero]
    exact mul_nonneg (gradBound_nonneg _ _) (Real.sqrt_nonneg _)
  have hF : 0 < Fq q Z := (Fq_nonneg q Z).lt_of_ne' fun h => hZ (eq_zero_of_Fq_eq_zero hq h)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  set M := Matrix.of Z with hM
  set K := Matrix.of H
  set p : ℝ := 1 / q with hp
  obtain ⟨d⟩ := nonempty_diag M
  have h1 : |(((Mᴴ * M) ^ (q - 1) * (Mᴴ * K)).trace).re| ≤
      √(hs2 (M * (Mᴴ * M) ^ (q - 1))) * √(hs2 K) := by
    have hh : ((Mᴴ * M) ^ (q - 1))ᴴ = (Mᴴ * M) ^ (q - 1) :=
      ((Matrix.isHermitian_conjTranspose_mul_self M).pow (q - 1)).eq
    have e : (Mᴴ * M) ^ (q - 1) * (Mᴴ * K) = (M * (Mᴴ * M) ^ (q - 1))ᴴ * K := by
      rw [Matrix.conjTranspose_mul, hh, Matrix.mul_assoc]
    rw [e]
    exact (Complex.abs_re_le_norm _).trans (norm_trace_conjTranspose_mul_le _ _)
  have h2 : √(hs2 (M * (Mᴴ * M) ^ (q - 1))) ≤ √(Fintype.card n) * Fq q Z ^ (1 - p / 2) := by
    refine (Real.sqrt_le_sqrt (d.hs2_grad hq)).trans_eq ?_
    change √((Fintype.card n : ℝ) * Fq q Z ^ ((2 * q - 1 : ℝ) / q)) = _
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (Fq q Z ^ _), ← Real.rpow_mul hF.le]
    congr 2
    rw [hp]
    field_simp
  have h3 : (Fq q Z + ε) ^ (p - 1) * Fq q Z ^ (1 - p / 2) ≤ (Fq q Z + 1) ^ (p / 2) := by
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one (by positivity)]
      exact hqr
    have hpos : 0 < Fq q Z + ε := by linarith
    have h4 : Fq q Z ^ (1 - p / 2) ≤ (Fq q Z + ε) ^ (1 - p / 2) :=
      Real.rpow_le_rpow hF.le (by linarith) (by linarith [show 0 ≤ p by positivity])
    refine (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hpos.le _)).trans ?_
    rw [← Real.rpow_add hpos, show p - 1 + (1 - p / 2) = p / 2 by ring]
    exact Real.rpow_le_rpow hpos.le (by linarith) (by positivity)
  have h0 : 0 ≤ (Fq q Z + ε) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
  unfold dReg gradBound
  rw [← hM, ← hp, abs_mul, abs_mul, abs_two, abs_of_nonneg h0]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)))
    (mul_nonneg zero_le_two h0)
  have h6 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 2 * √(Fintype.card n) * √(hs2 K) by positivity)
  refine h5.trans ?_
  linarith only [h6]

omit [DecidableEq m] in
lemma measurable_dReg (q : ℕ) (ε : ℝ) : Measurable fun x : (m → n → ℂ) × (m → n → ℂ) => dReg q ε x.1 x.2 := by
  have h1 : Continuous fun x : (m → n → ℂ) × (m → n → ℂ) => Matrix.of x.1 := continuous_fst
  have h2 : Continuous fun x : (m → n → ℂ) × (m → n → ℂ) => Matrix.of x.2 := continuous_snd
  have h3 : Continuous fun x : (m → n → ℂ) × (m → n → ℂ) =>
      ((((Matrix.of x.1)ᴴ * Matrix.of x.1) ^ (q - 1) * ((Matrix.of x.1)ᴴ * Matrix.of x.2)).trace).re :=
    Complex.continuous_re.comp (((h1.matrix_conjTranspose.matrix_mul h1).pow (q - 1)).matrix_mul
      (h1.matrix_conjTranspose.matrix_mul h2)).matrix_trace
  have h4 : Measurable fun x : (m → n → ℂ) × (m → n → ℂ) => (Fq q x.1 + ε) ^ ((1 / q : ℝ) - 1) :=
    (((contDiff_Fq q).continuous.comp continuous_fst).measurable.add_const ε).pow_const _
  exact (h4.const_mul 2).mul h3.measurable

lemma tendsto_dReg (q : ℕ) (hq : 1 ≤ q) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (Z H : m → n → ℂ) :
    Tendsto (fun k => dReg q (ε k) Z H) atTop (𝓝 (dReg q 0 Z H)) := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · simp only [dReg_zero]
    exact tendsto_const_nhds
  have hF : Fq q Z + 0 ≠ 0 := by
    rw [add_zero]
    exact fun h => hZ (eq_zero_of_Fq_eq_zero hq h)
  unfold dReg
  exact (((tendsto_const_nhds.add hε).rpow_const (Or.inl hF)).const_mul 2).mul_const _

omit [DecidableEq m] in
lemma tendsto_reg (q : ℕ) (hq : 1 ≤ q) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (Z : m → n → ℂ) :
    Tendsto (fun k => reg q (ε k) Z) atTop (𝓝 (reg q 0 Z)) := by
  unfold reg
  exact (tendsto_const_nhds.add hε).rpow_const (Or.inr (by positivity))

end Pointwise

/-! ### (iii) The integrated inequality -/

lemma integrated (hS : QD.SchattenInequalities.Stmt) (hIto : QD.ItoFormula.Stmt) (hex : QD.ItoIntegralExists.Stmt)
    (hiso : QD.ItoIsometry.Stmt) {q : ℕ} (hq : 1 ≤ q) {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type}
    [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {s₀ : ℝ≥0} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {Z N DZ : ℝ≥0 → Ω → (m → n → ℂ)} {B : κ → ℝ≥0 → Ω → Matrix m n ℂ}
    (hZ : IsStronglyProgressive ℱ Z) (hN : IsItoIntegral P ℱ W (fun i t ω => (B i t ω : m → n → ℂ)) N)
    (hDZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume s₀ t)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
      Z t ω = Z s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => DZ s ω) s₀ t) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => bnd q (fun i => B i s.toNNReal ω)) volume s₀ t) ∧
    ∃ NF : ℝ≥0 → Ω → ℝ,
      IsItoIntegral P ℱ W
        (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
          (fun ω' => fderiv ℝ (sqSchatten q) (Z s ω') (B i s ω' : m → n → ℂ)) ω) NF ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
        IntervalIntegrable (fun s : ℝ => fderiv ℝ (sqSchatten q) (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀ t ∧
        sqSchatten q (Z t ω) ≤ sqSchatten q (Z s₀ ω) + NF t ω +
          timeIntegral (fun s => fderiv ℝ (sqSchatten q) (Z s ω) (DZ s ω) + bnd q (fun i => B i s ω)) s₀ t := by
  have : IsProbabilityMeasure P := hW.1
  set Bp : κ → ℝ≥0 → Ω → (m → n → ℂ) := fun i t ω => (B i t ω : m → n → ℂ) with hBp
  replace hN : IsItoIntegral P ℱ W Bp N := hN
  -- the integrand `B` is progressive and square integrable
  have hBprog : ∀ i, IsStronglyProgressive ℱ (Bp i) := by
    intro i t
    let b := Module.finBasis ℝ (m → n → ℂ)
    have e : (fun p : Set.Iic t × Ω => Bp i p.1 p.2) = fun p => ∑ j, b.coord j (Bp i p.1 p.2) • b j :=
      funext fun p => (b.sum_repr _).symm
    rw [e]
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ => ((hN (b.coord j)).1 i t).smul_const (b j)
  set h2 : ℝ≥0 → Ω → ℝ := fun s ω => ∑ i, hs2 (B i s ω) with hh2
  have h2cont : Continuous fun x : κ → (m → n → ℂ) => ∑ i, hs2 (Matrix.of (x i)) := by
    unfold hs2
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((continuous_apply b).comp ((continuous_apply a).comp (continuous_apply i))).norm.pow 2
  have h2nn : ∀ s ω, 0 ≤ h2 s ω := fun s ω => Finset.sum_nonneg fun i _ => hs2_nonneg _
  have hBsq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => h2 s.toNNReal ω) volume 0 t := by
    have h : ∀ᵐ ω ∂P, ∀ (i : κ) (a : m) (c : n) (t : ℝ≥0),
        IntervalIntegrable (fun s : ℝ => ‖B i s.toNNReal ω a c‖ ^ 2) volume 0 t := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun c => ?_
      let π : (m → n → ℂ) →ₗ[ℝ] ℂ := (LinearMap.proj (R := ℝ) (φ := fun _ : n => ℂ) c).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : m => n → ℂ) a)
      filter_upwards [(hN (Complex.reLm.comp π)).2.1, (hN (Complex.imLm.comp π)).2.1] with ω h1 h3 t
      have e : (fun s : ℝ => ‖B i s.toNNReal ω a c‖ ^ 2) = fun s : ℝ =>
          (B i s.toNNReal ω a c).re ^ 2 + (B i s.toNNReal ω a c).im ^ 2 := by
        funext s
        rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
      rw [e]
      exact (h1 i t).add (h3 i t)
    filter_upwards [h] with ω hω t
    have e : (fun s : ℝ => h2 s.toNNReal ω) = ∑ i, ∑ a, ∑ c, fun s : ℝ => ‖B i s.toNNReal ω a c‖ ^ 2 := by
      funext s
      simp only [hh2, hs2, Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum _ fun i _ => IntervalIntegrable.sum _ fun a _ =>
      IntervalIntegrable.sum _ fun c _ => hω i a c t
  have hBm : ∀ ω, Measurable fun s : ℝ => fun i => Bp i s.toNNReal ω := fun ω =>
    measurable_pi_iff.2 fun i => (measurable_path (hBprog i) ω).measurable.comp measurable_real_toNNReal
  have hB0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => h2 s.toNNReal ω) volume s₀ t := by
    filter_upwards [hBsq] with ω hω t
    exact (hω s₀).symm.trans (hω t)
  have hbnd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ => bnd q (fun i => B i s.toNNReal ω)) volume s₀ t := by
    filter_upwards [hB0] with ω hω t
    refine IntervalIntegrable.mono_fun' ((hω t).const_mul (4 * q))
      ((continuous_bnd q).measurable.comp (hBm ω)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    change ‖bnd q (fun i => B i s.toNNReal ω)‖ ≤ _
    rw [Real.norm_of_nonneg (bnd_nonneg _ _)]
    exact bnd_le hq _
  refine ⟨hbnd, ?_⟩
  -- the integrands
  set A : Set (ℝ≥0 × Ω) := {p | s₀ ≤ p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ σ p.2} with hA
  set bf : ℝ → κ → ℝ≥0 → Ω → ℝ := fun ε i s ω =>
    {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator (fun ω' => dReg q ε (Z s ω') (Bp i s ω')) ω with hbf
  set g : ℝ≥0 → Ω → ℝ := fun s ω =>
    {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator (fun ω' => gradBound q (Z s ω') ^ 2 * h2 s ω') ω with hg
  have hAm : ∀ T : ℝ≥0, MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ T)]
      {p : Set.Iic T × Ω | s₀ ≤ (p.1 : ℝ≥0) ∧ ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ σ p.2} := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    exact (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)).inter
      (QD.Lib.ItoTools.measurableSet_le_stoppingTime hσ T)
  have hind : ∀ (f : ℝ≥0 → Ω → ℝ), IsStronglyProgressive ℱ f →
      IsStronglyProgressive ℱ (fun s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator (f s) ω) := by
    intro f hf T
    let : MeasurableSpace Ω := ℱ T
    exact (hf T).indicator (hAm T)
  have hbfp : ∀ ε i, IsStronglyProgressive ℱ (bf ε i) := by
    intro ε i
    refine hind _ fun T => ?_
    let : MeasurableSpace Ω := ℱ T
    exact ((measurable_dReg q ε).comp ((hZ T).measurable.prodMk (hBprog i T).measurable)).stronglyMeasurable
  have hgp : IsStronglyProgressive ℱ g := by
    refine hind _ fun T => ?_
    let : MeasurableSpace Ω := ℱ T
    have h1 : Measurable fun p : Set.Iic T × Ω => fun i => Bp i p.1 p.2 :=
      measurable_pi_iff.2 fun i => (hBprog i T).measurable
    have h3 : Measurable fun p : Set.Iic T × Ω => h2 p.1 p.2 := h2cont.measurable.comp h1
    exact ((((continuous_gradBound q).measurable.comp (hZ T).measurable).pow_const 2).mul h3).stronglyMeasurable
  have hg0 : ∀ s ω, 0 ≤ g s ω := fun s ω =>
    Set.indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (h2nn _ _)) _
  -- bounded paths
  have hgood : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, s₀ ≤ T → ∃ R : ℝ, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ T →
      (s : WithTop ℝ≥0) ≤ σ ω → ‖Z s ω‖ ≤ R := by
    filter_upwards [QD.Lib.Ito.ae_continuous_of_isItoIntegral hN, hDZ, hdec] with ω hc hD hd T hT
    set Y : ℝ → (m → n → ℂ) := fun x =>
      Z s₀ ω + (N x.toNNReal ω - N s₀ ω) + ∫ u in (s₀ : ℝ)..x, DZ u.toNNReal ω with hY
    have hYc : ContinuousOn Y (Set.Icc (s₀ : ℝ) T) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' (hD T) Set.left_mem_uIcc
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hT)] at h1
      exact (continuousOn_const.add ((hc.comp continuous_real_toNNReal).continuousOn.sub continuousOn_const)).add h1
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
    refine ⟨R, fun s hs hsT hsσ => ?_⟩
    have e : Z s ω = Y s := by
      rw [hd s hs hsσ, hY]
      simp only [Real.toNNReal_coe, timeIntegral]
    rw [e]
    exact hR s ⟨NNReal.coe_le_coe.2 hs, NNReal.coe_le_coe.2 hsT⟩
  have hgm : ∀ ω, Measurable fun s : ℝ => g s.toNNReal ω := fun ω =>
    (measurable_path hgp ω).measurable.comp measurable_real_toNNReal
  have hgi : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => g s.toNNReal ω) volume 0 t := by
    filter_upwards [hgood, hBsq] with ω hω hB t
    obtain ⟨R, hR⟩ := hω (max t s₀) (le_max_right _ _)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : m → n → ℂ) R).exists_bound_of_continuousOn
      (continuous_gradBound q).continuousOn
    refine IntervalIntegrable.mono_fun' ((hB t).const_mul (C ^ 2)) (hgm ω).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => ?_)
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    change ‖g s.toNNReal ω‖ ≤ C ^ 2 * h2 s.toNNReal ω
    rw [Real.norm_of_nonneg (hg0 _ _)]
    by_cases hmem : s₀ ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ σ ω
    · have hst : s.toNNReal ≤ max t s₀ := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans (le_max_left _ _)
      have h1 := hC (Z s.toNNReal ω) (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hR _ hmem.1 hst hmem.2)
      rw [Real.norm_of_nonneg (gradBound_nonneg _ _)] at h1
      simp only [hg]
      rw [Set.indicator_of_mem (by exact hmem)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gradBound_nonneg _ _) h1 2) (h2nn _ _)
    · simp only [hg]
      rw [Set.indicator_of_notMem (by exact hmem)]
      exact mul_nonneg (sq_nonneg _) (h2nn _ _)
  have hdom : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i s ω, bf ε i s ω ^ 2 ≤ g s ω := by
    intro ε h0 h1 i s ω
    by_cases hmem : s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω
    · simp only [hbf, hg]
      rw [Set.indicator_of_mem (by exact hmem), Set.indicator_of_mem (by exact hmem)]
      have h := abs_dReg_le hq h0 h1 (Z s ω) (Bp i s ω)
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (hs2_nonneg _)] at h'
      refine h'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      exact Finset.single_le_sum (f := fun j => hs2 (B j s ω)) (fun j _ => hs2_nonneg _) (Finset.mem_univ i)
    · simp only [hbf]
      rw [Set.indicator_of_notMem (by exact hmem)]
      simpa using hg0 s ω
  -- the limit integral
  have hex' := hex Ω mΩ P ℱ κ W hW ℝ
  obtain ⟨NF, hNF⟩ := hex'.1 (bf 0) (hbfp 0) (by
    filter_upwards [hgi] with ω hω i t
    refine IntervalIntegrable.mono_fun' (hω t) ?_ (ae_of_all _ fun s => ?_)
    · exact (((measurable_path (hbfp 0 i) ω).measurable.comp
        measurable_real_toNNReal).norm.pow_const 2).aestronglyMeasurable
    · change ‖‖bf 0 i s.toNNReal ω‖ ^ 2‖ ≤ g s.toNNReal ω
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      exact hdom 0 le_rfl zero_le_one _ _ _)
  refine ⟨NF, ?_, ?_⟩
  · have e : (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
        (fun ω' => fderiv ℝ (sqSchatten q) (Z s ω') (B i s ω' : m → n → ℂ)) ω) = bf 0 := by
      funext i s ω
      simp only [hbf, hBp]
      congr 1
      exact funext fun ω' => fderiv_sqSchatten hq _ _
    rw [e]
    exact hNF
  -- the approximations
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hε
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    refine (div_le_one (by positivity)).2 ?_
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hform : ∀ k, ∃ Nk : ℝ≥0 → Ω → ℝ, IsItoIntegral P ℱ W (bf (ε k)) Nk ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
        reg q (ε k) (Z t ω) = reg q (ε k) (Z s₀ ω) + Nk t ω +
          timeIntegral (fun s => fderiv ℝ (reg q (ε k)) (Z s ω) (DZ s ω) +
            (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (reg q (ε k))) (Z s ω) (Bp i s ω) (Bp i s ω)) s₀ t := by
    intro k
    obtain ⟨Nk, hNk, h⟩ := hIto Ω mΩ P ℱ κ W hW (m → n → ℂ) ℝ Set.univ (reg q (ε k)) isOpen_univ
      (contDiff_reg q (hε0 k)).contDiffOn s₀ σ hσ Z Bp N DZ hZ hN hDZ (by
        filter_upwards [hdec] with ω h t h1 h3
        exact ⟨h t h1 h3, Set.mem_univ _⟩)
    refine ⟨Nk, ?_, h⟩
    have e : (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
        (fun ω' => fderiv ℝ (reg q (ε k)) (Z s ω') (Bp i s ω')) ω) = bf (ε k) := by
      funext i s ω
      have h' : ∀ ω', fderiv ℝ (reg q (ε k)) (Z s ω') (Bp i s ω') = dReg q (ε k) (Z s ω') (Bp i s ω') :=
        fun ω' => fderiv_reg hq _ _ _ (add_pos_of_nonneg_of_pos (Fq_nonneg _ _) (hε0 k)).ne'
      simp only [hbf, h']
    rw [e] at hNk
    exact hNk
  choose Nk hNk hf using hform
  -- the inequality at each fixed time
  have hfix : ∀ t : ℝ≥0, s₀ ≤ t → ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ σ ω →
      IntervalIntegrable (fun s : ℝ => dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀ t ∧
      reg q 0 (Z t ω) ≤ reg q 0 (Z s₀ ω) + NF t ω +
        timeIntegral (fun s => dReg q 0 (Z s ω) (DZ s ω) + bnd q (fun i => B i s ω)) s₀ t := by
    intro t ht
    obtain ⟨φ, hφ, hconv⟩ := exists_subseq_tendsto (bk := fun k => bf (ε k)) hex hiso hW hNF hNk hgp hg0 hgi
      (fun k i s ω => by
        have h1 := hdom (ε k) (hε0 k).le (hε1 k) i s ω
        have h3 := hdom 0 le_rfl zero_le_one i s ω
        nlinarith only [h1, h3, sq_nonneg (bf (ε k) i s ω + bf 0 i s ω)])
      (fun i s ω => by
        by_cases hmem : s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω
        · have e : ∀ δ : ℝ, bf δ i s ω = dReg q δ (Z s ω) (Bp i s ω) := fun δ =>
            Set.indicator_of_mem (by exact hmem) _
          simp only [e]
          exact tendsto_dReg q hq hεt _ _
        · have e : ∀ δ : ℝ, bf δ i s ω = 0 := fun δ => Set.indicator_of_notMem (by exact hmem) _
          simp only [e]
          exact tendsto_const_nhds) t
    filter_upwards [hconv, ae_all_iff.2 hf, hgood, hDZ, hB0, hbnd,
      QD.Lib.Ito.ae_continuous_of_isItoIntegral hN] with ω hc hform' hbd hD hB hbn _ htσ
    obtain ⟨R, hR⟩ := hbd t ht
    have hmem : ∀ s ∈ Set.uIoc (s₀ : ℝ) t, ‖Z s.toNNReal ω‖ ≤ R := by
      intro s hs
      rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 ht)] at hs
      have hs0 : s₀ ≤ s.toNNReal := Real.le_toNNReal_iff_coe_le (s₀.coe_nonneg.trans hs.1.le) |>.2 hs.1.le
      have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
      exact hR _ hs0 hst ((WithTop.coe_le_coe.2 hst).trans htσ)
    have hK := isCompact_closedBall (0 : m → n → ℂ) R
    have hZm : Measurable fun s : ℝ => Z s.toNNReal ω :=
      (measurable_path hZ ω).measurable.comp measurable_real_toNNReal
    have hDm : AEStronglyMeasurable (fun s : ℝ => DZ s.toNNReal ω) (volume.restrict (Set.uIoc (s₀ : ℝ) t)) :=
      (hD t).def'.aestronglyMeasurable
    have hmeasd : ∀ δ : ℝ, AEStronglyMeasurable (fun s : ℝ => dReg q δ (Z s.toNNReal ω) (DZ s.toNNReal ω))
        (volume.restrict (Set.uIoc (s₀ : ℝ) t)) := by
      intro δ
      exact ((measurable_dReg q δ).comp_aemeasurable
        (hZm.aemeasurable.prodMk hDm.aemeasurable)).aestronglyMeasurable
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_gradBound q).continuousOn
    set c₀ : ℝ := √((Fintype.card m * Fintype.card n : ℕ) : ℝ) with hc₀
    set D : ℝ → ℝ := fun s => C * (c₀ * ‖DZ s.toNNReal ω‖) with hDdef
    have hDi : IntervalIntegrable D volume s₀ t := ((hD t).norm.const_mul c₀).const_mul C
    have hdD : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ s ∈ Set.uIoc (s₀ : ℝ) t,
        ‖dReg q δ (Z s.toNNReal ω) (DZ s.toNNReal ω)‖ ≤ D s := by
      intro δ h0 h1 s hs
      have h3 := hC (Z s.toNNReal ω) (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hmem s hs)
      rw [Real.norm_of_nonneg (gradBound_nonneg _ _)] at h3
      rw [Real.norm_eq_abs]
      exact (abs_dReg_le hq h0 h1 _ _).trans (mul_le_mul h3 (sqrt_hs2_of_le _) (Real.sqrt_nonneg _)
        ((gradBound_nonneg _ _).trans h3))
    have hint : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        IntervalIntegrable (fun s : ℝ => dReg q δ (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀ t := by
      intro δ h0 h1
      refine IntervalIntegrable.mono_fun' hDi (hmeasd δ) ?_
      exact (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ (hdD δ h0 h1))
    refine ⟨hint 0 le_rfl zero_le_one, ?_⟩
    have hlimD : Tendsto (fun k => ∫ s in (s₀ : ℝ)..t, dReg q (ε k) (Z s.toNNReal ω) (DZ s.toNNReal ω)) atTop
        (𝓝 (∫ s in (s₀ : ℝ)..t, dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence D
        (Eventually.of_forall fun k => hmeasd (ε k)) (Eventually.of_forall fun k =>
          ae_of_all _ (hdD (ε k) (hε0 k).le (hε1 k))) hDi (ae_of_all _ fun s _ => tendsto_dReg q hq hεt _ _)
    -- the inequality for `ε k`
    have hk : ∀ k, reg q (ε k) (Z t ω) ≤ reg q (ε k) (Z s₀ ω) + Nk k t ω +
        ((∫ s in (s₀ : ℝ)..t, dReg q (ε k) (Z s.toNNReal ω) (DZ s.toNNReal ω)) +
          ∫ s in (s₀ : ℝ)..t, bnd q (fun i => B i s.toNNReal ω)) := by
      intro k
      rw [hform' k t ht htσ, ← intervalIntegral.integral_add (hint _ (hε0 k).le (hε1 k)) (hbn t)]
      refine add_le_add le_rfl ?_
      have e1 : (fun s : ℝ => fderiv ℝ (reg q (ε k)) (Z s.toNNReal ω) (DZ s.toNNReal ω)) =
          fun s : ℝ => dReg q (ε k) (Z s.toNNReal ω) (DZ s.toNNReal ω) :=
        funext fun s => fderiv_reg hq _ _ _ (add_pos_of_nonneg_of_pos (Fq_nonneg _ _) (hε0 k)).ne'
      set T2 : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ (reg q (ε k))) (Z s.toNNReal ω)
        (Bp i s.toNNReal ω) (Bp i s.toNNReal ω) with hT2
      have hc2 : Continuous (fderiv ℝ (fderiv ℝ (reg q (ε k) : (m → n → ℂ) → ℝ))) := by
        have h1 : ContDiff ℝ 1 (fderiv ℝ (reg q (ε k) : (m → n → ℂ) → ℝ)) :=
          (contDiff_reg q (hε0 k)).fderiv_right (by norm_num)
        exact h1.continuous_fderiv (by norm_num)
      have hT2i : IntervalIntegrable T2 volume s₀ t := by
        have hbil : Continuous fun y : (m → n → ℂ) × (m → n → ℂ) =>
            fderiv ℝ (fderiv ℝ (reg q (ε k))) y.1 y.2 y.2 :=
          ((hc2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
        obtain ⟨C2, hC2⟩ := (hK.prod (isCompact_closedBall (0 : m → n → ℂ) 1)).exists_bound_of_continuousOn
          hbil.continuousOn
        have hC20 : 0 ≤ max C2 0 := le_max_right _ _
        have hq2 : ∀ x ∈ Metric.closedBall (0 : m → n → ℂ) R, ∀ v : m → n → ℂ,
            ‖fderiv ℝ (fderiv ℝ (reg q (ε k))) x v v‖ ≤ max C2 0 * ‖v‖ ^ 2 := by
          intro x hx v
          rcases eq_or_ne v 0 with rfl | hv
          · simp
          have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
          set w : m → n → ℂ := ‖v‖⁻¹ • v with hw
          have hw1 : ‖w‖ = 1 := by
            rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
          have hvw : v = ‖v‖ • w := by rw [hw, smul_inv_smul₀ hv0.ne']
          have h := hC2 (x, w) ⟨hx, by rw [Metric.mem_closedBall, dist_zero_right, hw1]⟩
          have e : fderiv ℝ (fderiv ℝ (reg q (ε k))) x v v =
              ‖v‖ ^ 2 * fderiv ℝ (fderiv ℝ (reg q (ε k))) x w w := by
            conv_lhs => rw [hvw]
            simp only [map_smul, smul_apply, smul_eq_mul]
            ring
          rw [e, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖v‖), mul_comm]
          exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (sq_nonneg _)
        refine IntervalIntegrable.mono_fun' ((hB t).const_mul (max C2 0)) ?_ ?_
        · have hcont : Continuous fun x : (m → n → ℂ) × (κ → (m → n → ℂ)) =>
              (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ (reg q (ε k))) x.1 (x.2 i) (x.2 i) := by
            refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
            exact ((hc2.comp continuous_fst).clm_apply ((continuous_apply i).comp continuous_snd)).clm_apply
              ((continuous_apply i).comp continuous_snd)
          exact (hcont.measurable.comp (hZm.prodMk (hBm ω))).aestronglyMeasurable
        · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => ?_)
          have hZs : Z s.toNNReal ω ∈ Metric.closedBall (0 : m → n → ℂ) R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hmem s hs
          have h4 : ∀ i, ‖Bp i s.toNNReal ω‖ ^ 2 ≤ hs2 (B i s.toNNReal ω) := by
            intro i
            have h5 : ‖Bp i s.toNNReal ω‖ ≤ √(hs2 (B i s.toNNReal ω)) := by
              refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
              refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun c => ?_
              refine Real.le_sqrt_of_sq_le ?_
              refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ c, ‖B i s.toNNReal ω a c‖ ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
              exact Finset.single_le_sum (f := fun c => ‖B i s.toNNReal ω a c‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
            refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans_eq (Real.sq_sqrt (hs2_nonneg _))
          have h6 : ∀ i, ‖fderiv ℝ (fderiv ℝ (reg q (ε k))) (Z s.toNNReal ω) (Bp i s.toNNReal ω)
              (Bp i s.toNNReal ω)‖ ≤ max C2 0 * hs2 (B i s.toNNReal ω) := fun i =>
            (hq2 _ hZs _).trans (mul_le_mul_of_nonneg_left (h4 i) hC20)
          change ‖T2 s‖ ≤ max C2 0 * h2 s.toNNReal ω
          simp only [hT2, hh2, Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul]
          refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (h6 i)
          norm_num
      have e2 : timeIntegral (fun s => fderiv ℝ (reg q (ε k)) (Z s ω) (DZ s ω) +
            (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (reg q (ε k))) (Z s ω) (Bp i s ω) (Bp i s ω)) s₀ t =
          ∫ s in (s₀ : ℝ)..t, (dReg q (ε k) (Z s.toNNReal ω) (DZ s.toNNReal ω) + T2 s) := by
        unfold timeIntegral
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [hT2, smul_eq_mul]
        rw [congrFun e1 s]
      rw [e2]
      refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.2 ht) ((hint _ (hε0 k).le (hε1 k)).add hT2i)
        ((hint _ (hε0 k).le (hε1 k)).add (hbn t)) fun s _ => add_le_add le_rfl ?_
      exact half_sum_fderiv2_le hS hq (ε k) (hε0 k).le _ _
        (add_pos_of_nonneg_of_pos (Fq_nonneg _ _) (hε0 k))
    have hφt := hφ.tendsto_atTop
    have hlimR : Tendsto (fun j => reg q (ε (φ j)) (Z s₀ ω) + Nk (φ j) t ω +
          ((∫ s in (s₀ : ℝ)..t, dReg q (ε (φ j)) (Z s.toNNReal ω) (DZ s.toNNReal ω)) +
            ∫ s in (s₀ : ℝ)..t, bnd q (fun i => B i s.toNNReal ω))) atTop
        (𝓝 (reg q 0 (Z s₀ ω) + NF t ω +
          ((∫ s in (s₀ : ℝ)..t, dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω)) +
            ∫ s in (s₀ : ℝ)..t, bnd q (fun i => B i s.toNNReal ω)))) :=
      (((tendsto_reg q hq hεt _).comp hφt).add hc).add ((hlimD.comp hφt).add_const _)
    have h := le_of_tendsto_of_tendsto' ((tendsto_reg q hq hεt (Z t ω)).comp hφt) hlimR fun j => hk (φ j)
    have e3 : timeIntegral (fun s => dReg q 0 (Z s ω) (DZ s ω) + bnd q (fun i => B i s ω)) s₀ t =
        (∫ s in (s₀ : ℝ)..t, dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω)) +
          ∫ s in (s₀ : ℝ)..t, bnd q (fun i => B i s.toNNReal ω) :=
      intervalIntegral.integral_add (hint 0 le_rfl zero_le_one) (hbn t)
    rw [e3]
    exact h
  -- all times, by continuity
  set u : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hu
  have hcount : ∀ᵐ ω ∂P, ∀ j, s₀ ≤ u j → (u j : WithTop ℝ≥0) ≤ σ ω →
      reg q 0 (Z (u j) ω) ≤ reg q 0 (Z s₀ ω) + NF (u j) ω +
        timeIntegral (fun s => dReg q 0 (Z s ω) (DZ s ω) + bnd q (fun i => B i s ω)) s₀ (u j) := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : s₀ ≤ u j
    · filter_upwards [hfix (u j) hj] with ω h _ h1
      exact (h h1).2
    · exact ae_of_all _ fun ω h => absurd h hj
  have hfix' : ∀ᵐ ω ∂P, ∀ j : ℕ, (max (j : ℝ≥0) s₀ : WithTop ℝ≥0) ≤ σ ω →
      IntervalIntegrable (fun s : ℝ => dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀
        (max (j : ℝ≥0) s₀ : ℝ≥0) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [hfix (max (j : ℝ≥0) s₀) (le_max_right _ _)] with ω h h1
    exact (h (by exact_mod_cast h1)).1
  filter_upwards [hcount, hfix s₀ le_rfl, ae_all_iff.2 fun t : ℕ => hfix (max (t : ℝ≥0) s₀) (le_max_right _ _),
    QD.Lib.Ito.ae_continuous_of_isItoIntegral hN, QD.Lib.Ito.ae_continuous_of_isItoIntegral hNF, hgood, hDZ,
    hbnd, hdec] with ω hcnt h0 _ hNc hNFc hbd hD hbn hd t ht htσ
  have hfd : (fun s : ℝ => fderiv ℝ (sqSchatten q) (Z s.toNNReal ω) (DZ s.toNNReal ω)) =
      fun s : ℝ => dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω) := funext fun s => fderiv_sqSchatten hq _ _
  have hZm : Measurable fun s : ℝ => Z s.toNNReal ω :=
    (measurable_path hZ ω).measurable.comp measurable_real_toNNReal
  -- integrability of the drift up to `t`
  have hdi : IntervalIntegrable (fun s : ℝ => dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀ t := by
    obtain ⟨R, hR⟩ := hbd t ht
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : m → n → ℂ) R).exists_bound_of_continuousOn
      (continuous_gradBound q).continuousOn
    refine IntervalIntegrable.mono_fun' (((hD t).norm.const_mul
      √((Fintype.card m * Fintype.card n : ℕ) : ℝ)).const_mul C) ?_ ?_
    · exact ((measurable_dReg q 0).comp_aemeasurable
        (hZm.aemeasurable.prodMk (hD t).def'.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => ?_)
    rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 ht)] at hs
    have hs0 : s₀ ≤ s.toNNReal := Real.le_toNNReal_iff_coe_le (s₀.coe_nonneg.trans hs.1.le) |>.2 hs.1.le
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h3 := hC (Z s.toNNReal ω) (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR _ hs0 hst ((WithTop.coe_le_coe.2 hst).trans htσ))
    rw [Real.norm_of_nonneg (gradBound_nonneg _ _)] at h3
    simp only [Real.norm_eq_abs]
    exact (abs_dReg_le hq le_rfl zero_le_one _ _).trans (mul_le_mul h3 (sqrt_hs2_of_le _) (Real.sqrt_nonneg _)
      ((gradBound_nonneg _ _).trans h3))
  refine ⟨by rw [hfd]; exact hdi, ?_⟩
  have htf : timeIntegral (fun s => fderiv ℝ (sqSchatten q) (Z s ω) (DZ s ω) + bnd q (fun i => B i s ω)) s₀ t =
      timeIntegral (fun s => dReg q 0 (Z s ω) (DZ s ω) + bnd q (fun i => B i s ω)) s₀ t :=
    congrArg (fun f => timeIntegral f s₀ t) (funext fun s => by rw [fderiv_sqSchatten hq])
  have hreg : ∀ x : m → n → ℂ, sqSchatten q x = reg q 0 x := fun x => congrFun (sqSchatten_eq_reg hq) x
  rw [htf, hreg, hreg]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact (h0 htσ).2
  -- approach `t` from inside `(s₀, t)`
  set I : ℝ → ℝ := fun x => ∫ s in (s₀ : ℝ)..x, (dReg q 0 (Z s.toNNReal ω) (DZ s.toNNReal ω) +
    bnd q (fun i => B i s.toNNReal ω)) with hI
  have hIc : ContinuousOn I (Set.Icc (s₀ : ℝ) t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hdi.add (hbn t)) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht)] at h
  have hmem : t ∈ closure (Set.Ioo s₀ t ∩ Set.range u) := by
    have hd' : Dense (Set.range u) := TopologicalSpace.denseRange_denseSeq ℝ≥0
    refine closure_mono (s := Set.Ioo s₀ t ∩ Set.range u) subset_rfl ?_
    have h1 := hd'.open_subset_closure_inter (isOpen_Ioo (a := s₀) (b := t))
    have h3 : t ∈ closure (Set.Ioo s₀ t) := by
      rw [closure_Ioo hlt.ne]
      exact Set.right_mem_Icc.2 ht
    exact closure_minimal h1 isClosed_closure h3
  have : (𝓝[Set.Ioo s₀ t ∩ Set.range u] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
  set l := 𝓝[Set.Ioo s₀ t ∩ Set.range u] t with hl
  have hzc : ContinuousOn (fun x : ℝ≥0 => Z s₀ ω + (N x ω - N s₀ ω) +
      ∫ v in (s₀ : ℝ)..(x : ℝ), DZ v.toNNReal ω) (Set.Icc s₀ t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hD t) Set.left_mem_uIcc
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht)] at h1
    exact (continuousOn_const.add (hNc.continuousOn.sub continuousOn_const)).add
      (h1.comp NNReal.continuous_coe.continuousOn fun x hx =>
        ⟨NNReal.coe_le_coe.2 hx.1, NNReal.coe_le_coe.2 hx.2⟩)
  have hsub : Set.Ioo s₀ t ∩ Set.range u ⊆ Set.Icc s₀ t := fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩
  have hev : ∀ᶠ x in l, x ∈ Set.Ioo s₀ t ∩ Set.range u := self_mem_nhdsWithin
  have hZl : Tendsto (fun x => Z x ω) l (𝓝 (Z t ω)) := by
    have h := ((hzc t (Set.right_mem_Icc.2 ht)).mono hsub).tendsto
    have e : ∀ x, s₀ ≤ x → x ≤ t → Z x ω = Z s₀ ω + (N x ω - N s₀ ω) +
        ∫ v in (s₀ : ℝ)..(x : ℝ), DZ v.toNNReal ω := fun x h1 h3 =>
      hd x h1 ((WithTop.coe_le_coe.2 h3).trans htσ)
    rw [e t ht le_rfl]
    refine h.congr' ?_
    filter_upwards [hev] with x hx
    exact (e x hx.1.1.le hx.1.2.le).symm
  have hIl : Tendsto (fun x : ℝ≥0 => I x) l (𝓝 (I t)) := by
    have h : ContinuousWithinAt (fun x : ℝ≥0 => I x) (Set.Icc s₀ t) t :=
      (hIc.comp NNReal.continuous_coe.continuousOn fun x hx =>
        ⟨NNReal.coe_le_coe.2 hx.1, NNReal.coe_le_coe.2 hx.2⟩) t (Set.right_mem_Icc.2 ht)
    exact (h.mono hsub).tendsto
  have hregc : Continuous (reg q 0 : (m → n → ℂ) → ℝ) :=
    ((contDiff_Fq q).continuous.add continuous_const).rpow_const fun _ => Or.inr (by positivity)
  have hL : Tendsto (fun x => reg q 0 (Z x ω)) l (𝓝 (reg q 0 (Z t ω))) := (hregc.tendsto _).comp hZl
  have hR : Tendsto (fun x : ℝ≥0 => reg q 0 (Z s₀ ω) + NF x ω + I x) l
      (𝓝 (reg q 0 (Z s₀ ω) + NF t ω + I t)) :=
    (tendsto_const_nhds.add ((hNFc.tendsto t).mono_left nhdsWithin_le_nhds)).add hIl
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [hev] with x hx
  obtain ⟨j, hj⟩ := hx.2
  have h := hcnt j (by rw [hj]; exact hx.1.1.le) (by rw [hj]; exact (WithTop.coe_le_coe.2 hx.1.2.le).trans htσ)
  rw [hj] at h
  exact h

theorem proof : QD.M2DilationClaim.Stmt → QD.SchattenInequalities.Stmt → QD.ItoFormula.Stmt →
    QD.ItoIntegralExists.Stmt → QD.ItoIsometry.Stmt → QD.M2Schatten.Stmt := by
  intro _ hS hIto hex hiso
  refine ⟨4, by norm_num, fun q hq m n _ _ _ _ => ?_⟩
  refine ⟨fun Z => exists_gradient hq Z, fun κ _ B Z hZ => ?_, ?_⟩
  · have hF : Fq q Z ≠ 0 := fun h => hZ (eq_zero_of_Fq_eq_zero hq h)
    rw [show (sqSchatten q : (m → n → ℂ) → ℝ) = reg q 0 from sqSchatten_eq_reg hq]
    refine ⟨contDiffAt_reg q 0 Z (by rwa [add_zero]), ?_⟩
    exact half_sum_fderiv2_le hS hq 0 le_rfl B Z
      (by rw [add_zero]; exact (Fq_nonneg q Z).lt_of_ne' hF)
  · intro Ω mΩ P ℱ κ _ W hW s₀ σ hσ Z N DZ B hZ hN hDZ hdec
    exact integrated hS hIto hex hiso hq hW hσ hZ hN hDZ hdec

end QD.M2Schatten
