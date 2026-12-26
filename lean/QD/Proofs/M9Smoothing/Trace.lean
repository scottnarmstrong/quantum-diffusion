module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Trace inequalities for powers of Hermitian matrices

The matrix facts behind "the second follows from the spectral formula for `x^p - y^p`" (proof of Lemma 14.12), in the
eigenbases of the two matrices, and the elementary facts used to turn a trace moment into an operator norm bound.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Smoothing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The square of the Frobenius norm. -/
noncomputable def frob (M : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

omit [DecidableEq n] in
lemma frob_nonneg (M : Matrix n n ℂ) : 0 ≤ frob M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
lemma frob_eq_trace (M : Matrix n n ℂ) : frob M = (M * Mᴴ).trace.re := by
  simp only [frob, trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj']
  norm_cast

lemma frob_unitary (U V : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    frob (star (U : Matrix n n ℂ) * M * (V : Matrix n n ℂ)) = frob M := by
  have hV : (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self V
  have hU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self U
  rw [frob_eq_trace, frob_eq_trace]
  congr 1
  have e : star (U : Matrix n n ℂ) * M * (V : Matrix n n ℂ) * (star (U : Matrix n n ℂ) * M * (V : Matrix n n ℂ))ᴴ =
      (U : Matrix n n ℂ)ᴴ * (M * Mᴴ * (U : Matrix n n ℂ)) := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix n n ℂ), hV, Matrix.one_mul]
  rw [e, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]

variable {A B : Matrix n n ℂ}

/-- The eigenbasis of a Hermitian matrix. -/
noncomputable abbrev eU (hA : A.IsHermitian) : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)

lemma eU_star_mul (hA : A.IsHermitian) : star (eU hA) * eU hA = 1 := Unitary.coe_star_mul_self _

lemma spec_eq (hA : A.IsHermitian) :
    A = eU hA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star (eU hA) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma spec_pow (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = eU hA * diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k) * star (eU hA) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (fun i => (hA.eigenvalues i : ℂ) ^ (k + 1)) =
        fun i => (hA.eigenvalues i : ℂ) ^ k * (hA.eigenvalues i : ℂ) := funext fun i => pow_succ _ _
    rw [pow_succ, ih, e, ← diagonal_mul_diagonal]
    conv_lhs => enter [2]; rw [spec_eq hA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (eU hA)) (eU hA), eU_star_mul, Matrix.one_mul]

lemma star_eU_mul_pow (hA : A.IsHermitian) (k : ℕ) :
    star (eU hA) * A ^ k = diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k) * star (eU hA) := by
  rw [spec_pow hA k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eU_star_mul, Matrix.one_mul]

lemma pow_mul_eU (hA : A.IsHermitian) (k : ℕ) :
    A ^ k * eU hA = eU hA * diagonal (fun i => (hA.eigenvalues i : ℂ) ^ k) := by
  rw [spec_pow hA k, Matrix.mul_assoc, eU_star_mul, Matrix.mul_one]

/-- The entries of `A^k - B^k` between the two eigenbases. -/
lemma entry_pow_sub (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) (i j : n) :
    (star (eU hA) * (A ^ k - B ^ k) * eU hB) i j =
      ((hA.eigenvalues i : ℂ) ^ k - (hB.eigenvalues j : ℂ) ^ k) * (star (eU hA) * eU hB) i j := by
  rw [Matrix.mul_sub, Matrix.sub_mul, star_eU_mul_pow hA, Matrix.mul_assoc (star (eU hA)) (B ^ k), pow_mul_eU hB,
    Matrix.mul_assoc, ← Matrix.mul_assoc (star (eU hA)) (eU hB), Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

lemma trace_pow_mul (hA : A.IsHermitian) (k : ℕ) (M : Matrix n n ℂ) :
    (A ^ k * M).trace = ∑ i, (hA.eigenvalues i : ℂ) ^ k * (star (eU hA) * M * eU hA) i i := by
  rw [spec_pow hA k, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp only [trace, diag_apply, diagonal_mul]

/-- `tr(A^k D²)` in the two eigenbases, for a Hermitian `D`. -/
lemma trace_pow_sq (hA : A.IsHermitian) (V : unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.IsHermitian) (k : ℕ) :
    (A ^ k * (D * D)).trace.re =
      ∑ i, hA.eigenvalues i ^ k * ∑ j, ‖(star (eU hA) * D * (V : Matrix n n ℂ)) i j‖ ^ 2 := by
  have hV : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self V
  have e : star (eU hA) * (D * D) * eU hA =
      (star (eU hA) * D * (V : Matrix n n ℂ)) * (star (eU hA) * D * (V : Matrix n n ℂ))ᴴ := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix n n ℂ), ← star_eq_conjTranspose (V : Matrix n n ℂ), hV, Matrix.one_mul]
  rw [trace_pow_mul hA, e, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_apply, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
  norm_cast

lemma sq_pow_sub_pow_le (a b : ℝ) {p : ℕ} (hp : 0 < p) :
    (a ^ p - b ^ p) ^ 2 ≤ (p : ℝ) ^ 2 * (a ^ (2 * p - 2) + b ^ (2 * p - 2)) * (a - b) ^ 2 := by
  set m := max |a| |b| with hm
  have m0 : 0 ≤ m := (abs_nonneg a).trans (le_max_left _ _)
  have h : |a ^ p - b ^ p| ≤ |a - b| * p * m ^ (p - 1) := abs_pow_sub_pow_le a b p
  have hm2 : (m ^ (p - 1)) ^ 2 ≤ a ^ (2 * p - 2) + b ^ (2 * p - 2) := by
    have e : 2 * p - 2 = 2 * (p - 1) := by omega
    have ha : 0 ≤ a ^ (2 * p - 2) := by rw [e, pow_mul]; positivity
    have hb : 0 ≤ b ^ (2 * p - 2) := by rw [e, pow_mul]; positivity
    rw [← pow_mul, mul_comm, ← e]
    have he : Even (2 * p - 2) := ⟨p - 1, by omega⟩
    rcases max_choice |a| |b| with hc | hc <;> rw [hm, hc, he.pow_abs] <;> linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, mul_pow, sq_abs] at h2
  calc (a ^ p - b ^ p) ^ 2 ≤ (a - b) ^ 2 * (p : ℝ) ^ 2 * (m ^ (p - 1)) ^ 2 := h2
    _ ≤ (a - b) ^ 2 * (p : ℝ) ^ 2 * (a ^ (2 * p - 2) + b ^ (2 * p - 2)) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    _ = _ := by ring

/-- The spectral formula for `x^p - y^p`, in trace form. -/
lemma frob_pow_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) {p : ℕ} (hp : 0 < p) :
    frob (A ^ p - B ^ p) ≤ (p : ℝ) ^ 2 * ((A ^ (2 * p - 2) * ((A - B) * (A - B))).trace.re +
      (B ^ (2 * p - 2) * ((B - A) * (B - A))).trace.re) := by
  set Z := star (eU hA) * (A - B) * eU hB with hZ
  have hW : ∀ k : ℕ, ∀ i j, ‖(star (eU hA) * (A ^ k - B ^ k) * eU hB) i j‖ ^ 2 =
      (hA.eigenvalues i ^ k - hB.eigenvalues j ^ k) ^ 2 * ‖(star (eU hA) * eU hB) i j‖ ^ 2 := by
    intro k i j
    rw [entry_pow_sub hA hB, norm_mul, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hZe : ∀ i j, ‖Z i j‖ ^ 2 =
      (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * ‖(star (eU hA) * eU hB) i j‖ ^ 2 := by
    intro i j
    have h := hW 1 i j
    simpa only [pow_one] using h
  have hBA : (B ^ (2 * p - 2) * ((B - A) * (B - A))).trace.re =
      ∑ j, hB.eigenvalues j ^ (2 * p - 2) * ∑ i, ‖Z i j‖ ^ 2 := by
    have e : (B - A) * (B - A) = (A - B) * (A - B) := by rw [← neg_sub A B, neg_mul_neg]
    rw [e, trace_pow_sq hB hA.eigenvectorUnitary (hA.sub hB)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : star (eU hB) * (A - B) * eU hA = Zᴴ := by
      simp only [hZ, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, (hA.sub hB).eq,
        Matrix.mul_assoc]
    change ‖(star (eU hB) * (A - B) * eU hA) j i‖ ^ 2 = _
    rw [e2, conjTranspose_apply, norm_star]
  have hAB : (A ^ (2 * p - 2) * ((A - B) * (A - B))).trace.re =
      ∑ i, hA.eigenvalues i ^ (2 * p - 2) * ∑ j, ‖Z i j‖ ^ 2 :=
    trace_pow_sq hA hB.eigenvectorUnitary (hA.sub hB) _
  have hsplit : (∑ i, hA.eigenvalues i ^ (2 * p - 2) * ∑ j, ‖Z i j‖ ^ 2) +
      (∑ j, hB.eigenvalues j ^ (2 * p - 2) * ∑ i, ‖Z i j‖ ^ 2) =
      ∑ i, ∑ j, (hA.eigenvalues i ^ (2 * p - 2) + hB.eigenvalues j ^ (2 * p - 2)) * ‖Z i j‖ ^ 2 := by
    simp only [Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [← frob_unitary hA.eigenvectorUnitary hB.eigenvectorUnitary, hAB, hBA, hsplit, frob, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖(star (eU hA) * (A ^ p - B ^ p) * eU hB) i j‖ ^ 2 ≤ _
  rw [hW p, hZe]
  have h := mul_le_mul_of_nonneg_right (sq_pow_sub_pow_le (hA.eigenvalues i) (hB.eigenvalues j) hp)
    (sq_nonneg ‖(star (eU hA) * eU hB) i j‖)
  exact h.trans_eq (by ring)

lemma trace_pow_re (hA : A.IsHermitian) (k : ℕ) : (A ^ k).trace.re = ∑ i, hA.eigenvalues i ^ k := by
  have h := trace_pow_mul hA k 1
  rw [Matrix.mul_one, Matrix.mul_one, eU_star_mul] at h
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_apply_eq, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma frob_pow (hA : A.IsHermitian) (p : ℕ) : frob (A ^ p) = (A ^ (2 * p)).trace.re := by
  rw [frob_eq_trace, (hA.pow p).eq, ← pow_add, two_mul]

/-- The operator norm is at most the largest eigenvalue, so its `2p`-th power is at most the trace moment. -/
lemma norm_pow_le_trace (hA : A.IsHermitian) {p : ℕ} (hp : 0 < p) : ‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace.re := by
  have hev : Even (2 * p) := even_two_mul p
  rw [trace_pow_re hA]
  set S := ∑ i, hA.eigenvalues i ^ (2 * p) with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hev.pow_nonneg _
  set r := S ^ (((2 * p : ℕ) : ℝ)⁻¹) with hr
  have r0 : 0 ≤ r := Real.rpow_nonneg S0 _
  have hrp : r ^ (2 * p) = S := Real.rpow_inv_natCast_pow S0 (by omega)
  have hle : ‖A‖ ≤ r := by
    have hn : ‖A‖ = ‖diagonal (fun i => (hA.eigenvalues i : ℂ))‖ := by
      conv_lhs => rw [spec_eq hA]
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hA.eigenvectorUnitary.2),
        CStarRing.norm_coe_unitary_mul]
    rw [hn, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg r0]
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine le_of_pow_le_pow_left₀ (n := 2 * p) (by omega) r0 ?_
    rw [hrp, hev.pow_abs]
    exact Finset.single_le_sum (f := fun i => hA.eigenvalues i ^ (2 * p)) (fun j _ => hev.pow_nonneg _)
      (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle _).trans_eq hrp

/-- `tr(M N) ≥ 0` for `M = Y^{2q}` and `N` positive semidefinite. -/
lemma trace_pow_mul_nonneg (hA : A.IsHermitian) (q : ℕ) {N : Matrix n n ℂ} (hN : N.PosSemidef) :
    0 ≤ (A ^ (2 * q) * N).trace.re := by
  have e : (A ^ (2 * q) * N).trace = (A ^ q * N * (A ^ q)ᴴ).trace := by
    rw [(hA.pow q).eq, trace_mul_comm (A ^ q * N), ← Matrix.mul_assoc, ← pow_add, two_mul]
  rw [e]
  exact (Complex.nonneg_iff.1 (hN.mul_mul_conjTranspose_same (A ^ q)).trace_nonneg).1

end QD.M9Smoothing
