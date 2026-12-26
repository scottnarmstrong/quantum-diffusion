module

public import QD.Statements.M2.M2Schatten
public import QD.Statements.Background.SchattenInequalities
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities

/-!
# Matrix inequalities for Lemma 6.7

`F_q(M) = Tr (M^*M)^q`, the Schatten norms of functions of `M^*M`, and the second-order terms in eigenbases of `M^*M` and
`MM^*`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M2Schatten

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `F_q(M) = Tr (M^*M)^q`. -/
noncomputable def trPow (q : ℕ) (M : Matrix m n ℂ) : ℝ :=
  ((Mᴴ * M) ^ q).trace.re

/-- The squared Hilbert–Schmidt norm. -/
noncomputable def hs2 (M : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖ ^ 2

omit [DecidableEq m] [DecidableEq n] in
lemma hs2_nonneg (M : Matrix m n ℂ) : 0 ≤ hs2 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq m] [DecidableEq n] in
lemma trace_conjTranspose_mul_re (X Y : Matrix m n ℂ) : (Xᴴ * Y).trace = ∑ p : m × n, conj (X p.1 p.2) * Y p.1 p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [DecidableEq m] [DecidableEq n] in
lemma re_trace_conjTranspose_mul_self (M : Matrix m n ℂ) : (Mᴴ * M).trace.re = hs2 M := by
  rw [trace_conjTranspose_mul_re, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj']
  norm_cast

omit [DecidableEq m] [DecidableEq n] in
lemma norm_trace_conjTranspose_mul_le (X Y : Matrix m n ℂ) : ‖(Xᴴ * Y).trace‖ ≤ √(hs2 X) * √(hs2 Y) := by
  rw [trace_conjTranspose_mul_re]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  simp only [hs2, Fintype.sum_prod_type]

/-! ### Unitary diagonalizations -/

/-- `U diag(c) U^*`. -/
noncomputable def udiag (U : Matrix.unitaryGroup n ℂ) (c : n → ℝ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (U : Matrix n n ℂ)ᴴ

lemma unitary_star_mul (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Matrix.UnitaryGroup.star_mul_self U

lemma unitary_mul_star (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem U.2

lemma udiag_mul (U : Matrix.unitaryGroup n ℂ) (c d : n → ℝ) : udiag U c * udiag U d = udiag U (c * d) := by
  unfold udiag
  have h : ∀ X Y : Matrix n n ℂ, (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ *
      ((U : Matrix n n ℂ) * Y * (U : Matrix n n ℂ)ᴴ) = (U : Matrix n n ℂ) * (X * Y) * (U : Matrix n n ℂ)ᴴ := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ (U : Matrix n n ℂ), unitary_star_mul, Matrix.one_mul]
  rw [h, Matrix.diagonal_mul_diagonal]
  simp only [Pi.mul_apply, Complex.ofReal_mul]

lemma udiag_one (U : Matrix.unitaryGroup n ℂ) : udiag U (fun _ => 1) = 1 := by
  simp [udiag, unitary_mul_star]

lemma udiag_pow (U : Matrix.unitaryGroup n ℂ) (c : n → ℝ) (k : ℕ) : udiag U c ^ k = udiag U (c ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact (udiag_one U).symm
  | succ k ih => rw [pow_succ, ih, udiag_mul, pow_succ]

lemma udiag_conjTranspose (U : Matrix.unitaryGroup n ℂ) (c : n → ℝ) : (udiag U c)ᴴ = udiag U c := by
  unfold udiag
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

lemma trace_udiag (U : Matrix.unitaryGroup n ℂ) (c : n → ℝ) : (udiag U c).trace = ((∑ i, c i : ℝ) : ℂ) := by
  unfold udiag
  rw [Matrix.trace_mul_cycle, unitary_star_mul, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast
  rfl

lemma exists_udiag {A : Matrix n n ℂ} (hA : A.IsHermitian) : ∃ U : Matrix.unitaryGroup n ℂ, A = udiag U hA.eigenvalues := by
  refine ⟨hA.eigenvectorUnitary, ?_⟩
  conv_lhs => rw [hA.spectral_theorem]
  rfl

/-- The eigenvalues of a Hermitian matrix given as `U diag(c) U^*` are the `c i`, with multiplicity. -/
lemma sum_eigenvalues_udiag {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix.unitaryGroup n ℂ) (c : n → ℝ)
    (h : A = udiag U c) (f : ℝ → ℝ) : ∑ i, f (hA.eigenvalues i) = ∑ i, f (c i) := by
  have h1 : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (c i : ℂ)) := by
    rw [h, udiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_star_mul, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have h2 := hA.charpoly_eq
  rw [h1] at h2
  have h3 := congrArg Polynomial.roots h2
  have h4 : ∀ d : n → ℝ, (∏ i, (Polynomial.X - Polynomial.C (d i : ℂ))).roots =
      (Finset.univ.val.map d).map (fun x : ℝ => (x : ℂ)) := by
    intro d
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => (d i : ℂ))
    rwa [Multiset.map_map] at this
  change (∏ i, (Polynomial.X - Polynomial.C (c i : ℂ))).roots =
    (∏ i, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))).roots at h3
  rw [h4 c, h4 hA.eigenvalues] at h3
  have h5 := Multiset.map_injective Complex.ofReal_injective h3
  have h6 := congrArg (fun s => (s.map f).sum) h5
  simp only [Multiset.map_map] at h6
  exact h6.symm

omit [DecidableEq m] in
/-- The Schatten norm of `X` from a diagonalization of `X^*X`. -/
lemma schattenNorm_of_udiag (X : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) (c : n → ℝ) (h : Xᴴ * X = udiag U c)
    (r : ℝ) : schattenNorm r X = (∑ i, c i ^ (r / 2)) ^ (1 / r) := by
  unfold schattenNorm
  rw [sum_eigenvalues_udiag (Matrix.isHermitian_conjTranspose_mul_self X) U c h (fun x => x ^ (r / 2))]

/-! ### The data of one matrix -/

/-- Diagonalizations of `M^*M` and `MM^*`. -/
structure Diag (M : Matrix m n ℂ) where
  U : Matrix.unitaryGroup n ℂ
  a : n → ℝ
  V : Matrix.unitaryGroup m ℂ
  b : m → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ i, 0 ≤ b i
  hA : Mᴴ * M = udiag U a
  hB : M * Mᴴ = udiag V b

lemma nonempty_diag (M : Matrix m n ℂ) : Nonempty (Diag M) := by
  obtain ⟨U, hU⟩ := exists_udiag (Matrix.isHermitian_conjTranspose_mul_self M)
  obtain ⟨V, hV⟩ := exists_udiag (Matrix.isHermitian_mul_conjTranspose_self M)
  exact ⟨⟨U, _, V, _, Matrix.eigenvalues_conjTranspose_mul_self_nonneg M,
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg M, hU, hV⟩⟩

omit [DecidableEq n] in
lemma mul_pow_mul_conjTranspose [DecidableEq n] (M : Matrix m n ℂ) (k : ℕ) :
    M * (Mᴴ * M) ^ k * Mᴴ = (M * Mᴴ) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (M * Mᴴ) (k + 1), ← ih, pow_succ]
    simp only [Matrix.mul_assoc]

variable {M : Matrix m n ℂ}

lemma Diag.trPow_eq (d : Diag M) (q : ℕ) : trPow q M = ∑ i, d.a i ^ q := by
  rw [trPow, d.hA, udiag_pow, trace_udiag, Complex.ofReal_re]
  rfl

lemma Diag.trPow_eq' (d : Diag M) {q : ℕ} (hq : 1 ≤ q) : trPow q M = ∑ i, d.b i ^ q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h : ((M * Mᴴ) ^ (k + 1)).trace = ((Mᴴ * M) ^ (k + 1)).trace := by
    rw [← mul_pow_mul_conjTranspose, Matrix.trace_mul_cycle, pow_succ']
  rw [trPow, ← h, d.hB, udiag_pow, trace_udiag, Complex.ofReal_re]
  rfl

lemma Diag.trPow_nonneg (d : Diag M) (q : ℕ) : 0 ≤ trPow q M := by
  rw [d.trPow_eq]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (d.ha i) _

lemma trPow_nonneg (M : Matrix m n ℂ) (q : ℕ) : 0 ≤ trPow q M :=
  (nonempty_diag M).some.trPow_nonneg q

lemma eq_zero_of_trPow_eq_zero {q : ℕ} (hq : 1 ≤ q) (h : trPow q M = 0) : M = 0 := by
  obtain ⟨d⟩ := nonempty_diag M
  rw [d.trPow_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => pow_nonneg (d.ha i) _] at h
  have ha : d.a = 0 := funext fun i => (pow_eq_zero_iff (by omega)).1 (h i (Finset.mem_univ _))
  apply Matrix.conjTranspose_mul_self_eq_zero.1
  rw [d.hA, ha]
  simp [udiag]

/-- `F(M) = F_q(M)^{1/q}`. -/
lemma schattenNorm_sq_eq {q : ℕ} (hq : 1 ≤ q) (M : Matrix m n ℂ) :
    schattenNorm (2 * q) M ^ 2 = trPow q M ^ (1 / q : ℝ) := by
  obtain ⟨d⟩ := nonempty_diag M
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h1 : ∑ i, d.a i ^ (2 * (q : ℝ) / 2) = trPow q M := by
    rw [d.trPow_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
  rw [schattenNorm_of_udiag M d.U d.a d.hA, h1, ← Real.rpow_natCast, ← Real.rpow_mul (d.trPow_nonneg q)]
  congr 1
  push_cast
  field_simp

/-- `‖M‖²_{2q} ≤ ‖M‖²_{HS}`. -/
lemma trPow_rpow_le_hs2 {q : ℕ} (hq : 1 ≤ q) (M : Matrix m n ℂ) : trPow q M ^ (1 / q : ℝ) ≤ hs2 M := by
  obtain ⟨d⟩ := nonempty_diag M
  have hq0 : q ≠ 0 := by omega
  have h1 : hs2 M = ∑ i, d.a i := by
    rw [← re_trace_conjTranspose_mul_self, d.hA, trace_udiag, Complex.ofReal_re]
  have hs : 0 ≤ ∑ i, d.a i := Finset.sum_nonneg fun i _ => d.ha i
  have h2 : trPow q M ≤ (∑ i, d.a i) ^ q := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [d.trPow_eq, pow_succ', Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.ha i)
      (Finset.single_le_sum (fun j _ => d.ha j) (Finset.mem_univ i)) k) (d.ha i)
  rw [h1]
  refine (Real.rpow_le_rpow (d.trPow_nonneg q) h2 (by positivity)).trans_eq ?_
  rw [one_div, Real.pow_rpow_inv_natCast hs hq0]

/-! ### The gradient `M (M^*M)^{q-1}` -/

lemma Diag.gram_grad (d : Diag M) (q : ℕ) (hq : 1 ≤ q) (c : ℝ) :
    ((c : ℂ) • (M * (Mᴴ * M) ^ (q - 1)))ᴴ * ((c : ℂ) • (M * (Mᴴ * M) ^ (q - 1))) =
      udiag d.U (fun i => c ^ 2 * d.a i ^ (2 * q - 1)) := by
  have h : ((c : ℂ) • (M * (Mᴴ * M) ^ (q - 1)))ᴴ * ((c : ℂ) • (M * (Mᴴ * M) ^ (q - 1))) =
      ((c ^ 2 : ℝ) : ℂ) • (Mᴴ * M) ^ (2 * q - 1) := by
    have e : 2 * q - 1 = (q - 1) + 1 + (q - 1) := by omega
    have hh : ((Mᴴ * M) ^ (q - 1))ᴴ = (Mᴴ * M) ^ (q - 1) :=
      ((Matrix.isHermitian_conjTranspose_mul_self M).pow (q - 1)).eq
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e,
      pow_add, pow_succ]
    congr 1
    · rw [Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    · rw [pow_succ (Mᴴ * M) (q - 1)]
      simp only [Matrix.mul_assoc]
  rw [h, d.hA, udiag_pow]
  unfold udiag
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3
  funext i
  simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  push_cast
  ring

lemma Diag.hs2_grad (d : Diag M) {q : ℕ} (hq : 1 ≤ q) :
    hs2 (M * (Mᴴ * M) ^ (q - 1)) ≤ Fintype.card n * trPow q M ^ ((2 * q - 1 : ℝ) / q) := by
  have h := d.gram_grad q hq 1
  rw [Complex.ofReal_one, one_smul] at h
  rw [← re_trace_conjTranspose_mul_self, h, trace_udiag, Complex.ofReal_re, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [one_pow, one_mul]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hle : d.a i ^ q ≤ trPow q M := by
    rw [d.trPow_eq]
    exact Finset.single_le_sum (f := fun j => d.a j ^ q) (fun j _ => pow_nonneg (d.ha j) _) (Finset.mem_univ i)
  have hexp : 0 ≤ (2 * q - 1 : ℝ) / q := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by positivity)
  refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (pow_nonneg (d.ha i) _) hle hexp)
  rw [← Real.rpow_natCast (d.a i) q, ← Real.rpow_mul (d.ha i), ← Real.rpow_natCast (d.a i) (2 * q - 1),
    Nat.cast_sub (by omega : 1 ≤ 2 * q)]
  congr 1
  push_cast
  field_simp

/-! ### The second-order terms (proof of Lemma 6.7) -/

/-- `S(H) = Tr (MM^*)^{q-1} HH^* + Tr (M^*M)^{q-1} H^*H`. -/
noncomputable def secondBound (q : ℕ) (M H : Matrix m n ℂ) : ℝ :=
  ((M * Mᴴ) ^ (q - 1) * (H * Hᴴ)).trace.re + ((Mᴴ * M) ^ (q - 1) * (Hᴴ * H)).trace.re

lemma trace_udiag_sandwich (U : Matrix.unitaryGroup n ℂ) (V : Matrix.unitaryGroup m ℂ) (c : n → ℝ) (e : m → ℝ)
    (H : Matrix m n ℂ) :
    (udiag U c * Hᴴ * udiag V e * H).trace.re =
      ∑ s, ∑ r, c s * e r * ‖((V : Matrix m m ℂ)ᴴ * H * (U : Matrix n n ℂ)) r s‖ ^ 2 := by
  set K := (V : Matrix m m ℂ)ᴴ * H * (U : Matrix n n ℂ) with hK
  have h : (udiag U c * Hᴴ * udiag V e * H).trace =
      (Matrix.diagonal (fun i => (c i : ℂ)) * Kᴴ * Matrix.diagonal (fun i => (e i : ℂ)) * K).trace := by
    have e1 : udiag U c * Hᴴ * udiag V e * H = (U : Matrix n n ℂ) *
        (Matrix.diagonal (fun i => (c i : ℂ)) * (U : Matrix n n ℂ)ᴴ * Hᴴ * (V : Matrix m m ℂ) *
          Matrix.diagonal (fun i => (e i : ℂ)) * (V : Matrix m m ℂ)ᴴ * H) := by
      simp only [udiag, Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm, hK]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Complex.star_def]
  have : (c s : ℂ) * conj (K r s) * (e r : ℂ) * K r s = ((c s * e r * ‖K r s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [this, Complex.ofReal_re]

lemma trace_udiag_pair (U : Matrix.unitaryGroup n ℂ) (c e : n → ℝ) (X Y : Matrix n n ℂ) :
    (udiag U c * X * udiag U e * Y).trace =
      ∑ i, ∑ j, ((c i * e j : ℝ) : ℂ) * (((U : Matrix n n ℂ)ᴴ * X * U) i j * ((U : Matrix n n ℂ)ᴴ * Y * U) j i) := by
  have e1 : udiag U c * X * udiag U e * Y = (U : Matrix n n ℂ) *
      (Matrix.diagonal (fun i => (c i : ℂ)) * (U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (e i : ℂ)) * (U : Matrix n n ℂ)ᴴ * Y) := by
    simp only [udiag, Matrix.mul_assoc]
  have e2 : Matrix.diagonal (fun i => (c i : ℂ)) * (U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (e i : ℂ)) * (U : Matrix n n ℂ)ᴴ * Y * (U : Matrix n n ℂ) =
      Matrix.diagonal (fun i => (c i : ℂ)) * ((U : Matrix n n ℂ)ᴴ * X * U) *
        Matrix.diagonal (fun i => (e i : ℂ)) * ((U : Matrix n n ℂ)ᴴ * Y * U) := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, e2, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  push_cast
  ring

lemma secondBound_eq (d : Diag M) (q : ℕ) (H : Matrix m n ℂ) :
    secondBound q M H = ∑ s, ∑ r, (d.b r ^ (q - 1) + d.a s ^ (q - 1)) *
      ‖((d.V : Matrix m m ℂ)ᴴ * H * (d.U : Matrix n n ℂ)) r s‖ ^ 2 := by
  have h1 : ((M * Mᴴ) ^ (q - 1) * (H * Hᴴ)).trace =
      (udiag d.U (fun _ => 1) * Hᴴ * udiag d.V (d.b ^ (q - 1)) * H).trace := by
    rw [udiag_one, Matrix.one_mul, d.hB, udiag_pow, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h2 : ((Mᴴ * M) ^ (q - 1) * (Hᴴ * H)).trace =
      (udiag d.U (d.a ^ (q - 1)) * Hᴴ * udiag d.V (fun _ => 1) * H).trace := by
    rw [udiag_one, Matrix.mul_one, d.hA, udiag_pow, Matrix.mul_assoc]
  rw [secondBound, h1, h2, trace_udiag_sandwich, trace_udiag_sandwich, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.pow_apply]
  ring

lemma secondBound_nonneg (q : ℕ) (M H : Matrix m n ℂ) : 0 ≤ secondBound q M H := by
  obtain ⟨d⟩ := nonempty_diag M
  rw [secondBound_eq d]
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (add_nonneg (pow_nonneg (d.hb r) _) (pow_nonneg (d.ha s) _)) (sq_nonneg _)

lemma mixed_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k l N : ℕ} (h : k + l = N) : b ^ k * a ^ l ≤ b ^ N + a ^ N := by
  rcases le_total a b with hab | hab
  · have h1 : b ^ k * a ^ l ≤ b ^ N := by
      rw [← h, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab l) (pow_nonneg hb k)
    linarith [pow_nonneg ha N]
  · have h1 : b ^ k * a ^ l ≤ a ^ N := by
      rw [← h, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab k) (pow_nonneg ha l)
    linarith [pow_nonneg hb N]

/-- One term of the second derivative of `Tr (M^*M)^q`, with `k + l = q - 2`. -/
lemma second_term_le (q : ℕ) (M H : Matrix m n ℂ) {k l : ℕ} (h : k + 1 + l = q - 1) :
    ((Mᴴ * M) ^ k * (Hᴴ * M + Mᴴ * H) * (Mᴴ * M) ^ l * (Hᴴ * M + Mᴴ * H)).trace.re ≤ 4 * secondBound q M H := by
  obtain ⟨d⟩ := nonempty_diag M
  set P := Mᴴ * H with hP
  have hP' : Hᴴ * M = Pᴴ := by rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hP']
  set A := Mᴴ * M with hAdef
  have hAk : ∀ j, A ^ j = udiag d.U (d.a ^ j) := fun j => by rw [hAdef, d.hA, udiag_pow]
  have hAh : ∀ j, (A ^ j)ᴴ = A ^ j := fun j => by rw [hAk, udiag_conjTranspose]
  have key : ∀ (j j' : ℕ), j + 1 + j' = q - 1 → ∀ (s : n) (r : m),
      d.a s ^ j' * d.b r ^ (j + 1) ≤ d.b r ^ (q - 1) + d.a s ^ (q - 1) := by
    intro j j' hj s r
    rw [mul_comm]
    exact mixed_le (d.ha s) (d.hb r) (by omega)
  have hW : ∀ (c : n → ℝ) (e : m → ℝ), (∀ s r, c s * e r ≤ d.b r ^ (q - 1) + d.a s ^ (q - 1)) →
      (udiag d.U c * Hᴴ * udiag d.V e * H).trace.re ≤ secondBound q M H := by
    intro c e hce
    rw [trace_udiag_sandwich, secondBound_eq d]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_right (hce s r) (sq_nonneg _)
  -- the two terms with one `P` and one `P^*`
  have T1 : (A ^ k * P * A ^ l * Pᴴ).trace.re ≤ secondBound q M H := by
    have e1 : (A ^ k * P * A ^ l * Pᴴ).trace = (A ^ l * Hᴴ * (M * Mᴴ) ^ (k + 1) * H).trace := by
      have e2 : A ^ k * P * A ^ l * Pᴴ = (A ^ k * Mᴴ) * (H * A ^ l * Hᴴ * M) := by
        simp only [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have e3 : (H * A ^ l * Hᴴ * M) * (A ^ k * Mᴴ) = H * (A ^ l * Hᴴ * (M * A ^ k * Mᴴ)) := by
        simp only [Matrix.mul_assoc]
      rw [e2, Matrix.trace_mul_comm, e3, Matrix.trace_mul_comm, hAdef, mul_pow_mul_conjTranspose]
    rw [e1, hAk, d.hB, udiag_pow]
    exact hW _ _ fun s r => key k l h s r
  have T2 : (A ^ k * Pᴴ * A ^ l * P).trace.re ≤ secondBound q M H := by
    have e1 : A ^ k * Pᴴ * A ^ l * P = A ^ k * Hᴴ * (M * Mᴴ) ^ (l + 1) * H := by
      rw [← mul_pow_mul_conjTranspose, ← hAdef]
      simp only [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e1, hAk, d.hB, udiag_pow]
    exact hW _ _ fun s r => key l k (by omega) s r
  -- the term with two `P`
  have T3 : ‖(A ^ k * P * A ^ l * P).trace‖ ≤ secondBound q M H := by
    set N := (d.U : Matrix n n ℂ)ᴴ * P * (d.U : Matrix n n ℂ) with hN
    have hN' : (d.U : Matrix n n ℂ)ᴴ * Pᴴ * (d.U : Matrix n n ℂ) = Nᴴ := by
      simp only [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h0 : ∀ i j, 0 ≤ (d.a ^ k) i * (d.a ^ l) j := fun i j =>
      mul_nonneg (pow_nonneg (d.ha i) _) (pow_nonneg (d.ha j) _)
    have E1 : (A ^ k * P * A ^ l * Pᴴ).trace.re = ∑ i, ∑ j, (d.a ^ k) i * (d.a ^ l) j * ‖N i j‖ ^ 2 := by
      rw [hAk, hAk, trace_udiag_pair, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hN, hN', Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.re_ofReal_mul]
      norm_cast
    have E2 : (A ^ k * Pᴴ * A ^ l * P).trace.re = ∑ i, ∑ j, (d.a ^ k) i * (d.a ^ l) j * ‖N j i‖ ^ 2 := by
      rw [hAk, hAk, trace_udiag_pair, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hN, hN', Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.re_ofReal_mul]
      norm_cast
    have E3 : ‖(A ^ k * P * A ^ l * P).trace‖ ≤
        ∑ i, ∑ j, (d.a ^ k) i * (d.a ^ l) j * ((‖N i j‖ ^ 2 + ‖N j i‖ ^ 2) / 2) := by
      rw [hAk, hAk, trace_udiag_pair]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← hN, norm_mul, norm_mul (N i j), Complex.norm_real, Real.norm_of_nonneg (h0 i j)]
      refine mul_le_mul_of_nonneg_left ?_ (h0 i j)
      nlinarith only [sq_nonneg (‖N i j‖ - ‖N j i‖)]
    have E4 : ∑ i, ∑ j, (d.a ^ k) i * (d.a ^ l) j * ((‖N i j‖ ^ 2 + ‖N j i‖ ^ 2) / 2) =
        ((A ^ k * P * A ^ l * Pᴴ).trace.re + (A ^ k * Pᴴ * A ^ l * P).trace.re) / 2 := by
      rw [E1, E2, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith only [E3, E4, T1, T2]
  have T4 : ‖(A ^ k * Pᴴ * A ^ l * Pᴴ).trace‖ = ‖(A ^ k * P * A ^ l * P).trace‖ := by
    have e1 : (A ^ k * Pᴴ * A ^ l * Pᴴ)ᴴ = (P * A ^ l * P) * A ^ k := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAh, Matrix.mul_assoc]
    have e2 : (A ^ k * Pᴴ * A ^ l * Pᴴ)ᴴ.trace = (A ^ k * P * A ^ l * P).trace := by
      rw [e1, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [← e2, Matrix.trace_conjTranspose, norm_star]
  have hsplit : A ^ k * (Pᴴ + P) * A ^ l * (Pᴴ + P) =
      A ^ k * Pᴴ * A ^ l * Pᴴ + A ^ k * Pᴴ * A ^ l * P + A ^ k * P * A ^ l * Pᴴ + A ^ k * P * A ^ l * P := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hsplit]
  simp only [Matrix.trace_add, Complex.add_re]
  have h4 := (Complex.re_le_norm (A ^ k * Pᴴ * A ^ l * Pᴴ).trace).trans (T4.le.trans T3)
  have h3 := (Complex.re_le_norm (A ^ k * P * A ^ l * P).trace).trans T3
  linarith only [T1, T2, h3, h4]

/-! ### Trace Hölder (proof of Lemma 6.7) -/

/-- `‖Σ‖_q = (Tr Σ^q)^{1/q}` for `Σ = U diag(μ) U^*` with `μ ≥ 0`. -/
lemma schattenNorm_udiag (U : Matrix.unitaryGroup n ℂ) (μ : n → ℝ) (hμ : ∀ i, 0 ≤ μ i) (q : ℕ) :
    schattenNorm q (udiag U μ) = (∑ i, μ i ^ q) ^ (1 / q : ℝ) := by
  rw [schattenNorm_of_udiag _ U (μ * μ) (by rw [udiag_conjTranspose, udiag_mul])]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, ← pow_two, ← Real.rpow_natCast (μ i) 2, ← Real.rpow_mul (hμ i), ← Real.rpow_natCast (μ i) q]
  congr 1
  push_cast
  ring

lemma schattenNorm_posSemidef {T : Matrix n n ℂ} (hT : T.PosSemidef) {q : ℕ} :
    schattenNorm q T = (T ^ q).trace.re ^ (1 / q : ℝ) := by
  obtain ⟨U, hU⟩ := exists_udiag hT.isHermitian
  have h1 := schattenNorm_udiag U _ hT.eigenvalues_nonneg q
  rw [← hU] at h1
  rw [h1]
  have h2 : T ^ q = udiag U (hT.isHermitian.eigenvalues ^ q) := by
    conv_lhs => rw [hU]
    rw [udiag_pow]
  rw [h2, trace_udiag, Complex.ofReal_re]
  rfl

lemma abs_trace_pow_mul_le (hS : QD.SchattenInequalities.Stmt) {l : Type} [Fintype l] [DecidableEq l]
    {A : Matrix l l ℂ} (U : Matrix.unitaryGroup l ℂ) (a : l → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : A = udiag U a)
    {q : ℕ} (hq : 1 ≤ q) {T : Matrix l l ℂ} (hT : T.PosSemidef) :
    (A ^ (q - 1) * T).trace.re ≤ (∑ i, a i ^ q) ^ ((q - 1 : ℝ) / q) * schattenNorm q T := by
  rcases eq_or_lt_of_le hq with h1 | h2
  · subst h1
    rw [schattenNorm_posSemidef hT]
    simp
  have hq1 : (1 : ℝ) < q := by exact_mod_cast h2
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1' : (q : ℝ) - 1 ≠ 0 := by
    intro h
    linarith
  set p : ℝ := q / (q - 1) with hp
  have hp1 : 1 < p := by
    rw [hp, one_lt_div (by linarith)]
    linarith
  have hpq : 1 / p + 1 / (q : ℝ) = 1 := by
    rw [hp]
    field_simp
    ring
  have h := (hS l l l).2.2.2.1 p q hp1 hq1 hpq (A ^ (q - 1)) T
  have hn : schattenNorm p (A ^ (q - 1)) = (∑ i, a i ^ q) ^ ((q - 1 : ℝ) / q) := by
    have hg : (A ^ (q - 1))ᴴ * A ^ (q - 1) = udiag U (a ^ (q - 1) * a ^ (q - 1)) := by
      rw [hA, udiag_pow, udiag_conjTranspose, udiag_mul]
    rw [schattenNorm_of_udiag _ U _ hg]
    have e1 : 1 / p = (q - 1 : ℝ) / q := by
      rw [hp, one_div_div]
    rw [e1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← pow_add, ← Real.rpow_natCast (a i), ← Real.rpow_mul (ha i),
      ← Real.rpow_natCast (a i) q]
    congr 1
    rw [Nat.cast_add, Nat.cast_sub hq, hp, Nat.cast_one]
    field_simp
    ring
  rw [hn] at h
  exact (Complex.re_le_norm _).trans h

/-- The sum over the family of the second-order bounds. -/
lemma sum_secondBound_le (hS : QD.SchattenInequalities.Stmt) {m n κ : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype κ] {q : ℕ} (hq : 1 ≤ q) (M : Matrix m n ℂ) (H : κ → Matrix m n ℂ) :
    ∑ i, secondBound q M (H i) ≤ 2 * trPow q M ^ ((q - 1 : ℝ) / q) *
      max (schattenNorm q (∑ i, (H i)ᴴ * H i)) (schattenNorm q (∑ i, H i * (H i)ᴴ)) := by
  obtain ⟨d⟩ := nonempty_diag M
  have h1 : (∑ i, (H i)ᴴ * H i).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_conjTranspose_mul_self _
  have h2 : (∑ i, H i * (H i)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_self_mul_conjTranspose _
  have e : ∑ i, secondBound q M (H i) = ((M * Mᴴ) ^ (q - 1) * ∑ i, H i * (H i)ᴴ).trace.re +
      ((Mᴴ * M) ^ (q - 1) * ∑ i, (H i)ᴴ * H i).trace.re := by
    simp only [secondBound, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_add_distrib]
  have b1 := abs_trace_pow_mul_le hS d.V d.b d.hb d.hB hq h2
  have b2 := abs_trace_pow_mul_le hS d.U d.a d.ha d.hA hq h1
  rw [← d.trPow_eq' hq] at b1
  rw [← d.trPow_eq] at b2
  have h0 : 0 ≤ trPow q M ^ ((q - 1 : ℝ) / q) := Real.rpow_nonneg (d.trPow_nonneg q) _
  have m1 := mul_le_mul_of_nonneg_left (le_max_right (schattenNorm q (∑ i, (H i)ᴴ * H i))
    (schattenNorm q (∑ i, H i * (H i)ᴴ))) h0
  have m2 := mul_le_mul_of_nonneg_left (le_max_left (schattenNorm q (∑ i, (H i)ᴴ * H i))
    (schattenNorm q (∑ i, H i * (H i)ᴴ))) h0
  linarith only [e, b1, b2, m1, m2]

end QD.M2Schatten
