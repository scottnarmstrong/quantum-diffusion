module

public import QD.Defs.M1.Matrices
public import QD.Lib.MatrixNorms
public import QD.Lib.MatrixBasics
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Library: Schatten norms through eigenvalues and singular values

The approximation statements are adapted from `HCPoly/Entry/Analysis/SingularValueTheory.lean` of the repository
`scottnarmstrong/HighContrastHomogenization` (`singularValueAt_le_norm_sub`, `exists_rank_approximation`, written there for
real square matrices; here complex and rectangular).
-/

@[expose] public section

open Polynomial Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.SchattenNorm

section Spectral

variable {ι κ m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype m]
  [Fintype n] [DecidableEq n]

/-- The eigenvalues `λᵢ ≥ 0` of `Z^* Z`, indexed by the columns of `Z`. -/
noncomputable abbrev gram (Z : Matrix m n ℂ) : n → ℝ :=
  (isHermitian_conjTranspose_mul_self Z).eigenvalues

theorem gram_nonneg (Z : Matrix m n ℂ) (i : n) : 0 ≤ gram Z i :=
  eigenvalues_conjTranspose_mul_self_nonneg Z i

/-- A sum over the eigenvalues read from the roots of the characteristic polynomial. -/
theorem sum_eigenvalues_of_roots {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {s : Multiset ℝ}
    (h : H.charpoly.roots = s.map (fun x : ℝ => (x : ℂ))) (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = (s.map f).sum := by
  rw [hH.roots_charpoly_eq_eigenvalues] at h
  have h' : Finset.univ.val.map hH.eigenvalues = s := by
    have hinj : Function.Injective (fun x : ℝ => (x : ℂ)) := Complex.ofReal_injective
    apply Multiset.map_injective hinj
    rw [Multiset.map_map]
    exact h
  rw [← h']
  simp only [Multiset.map_map, Function.comp_def]
  rfl

/-- The roots of `X ^ a * χ_H` for Hermitian `H`: `a` zeros and the eigenvalues. -/
theorem roots_X_pow_mul_charpoly {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (a : ℕ) :
    (X ^ a * H.charpoly).roots =
      (Multiset.replicate a (0 : ℝ) + Finset.univ.val.map hH.eigenvalues).map (fun x : ℝ => (x : ℂ)) := by
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) H.charpoly_monic.ne_zero), roots_X_pow,
    hH.roots_charpoly_eq_eigenvalues, Multiset.map_add, Multiset.map_replicate, Multiset.map_map,
    Multiset.nsmul_singleton]
  simp

/-- Eigenvalue sums of `f` with `f 0 = 0` agree when the characteristic polynomials agree up to powers of `X`. -/
theorem sum_eigenvalues_eq_of_X_pow_mul {H : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (a b : ℕ) (h : X ^ a * H.charpoly = X ^ b * K.charpoly) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (hH.eigenvalues i) = ∑ j, f (hK.eigenvalues j) := by
  have e := congrArg Polynomial.roots h
  rw [roots_X_pow_mul_charpoly hH, roots_X_pow_mul_charpoly hK] at e
  have hinj : Function.Injective (fun x : ℝ => (x : ℂ)) := Complex.ofReal_injective
  have e' := congrArg (fun s : Multiset ℝ => (s.map f).sum) (Multiset.map_injective hinj e)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, hf, Multiset.sum_replicate, smul_zero,
    zero_add, Multiset.map_map, Function.comp_def] at e'
  exact e'

/-- Eigenvalue sums of a unitarily diagonalized Hermitian matrix. -/
theorem sum_eigenvalues_of_diagonalization {H V : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι → ℝ)
    (hV : Vᴴ * V = 1) (hHV : H = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = ∑ i, f (d i) := by
  have hc : H.charpoly = (diagonal (fun i => (d i : ℂ))).charpoly := by
    rw [hHV, charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hr : H.charpoly.roots = (Finset.univ.val.map d).map (fun x : ℝ => (x : ℂ)) := by
    rw [hc, charpoly_diagonal, Multiset.map_map]
    simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => (d i : ℂ))
  rw [sum_eigenvalues_of_roots hH hr, Multiset.map_map]
  rfl

/-- `star U * H * U` is diagonal for the eigenvector unitary `U` of a Hermitian `H`. -/
theorem star_mul_mul_eigenvectorUnitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * H * (hH.eigenvectorUnitary : Matrix ι ι ℂ) =
      diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
  have h := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  exact h

/-- The spectral theorem in the form `H = U diag(λ) U^*`. -/
theorem eq_eigenvectorUnitary_mul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem eigenvectorUnitary_star_mul_self {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_star_mul_self _

theorem eigenvectorUnitary_mul_star_self {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

/-- The Gram matrix diagonalized: `(Z U)^* (Z U) = diag λ` for the eigenvector unitary `U` of `Z^* Z`. -/
theorem gram_diag (Z : Matrix m n ℂ) :
    (Z * ((isHermitian_conjTranspose_mul_self Z).eigenvectorUnitary : Matrix n n ℂ))ᴴ *
        (Z * ((isHermitian_conjTranspose_mul_self Z).eigenvectorUnitary : Matrix n n ℂ)) =
      diagonal (fun i => (gram Z i : ℂ)) := by
  rw [← star_mul_mul_eigenvectorUnitary (isHermitian_conjTranspose_mul_self Z), conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- `λ ^ (p / 2) = (√λ) ^ p` for `λ ≥ 0`. -/
theorem rpow_half_eq_sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : x ^ (p / 2) = √x ^ p := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  ring_nf

theorem schattenNorm_nonneg (p : ℝ) (Z : Matrix m n ℂ) : 0 ≤ schattenNorm p Z :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (gram_nonneg Z i) _) _

theorem sum_gram_rpow_nonneg (p : ℝ) (Z : Matrix m n ℂ) : 0 ≤ ∑ i, gram Z i ^ (p / 2) :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (gram_nonneg Z i) _

/-- `‖Z‖_p ^ p = ∑ᵢ λᵢ ^ (p / 2)` for `p > 0`. -/
theorem schattenNorm_rpow {p : ℝ} (hp : 0 < p) (Z : Matrix m n ℂ) :
    schattenNorm p Z ^ p = ∑ i, gram Z i ^ (p / 2) := by
  unfold schattenNorm
  rw [← Real.rpow_mul (sum_gram_rpow_nonneg p Z), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- **Adjoint invariance**: `‖Z^*‖_p = ‖Z‖_p` for `p ≠ 0`. -/
theorem schattenNorm_conjTranspose [DecidableEq m] {p : ℝ} (hp : p ≠ 0) (Z : Matrix m n ℂ) :
    schattenNorm p Zᴴ = schattenNorm p Z := by
  unfold schattenNorm
  congr 1
  refine sum_eigenvalues_eq_of_X_pow_mul (isHermitian_conjTranspose_mul_self Zᴴ)
    (isHermitian_conjTranspose_mul_self Z) (Fintype.card n) (Fintype.card m) ?_ (fun x => x ^ (p / 2)) ?_
  · rw [conjTranspose_conjTranspose]
    exact charpoly_mul_comm' Z Zᴴ
  · exact Real.zero_rpow (div_ne_zero hp two_ne_zero)

end Spectral

/-! ### Decreasing singular values -/

section SingularValues

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The `k`-th singular value of `Z`, in decreasing order from `k = 0`, padded by zero. -/
noncomputable def sv (Z : Matrix m n ℂ) (k : ℕ) : ℝ :=
  if h : k < Fintype.card n then √((isHermitian_conjTranspose_mul_self Z).eigenvalues₀ ⟨k, h⟩) else 0

theorem sv_nonneg (Z : Matrix m n ℂ) (k : ℕ) : 0 ≤ sv Z k := by
  unfold sv
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem sv_of_le (Z : Matrix m n ℂ) {k : ℕ} (hk : Fintype.card n ≤ k) : sv Z k = 0 :=
  dite_eq_right (Nat.not_lt.mpr hk)

theorem sv_antitone (Z : Matrix m n ℂ) : Antitone (sv Z) := by
  intro i j hij
  by_cases hj : j < Fintype.card n
  · have hi : i < Fintype.card n := lt_of_le_of_lt hij hj
    simp only [sv, dite_eq_left hi, dite_eq_left hj]
    exact Real.sqrt_le_sqrt ((isHermitian_conjTranspose_mul_self Z).eigenvalues₀_antitone
      (show (⟨i, hi⟩ : Fin _) ≤ ⟨j, hj⟩ from hij))
  · rw [sv_of_le Z (Nat.le_of_not_lt hj)]
    exact sv_nonneg Z i

/-- The enumeration of the columns used by `IsHermitian.eigenvalues`. -/
noncomputable abbrev colEquiv (n : Type*) [Fintype n] : n ≃ Fin (Fintype.card n) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

theorem gram_eq_eigenvalues₀ (Z : Matrix m n ℂ) (i : n) :
    gram Z i = (isHermitian_conjTranspose_mul_self Z).eigenvalues₀ (colEquiv n i) := rfl

theorem eigenvalues₀_gram_nonneg (Z : Matrix m n ℂ) (x : Fin (Fintype.card n)) :
    0 ≤ (isHermitian_conjTranspose_mul_self Z).eigenvalues₀ x := by
  have h := gram_nonneg Z ((colEquiv n).symm x)
  rwa [gram_eq_eigenvalues₀, Equiv.apply_symm_apply] at h

theorem sv_sq (Z : Matrix m n ℂ) {k : ℕ} (hk : k < Fintype.card n) :
    sv Z k ^ 2 = (isHermitian_conjTranspose_mul_self Z).eigenvalues₀ ⟨k, hk⟩ := by
  rw [sv, dite_eq_left hk, Real.sq_sqrt (eigenvalues₀_gram_nonneg Z _)]

/-- Sums over the decreasing singular values are sums over the eigenvalues of `Z^* Z`. -/
theorem sum_range_sv (Z : Matrix m n ℂ) (g : ℝ → ℝ) (hg : g 0 = 0) {N : ℕ} (hN : Fintype.card n ≤ N) :
    ∑ k ∈ Finset.range N, g (sv Z k) = ∑ i, g √(gram Z i) := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hN) (fun k _ hk => by
    rw [sv_of_le Z (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), hg])]
  rw [← Fin.sum_univ_eq_sum_range, ← (colEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sv, dite_eq_left (colEquiv n i).isLt, gram_eq_eigenvalues₀]

/-- The Schatten norm through the decreasing singular values. -/
theorem schattenNorm_eq_sum_sv {p : ℝ} (hp : 0 < p) (Z : Matrix m n ℂ) {N : ℕ} (hN : Fintype.card n ≤ N) :
    schattenNorm p Z = (∑ k ∈ Finset.range N, sv Z k ^ p) ^ (1 / p) := by
  rw [sum_range_sv Z (fun x => x ^ p) (Real.zero_rpow hp.ne') hN]
  unfold schattenNorm
  congr 1
  exact Finset.sum_congr rfl fun i _ => rpow_half_eq_sqrt_rpow (gram_nonneg Z i) p

theorem schattenNorm_rpow_eq_sum_sv {p : ℝ} (hp : 0 < p) (Z : Matrix m n ℂ) {N : ℕ}
    (hN : Fintype.card n ≤ N) : schattenNorm p Z ^ p = ∑ k ∈ Finset.range N, sv Z k ^ p := by
  rw [schattenNorm_eq_sum_sv hp Z hN, ← Real.rpow_mul (Finset.sum_nonneg fun k _ =>
    Real.rpow_nonneg (sv_nonneg Z k) p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-! ### Euclidean norms of vectors -/

omit [DecidableEq n] in
theorem sum_norm_sq_mulVec (B : Matrix m n ℂ) (v : n → ℂ) :
    ((∑ i, ‖(B *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Bᴴ * B) *ᵥ v) := by
  rw [← QD.Lib.MatrixBasics.star_dotProduct_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem star_dotProduct_diagonal_mulVec (d : n → ℝ) (v : n → ℂ) :
    star v ⬝ᵥ (diagonal (fun j => (d j : ℂ)) *ᵥ v) = ((∑ j, d j * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]
  rfl

/-- `∑ᵢ |(Z U v)ᵢ|² = ∑ⱼ λⱼ |vⱼ|²` for the eigenvector unitary `U` of `Z^* Z`. -/
theorem sum_norm_sq_gram_mulVec (Z : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i, ‖((Z * ((isHermitian_conjTranspose_mul_self Z).eigenvectorUnitary : Matrix n n ℂ)) *ᵥ v) i‖ ^ 2 =
      ∑ j, gram Z j * ‖v j‖ ^ 2 := by
  have h := sum_norm_sq_mulVec (Z * ((isHermitian_conjTranspose_mul_self Z).eigenvectorUnitary : Matrix n n ℂ)) v
  rw [gram_diag, star_dotProduct_diagonal_mulVec] at h
  exact_mod_cast h

/-! ### Operator norms -/

theorem norm_le_one_of_star_mul_self {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) : ‖W‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self W
  rw [hW, ← diagonal_one, l2_opNorm_diagonal] at h
  have h1 : ‖(fun _ : n => (1 : ℂ))‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  nlinarith [norm_nonneg W]

theorem norm_mul_le_of_star_mul_self (A : Matrix m n ℂ) {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) :
    ‖A * W‖ ≤ ‖A‖ :=
  (l2_opNorm_mul A W).trans (mul_le_of_le_one_right (norm_nonneg A) (norm_le_one_of_star_mul_self hW))

/-! ### Approximation by matrices of bounded rank -/

omit [Fintype m] [DecidableEq n] in
theorem exists_kernel_supported (B : Matrix m n ℂ) (e : n ≃ Fin (Fintype.card n)) {k : ℕ}
    (hk : k < Fintype.card n) (hB : B.rank ≤ k) :
    ∃ v : n → ℂ, v ≠ 0 ∧ B *ᵥ v = 0 ∧ ∀ i, k < (e i).val → v i = 0 := by
  classical
  let f : Fin (k + 1) → n := fun j => e.symm ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    simpa only [f, Equiv.apply_symm_apply] using congrArg (fun x => (e x).val) hij
  let J : Matrix n (Fin (k + 1)) ℂ := fun i j => if i = f j then 1 else 0
  have hJ (w : Fin (k + 1) → ℂ) (j : Fin (k + 1)) : (J *ᵥ w) (f j) = w j := by
    simp only [J, mulVec, dotProduct, hf.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hdim := (B * J).mulVecLin.finrank_range_add_finrank_ker
  have hBJ : (B * J).rank ≤ k := (rank_mul_le_left B J).trans hB
  have hker : LinearMap.ker (B * J).mulVecLin ≠ ⊥ := by
    apply Submodule.one_le_finrank_iff.mp
    change (B * J).rank + Module.finrank ℂ (LinearMap.ker (B * J).mulVecLin) =
      Module.finrank ℂ (Fin (k + 1) → ℂ) at hdim
    rw [Module.finrank_pi, Fintype.card_fin] at hdim
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨J *ᵥ w, ?_, ?_, ?_⟩
  · intro hz
    apply hw0
    funext j
    simpa only [hJ, Pi.zero_apply] using congrFun hz (f j)
  · rw [mulVec_mulVec]
    exact hw
  · intro i hi
    change ∑ j, J i j * w j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    have hij : i ≠ f j := by
      intro h
      have hv : (e i).val = j.val := by
        simpa only [f, Equiv.apply_symm_apply] using congrArg (fun x => (e x).val) h
      omega
    simp only [J, ite_eq_right hij, zero_mul]

/-- **Kernel bound**: `sv X k ≤ ‖Y‖` when `‖X v‖ ≤ ‖Y v‖` on the kernel of some `R` of rank `≤ k`. -/
theorem sv_le_of_ker {m' m'' : Type*} [Fintype m'] [Fintype m''] (X : Matrix m n ℂ) (Y : Matrix m' n ℂ)
    (R : Matrix m'' n ℂ) {k : ℕ} (hR : R.rank ≤ k)
    (hXY : ∀ v, R *ᵥ v = 0 → ∑ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖(Y *ᵥ v) i‖ ^ 2) : sv X k ≤ ‖Y‖ := by
  by_cases hk : k < Fintype.card n
  · set hG := isHermitian_conjTranspose_mul_self X
    set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
    have hU : Uᴴ * U = 1 := eigenvectorUnitary_star_mul_self hG
    obtain ⟨v, hv0, hvR, hv⟩ := exists_kernel_supported (R * U) (colEquiv n) hk
      ((rank_mul_le_left R U).trans hR)
    have hvpos : 0 < ∑ j, ‖v j‖ ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    have hlow : sv X k ^ 2 * ∑ j, ‖v j‖ ^ 2 ≤ ∑ i, ‖((X * U) *ᵥ v) i‖ ^ 2 := by
      rw [sum_norm_sq_gram_mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : k < (colEquiv n j).val
      · simp [hv j hj]
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [sv_sq X hk, gram_eq_eigenvalues₀]
        exact hG.eigenvalues₀_antitone (show colEquiv n j ≤ ⟨k, hk⟩ from Nat.le_of_not_lt hj)
    have hker : R *ᵥ (U *ᵥ v) = 0 := by rw [mulVec_mulVec]; exact hvR
    have hmid := hXY (U *ᵥ v) hker
    rw [mulVec_mulVec, mulVec_mulVec] at hmid
    have hup := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (Y * U) v
    have hn : ‖Y * U‖ ^ 2 ≤ ‖Y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le_of_star_mul_self Y hU) 2
    have h2 : sv X k ^ 2 ≤ ‖Y‖ ^ 2 := by
      have := hlow.trans (hmid.trans (hup.trans (mul_le_mul_of_nonneg_right hn hvpos.le)))
      exact le_of_mul_le_mul_right this hvpos
    exact (sq_le_sq₀ (sv_nonneg X k) (norm_nonneg _)).1 h2
  · rw [sv_of_le X (Nat.le_of_not_lt hk)]
    exact norm_nonneg _

/-- **Lower bound** for approximation: `sv Z k ≤ ‖Z - R‖` when `rank R ≤ k`. -/
theorem sv_le_norm_sub (X R : Matrix m n ℂ) {k : ℕ} (hR : R.rank ≤ k) : sv X k ≤ ‖X - R‖ :=
  sv_le_of_ker X (X - R) R hR fun v hv => by rw [sub_mulVec, hv, sub_zero]

/-- **Upper bound** for approximation: some `R` of rank `≤ k` has `‖Z - R‖ ≤ sv Z k`. -/
theorem exists_rank_le_norm_sub_le (X : Matrix m n ℂ) (k : ℕ) :
    ∃ R : Matrix m n ℂ, R.rank ≤ k ∧ ‖X - R‖ ≤ sv X k := by
  classical
  by_cases hk : k < Fintype.card n
  · set hG := isHermitian_conjTranspose_mul_self X
    set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
    have hU : Uᴴ * U = 1 := eigenvectorUnitary_star_mul_self hG
    have hU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_star_self hG
    let e := colEquiv n
    let a : n → ℂ := fun i => if (e i).val < k then 1 else 0
    let b : n → ℂ := fun i => if (e i).val < k then 0 else 1
    have ha : (diagonal a).rank ≤ k := by
      rw [rank_diagonal]
      have hlt (i : {i // a i ≠ 0}) : (e i.val).val < k := by
        by_contra h
        exact i.prop (ite_eq_right h)
      let f : {i // a i ≠ 0} → Fin k := fun i => ⟨(e i.val).val, hlt i⟩
      have hf : Function.Injective f := by
        intro i j hij
        apply Subtype.ext
        apply e.injective
        apply Fin.ext
        exact congrArg (fun x : Fin k => x.val) hij
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    refine ⟨X * U * diagonal a * Uᴴ, (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ha), ?_⟩
    have hres : X - X * U * diagonal a * Uᴴ = X * U * diagonal b * Uᴴ := by
      have hab : diagonal b = 1 - diagonal a := by
        rw [← diagonal_one, diagonal_sub]
        congr 1
        funext i
        simp only [a, b]
        split <;> simp
      rw [hab, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc X U Uᴴ, hU', Matrix.mul_one]
    rw [hres]
    have hUs : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, hU']
    refine (norm_mul_le_of_star_mul_self _ hUs).trans ?_
    have hgram : (X * U * diagonal b)ᴴ * (X * U * diagonal b) =
        diagonal (fun i => star (b i) * ((gram X i : ℂ) * b i)) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X * U)ᴴ, gram_diag, diagonal_mul_diagonal,
        diagonal_conjTranspose, diagonal_mul_diagonal]
      rfl
    have hsq : ‖X * U * diagonal b‖ * ‖X * U * diagonal b‖ ≤ sv X k * sv X k := by
      rw [← l2_opNorm_conjTranspose_mul_self, hgram, l2_opNorm_diagonal, ← sq, sv_sq X hk]
      refine (pi_norm_le_iff_of_nonneg (eigenvalues₀_gram_nonneg X _)).2 fun i => ?_
      by_cases hi : (e i).val < k
      · simp only [b, ite_eq_left hi, star_zero, zero_mul, norm_zero]
        exact eigenvalues₀_gram_nonneg X _
      · simp only [b, ite_eq_right hi, star_one, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (gram_nonneg X i)]
        rw [gram_eq_eigenvalues₀]
        exact hG.eigenvalues₀_antitone (show (⟨k, hk⟩ : Fin _) ≤ e i from Nat.le_of_not_lt hi)
    exact (mul_self_le_mul_self_iff (norm_nonneg _) (sv_nonneg X k)).2 hsq
  · refine ⟨X, (rank_le_card_width X).trans (Nat.le_of_not_lt hk), ?_⟩
    rw [sub_self, norm_zero]
    exact sv_nonneg X k

end SingularValues

/-! ### Squares, scalars and the Loewner order -/

section Facts

variable {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n]

/-- The square of a unitarily diagonalized matrix. -/
theorem mul_self_of_diagonalization {H V : Matrix ι ι ℂ} (d : ι → ℝ) (hV : Vᴴ * V = 1)
    (hHV : H = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    H * H = V * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
  subst hHV
  have e : V * diagonal (fun i => (d i : ℂ)) * Vᴴ * (V * diagonal (fun i => (d i : ℂ)) * Vᴴ) =
      V * (diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) * diagonal (fun i => (d i : ℂ))) * Vᴴ := by
    simp only [Matrix.mul_assoc]
  have hd : (fun i => (d i : ℂ) * (d i : ℂ)) = fun i => ((d i ^ 2 : ℝ) : ℂ) := by
    funext i
    push_cast
    ring
  rw [e, hV, Matrix.mul_one, diagonal_mul_diagonal, hd]

/-- `‖Z^* Z‖_q = ‖Z‖_{2q}²` for `q > 0`. -/
theorem schattenNorm_conjTranspose_mul_self {q : ℝ} (hq : 0 < q) (Z : Matrix m n ℂ) :
    schattenNorm q (Zᴴ * Z) = schattenNorm (2 * q) Z ^ 2 := by
  set hH := isHermitian_conjTranspose_mul_self Z
  have hU := eigenvectorUnitary_star_mul_self hH
  have hsq : (Zᴴ * Z)ᴴ * (Zᴴ * Z) = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((gram Z i ^ 2 : ℝ) : ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    rw [hH.eq]
    exact mul_self_of_diagonalization (gram Z) hU (eq_eigenvectorUnitary_mul hH)
  have hsum := sum_eigenvalues_of_diagonalization (isHermitian_conjTranspose_mul_self (Zᴴ * Z)) _ hU hsq
    (fun x => x ^ (q / 2))
  have hS := sum_gram_rpow_nonneg (2 * q) Z
  unfold schattenNorm
  rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul hS]
  have e1 : ∀ i, (gram Z i ^ 2) ^ (q / 2) = gram Z i ^ (2 * q / 2) := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (gram_nonneg Z i)]
    ring_nf
  simp only [e1]
  congr 1
  push_cast
  field_simp

/-- `‖Z Z^*‖_q = ‖Z‖_{2q}²` for `q > 0`. -/
theorem schattenNorm_mul_conjTranspose [DecidableEq m] {q : ℝ} (hq : 0 < q) (Z : Matrix m n ℂ) :
    schattenNorm q (Z * Zᴴ) = schattenNorm (2 * q) Z ^ 2 := by
  have h := schattenNorm_conjTranspose_mul_self hq Zᴴ
  rw [conjTranspose_conjTranspose] at h
  rw [h, schattenNorm_conjTranspose (by positivity) Z]

/-- **Homogeneity**: `‖c Z‖_p = |c| ‖Z‖_p` for `p > 0`. -/
theorem schattenNorm_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (Z : Matrix m n ℂ) :
    schattenNorm p (c • Z) = ‖c‖ * schattenNorm p Z := by
  set hH := isHermitian_conjTranspose_mul_self Z
  have hU := eigenvectorUnitary_star_mul_self hH
  have hd : (c • Z)ᴴ * (c • Z) = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((‖c‖ ^ 2 * gram Z i : ℝ) : ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have hdiag : diagonal (fun i => ((‖c‖ ^ 2 * gram Z i : ℝ) : ℂ)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) • diagonal (fun i => (gram Z i : ℂ)) := by
      rw [← diagonal_smul]
      congr 1
      funext i
      simp
    have e : (c • Z)ᴴ * (c • Z) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Zᴴ * Z) := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, RCLike.conj_mul,
        Complex.ofReal_pow]
      rfl
    rw [e, hdiag, Matrix.mul_smul, Matrix.smul_mul, ← eq_eigenvectorUnitary_mul hH]
  have hsum := sum_eigenvalues_of_diagonalization (isHermitian_conjTranspose_mul_self (c • Z)) _ hU hd
    (fun x => x ^ (p / 2))
  unfold schattenNorm
  rw [hsum]
  have e1 : ∀ i, (‖c‖ ^ 2 * gram Z i) ^ (p / 2) = ‖c‖ ^ p * gram Z i ^ (p / 2) := fun i => by
    rw [Real.mul_rpow (by positivity) (gram_nonneg Z i), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c)]
    ring_nf
  simp only [e1]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (sum_gram_rpow_nonneg p Z), ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- `(diag(√d) U^*)^* (diag(√d) U^*) = U diag(d) U^*` for `d ≥ 0`. -/
theorem sqrt_diag_gram (U : Matrix n n ℂ) (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (diagonal (fun i => ((√(d i) : ℝ) : ℂ)) * Uᴴ)ᴴ * (diagonal (fun i => ((√(d i) : ℝ) : ℂ)) * Uᴴ) =
      U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  have hs : ∀ i, √(d i) * √(d i) = d i := fun i => Real.mul_self_sqrt (hd i)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hs]

/-- A positive semidefinite matrix is a Gram matrix `C^* C`. -/
theorem exists_eq_conjTranspose_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ C : Matrix n n ℂ, A = Cᴴ * C :=
  ⟨_, ((sqrt_diag_gram _ _ hA.eigenvalues_nonneg).trans (eq_eigenvectorUnitary_mul hA.1).symm).symm⟩

/-- Singular values are monotone in the Gram matrix: `C^* C ⪯ D^* D` gives `s_k(C) ≤ s_k(D)`. -/
theorem sv_le_sv_of_posSemidef_sub {m' : Type*} [Fintype m'] {C : Matrix m n ℂ} {D : Matrix m' n ℂ}
    (hCD : (Dᴴ * D - Cᴴ * C).PosSemidef) (k : ℕ) : sv C k ≤ sv D k := by
  obtain ⟨R, hR, hDR⟩ := exists_rank_le_norm_sub_le D k
  refine (sv_le_of_ker C (D - R) R hR fun v hv => ?_).trans hDR
  rw [sub_mulVec, hv, sub_zero]
  have h := hCD.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, ← sum_norm_sq_mulVec D v, ← sum_norm_sq_mulVec C v, ← Complex.ofReal_sub,
    Complex.zero_le_real] at h
  linarith

/-- **Loewner monotonicity**: `0 ⪯ A ⪯ B` gives `‖A‖_p ≤ ‖B‖_p` for `p > 0`. -/
theorem schattenNorm_le_of_posSemidef_sub {p : ℝ} (hp : 0 < p) {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : schattenNorm p A ≤ schattenNorm p B := by
  have hB : B.PosSemidef := by simpa only [add_sub_cancel] using hA.add hBA
  obtain ⟨C, rfl⟩ := exists_eq_conjTranspose_mul_self hA
  obtain ⟨D, rfl⟩ := exists_eq_conjTranspose_mul_self hB
  have h2p : 0 < 2 * p := by positivity
  rw [schattenNorm_conjTranspose_mul_self hp, schattenNorm_conjTranspose_mul_self hp,
    schattenNorm_eq_sum_sv h2p C le_rfl, schattenNorm_eq_sum_sv h2p D le_rfl]
  refine pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (sv_nonneg C k) _) _)
    (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (sv_nonneg C k) _)
      (Finset.sum_le_sum fun k _ => Real.rpow_le_rpow (sv_nonneg C k) (sv_le_sv_of_posSemidef_sub hBA k) h2p.le)
      (by positivity)) 2

/-- `‖Z‖_2` is the Hilbert–Schmidt norm. -/
theorem schattenNorm_two_eq_hsNorm (Z : Matrix m n ℂ) : schattenNorm 2 Z = hsNorm Z := by
  have h1 : ∑ i, gram Z i = ∑ i, ∑ j, ‖Z i j‖ ^ 2 := by
    have h := congrArg RCLike.re (isHermitian_conjTranspose_mul_self Z).trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, map_sum, RCLike.ofReal_re,
      RCLike.star_def, RCLike.conj_mul] at h
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  unfold schattenNorm hsNorm
  rw [div_self two_ne_zero]
  simp only [Real.rpow_one]
  rw [h1, Real.sqrt_eq_rpow]

/-- `‖Z‖_p ≤ ‖Z‖_2` for `p ≥ 2`. -/
theorem schattenNorm_le_schattenNorm_two {p : ℝ} (hp : 2 ≤ p) (Z : Matrix m n ℂ) :
    schattenNorm p Z ≤ schattenNorm 2 Z := by
  set S := ∑ i, gram Z i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => gram_nonneg Z i
  have hne : (1 : ℝ) + (p / 2 - 1) ≠ 0 := ne_of_gt (by linarith)
  have key : ∑ i, gram Z i ^ (p / 2) ≤ S ^ (p / 2) := by
    calc ∑ i, gram Z i ^ (p / 2) = ∑ i, gram Z i * gram Z i ^ (p / 2 - 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show p / 2 = 1 + (p / 2 - 1) by ring, Real.rpow_add' (gram_nonneg Z i) hne, Real.rpow_one]
          ring_nf
      _ ≤ ∑ i, gram Z i * S ^ (p / 2 - 1) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (gram_nonneg Z i)
            (Finset.single_le_sum (fun j _ => gram_nonneg Z j) (Finset.mem_univ i)) (by linarith)) (gram_nonneg Z i)
      _ = S * S ^ (p / 2 - 1) := (Finset.sum_mul _ _ _).symm
      _ = S ^ (p / 2) := by
          rw [← Real.rpow_one_add' hS hne]
          ring_nf
  unfold schattenNorm
  rw [div_self two_ne_zero]
  simp only [Real.rpow_one]
  calc (∑ i, gram Z i ^ (p / 2)) ^ (1 / p) ≤ (S ^ (p / 2)) ^ (1 / p) :=
        Real.rpow_le_rpow (sum_gram_rpow_nonneg p Z) key (by positivity)
    _ = S ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hS]
        congr 1
        field_simp

end Facts

end QD.Lib.SchattenNorm
