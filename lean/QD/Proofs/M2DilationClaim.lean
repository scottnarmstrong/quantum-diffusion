module

public import QD.Statements.M2.M2DilationClaim
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# The Hermitian dilation (`M2DilationClaim`)

The norm of a block diagonal matrix is the maximum of the norms of the blocks, because the block diagonal embedding is an injective
star homomorphism of C⋆-algebras. This gives the variance identity and `‖𝒟(Z)‖ = ‖Z‖`; the lower bound for the largest eigenvalue
tests the form of `c - 𝒟(Z)` on one vector.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QD.M2DilationClaim

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The block diagonal embedding as a star algebra homomorphism. -/
def blockDiagHom : StarAlgHom ℂ (Matrix m m ℂ × Matrix n n ℂ) (Matrix (m ⊕ n) (m ⊕ n) ℂ) where
  toFun p := Matrix.fromBlocks p.1 0 0 p.2
  map_one' := Matrix.fromBlocks_one
  map_mul' p q := by simp [Matrix.fromBlocks_multiply]
  map_zero' := Matrix.fromBlocks_zero
  map_add' p q := by simp [Matrix.fromBlocks_add]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  map_star' p := by
    simp [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]

/-- The norm of a block diagonal matrix. -/
theorem norm_blockDiag (P : Matrix m m ℂ) (Q : Matrix n n ℂ) :
    ‖Matrix.fromBlocks P 0 0 Q‖ = max ‖P‖ ‖Q‖ := by
  have hinj : Function.Injective (blockDiagHom (m := m) (n := n)) := by
    intro p q h
    have h' := Matrix.fromBlocks_inj.mp h
    exact Prod.ext h'.1 h'.2.2.2
  exact NonUnitalStarAlgHom.norm_map blockDiagHom hinj (P, Q)

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem dilation_isHermitian (Z : Matrix m n ℂ) : (dilation Z).IsHermitian := by
  simp [dilation, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]

theorem dilation_mul_self (Z : Matrix m n ℂ) :
    dilation Z * dilation Z = Matrix.fromBlocks (Z * Zᴴ) 0 0 (Zᴴ * Z) := by
  simp [dilation, Matrix.fromBlocks_multiply]

theorem norm_dilation (Z : Matrix m n ℂ) : ‖dilation Z‖ = ‖Z‖ := by
  have h1 : ‖dilation Z * dilation Z‖ = ‖Z‖ * ‖Z‖ := by
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self Zᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h2
    rw [dilation_mul_self, norm_blockDiag, h2, Matrix.l2_opNorm_conjTranspose_mul_self, max_self]
  have h3 := Matrix.l2_opNorm_conjTranspose_mul_self (dilation Z)
  rw [(dilation_isHermitian Z).eq, h1] at h3
  exact ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h3).symm

theorem sum_fromBlocks_diag {ι : Type} (s : Finset ι) (P : ι → Matrix m m ℂ) (Q : ι → Matrix n n ℂ) :
    ∑ i ∈ s, Matrix.fromBlocks (P i) 0 0 (Q i) = Matrix.fromBlocks (∑ i ∈ s, P i) 0 0 (∑ i ∈ s, Q i) := by
  have h := map_sum (blockDiagHom (m := m) (n := n)) (fun i => (P i, Q i)) s
  rw [← prod_mk_sum] at h
  exact h.symm

/-- The quadratic form of the dilation on the test vector `(s Z b, t b)`. -/
theorem le_of_dilation_le (Z : Matrix m n ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hpsd : (algebraMap ℝ (Matrix (m ⊕ n) (m ⊕ n) ℂ) c - dilation Z).PosSemidef) (b : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (Z *ᵥ b.ofLp)‖ ≤ c * ‖b‖ := by
  set a : EuclideanSpace ℂ m := WithLp.toLp 2 (Z *ᵥ b.ofLp) with ha
  set s : ℝ := ‖b‖ with hs
  set t : ℝ := ‖a‖ with ht
  rcases (norm_nonneg a).eq_or_lt with h0 | htpos
  · rw [ht, ← h0]
    exact mul_nonneg hc (norm_nonneg _)
  have hspos : 0 < s := by
    refine (norm_nonneg b).lt_of_ne fun h => ?_
    have hb : b = 0 := norm_eq_zero.mp h.symm
    have : a = 0 := by simp [ha, hb]
    simp [this] at htpos
  have self : ∀ {k : Type} [Fintype k] (x : EuclideanSpace ℂ k), star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    intro k _ x
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    norm_cast
  have haa : star a.ofLp ⬝ᵥ a.ofLp = ((t ^ 2 : ℝ) : ℂ) := self a
  have hbb : star b.ofLp ⬝ᵥ b.ofLp = ((s ^ 2 : ℝ) : ℂ) := self b
  have hZb : Z *ᵥ b.ofLp = a.ofLp := rfl
  have hZa : star b.ofLp ⬝ᵥ (Zᴴ *ᵥ a.ofLp) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hZb, haa]
  set v : m ⊕ n → ℂ := Sum.elim ((s : ℂ) • a.ofLp) ((t : ℂ) • b.ofLp) with hv
  have hsv : star v = Sum.elim ((s : ℂ) • star a.ofLp) ((t : ℂ) • star b.ofLp) := by
    funext i
    rcases i with i | i <;> simp [hv]
  have hvv : star v ⬝ᵥ v = ((2 * s ^ 2 * t ^ 2 : ℝ) : ℂ) := by
    rw [hsv, hv, sumElim_dotProduct_sumElim]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, haa, hbb]
    push_cast
    ring
  have hvDv : star v ⬝ᵥ (dilation Z *ᵥ v) = ((2 * s * t ^ 3 : ℝ) : ℂ) := by
    have hD : dilation Z *ᵥ v = Sum.elim ((t : ℂ) • a.ofLp) ((s : ℂ) • (Zᴴ *ᵥ a.ofLp)) := by
      rw [dilation, Matrix.fromBlocks_mulVec]
      simp [hv, Matrix.mulVec_smul, hZb]
    rw [hD, hsv, sumElim_dotProduct_sumElim]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, haa, hZa]
    push_cast
    ring
  have key := hpsd.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, hvv, hvDv, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at key
  change 0 ≤ c * (2 * s ^ 2 * t ^ 2) - 2 * s * t ^ 3 at key
  have hpos : 0 < 2 * s * t ^ 2 := by positivity
  have : 0 ≤ (2 * s * t ^ 2) * (c * s - t) := by
    calc (0 : ℝ) ≤ c * (2 * s ^ 2 * t ^ 2) - 2 * s * t ^ 3 := key
      _ = (2 * s * t ^ 2) * (c * s - t) := by ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this hpos)

theorem iSup_eigenvalues_dilation (Z : Matrix m n ℂ) (h : (dilation Z).IsHermitian) :
    (⨆ i, h.eigenvalues i) = ‖Z‖ := by
  rcases isEmpty_or_nonempty (m ⊕ n) with he | hne
  · rw [Real.iSup_of_isEmpty, ← norm_dilation, Subsingleton.elim (dilation Z) 0, norm_zero]
  have hle : ∀ i, h.eigenvalues i ≤ ⨆ j, h.eigenvalues j := fun i =>
    le_ciSup (Set.finite_range h.eigenvalues).bddAbove i
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    rw [← norm_dilation]
    exact (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i))
  set c := ⨆ j, h.eigenvalues j with hc
  have hpsd : (algebraMap ℝ (Matrix (m ⊕ n) (m ⊕ n) ℂ) c - dilation Z).PosSemidef := by
    refine Matrix.le_iff.mp (le_algebraMap_of_spectrum_le (fun x hx => ?_) h.isSelfAdjoint)
    rw [h.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hle i
  have hc0 : 0 ≤ c := by
    obtain ⟨i⟩ := hne
    have hd := hpsd.diag_nonneg (i := i)
    have hz : dilation Z i i = 0 := by rcases i with i | i <;> simp [dilation]
    rw [Matrix.sub_apply, hz, sub_zero, Matrix.algebraMap_matrix_apply, ite_eq_left rfl] at hd
    exact Complex.zero_le_real.mp hd
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc0 fun b => le_of_dilation_le Z c hc0 hpsd b

theorem proof : QD.M2DilationClaim.Stmt := by
  intro m n _ _ _ _
  refine ⟨fun Z => ⟨dilation_isHermitian Z, iSup_eigenvalues_dilation Z⟩, fun ι _ B => ?_⟩
  change ‖∑ i, dilation (B i) * dilation (B i)‖ = max ‖∑ i, B i * (B i)ᴴ‖ ‖∑ i, (B i)ᴴ * B i‖
  simp only [dilation_mul_self]
  rw [sum_fromBlocks_diag, norm_blockDiag]

end QD.M2DilationClaim
