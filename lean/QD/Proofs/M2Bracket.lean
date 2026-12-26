module

public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Statements.M2.M2GapClaim
public import QD.Statements.P1.SPsdClaim
public import QD.Statements.P1.MscEquationClaim
public import QD.Lib.Walk
public import QD.Lib.Direction
public import QD.Lib.MatrixNorms
public import QD.Proofs.M2Bracket.Map
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Proof of `QD.M2Bracket.Stmt` (Lemma 6.5) 

The map from the Brownian coordinates to the site field `τ S f_ι` (`QD.M2Bracket.Map`) and its dual bound the diagonal
correction; at `j = 0` it is added to the unmodified part by the two-square inequality. At `j ≠ 0` the correction vanishes and
the displaced direction of the root `b` is `λ_b D_b V_ι` with `|λ_b| ≤ 1` and `D_b` a diagonal unitary.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

namespace QD.M2Bracket

open QD.Lib.MatrixNorms

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Support and displacement of the directions -/

lemma direction_shift (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) (p q : Λ × Fin M)
    (h : direction S ι p q ≠ 0) : ∃ d, q.1.1 = p.1.1 + shift d := by
  have hs := direction_support S ι p q h
  split at hs
  · exact ⟨none, by rw [hs.1, hs.2]; simp [shift]⟩
  · rename_i b _
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨some (b.1.2, true), ?_⟩
      rw [h1, h2]
      rfl
    · refine ⟨some (b.1.2, false), ?_⟩
      rw [h1, h2]
      simp [shift, BondIndex.upper]

/-- `λ_b`: the displacement weight on the bond `b` (zero on a site). -/
def rootWeight (j : Fin 3 → ℕ) : Root Λ → ℂ
  | .inl _ => 0
  | .inr b => (displacementMonomial j (b.1.1.1 - b.upper.1) : ℂ)

/-- The diagonal signs `D_b`. -/
def rootSign (j : Fin 3 → ℕ) : Root Λ → Λ → ℂ
  | .inl _ => fun _ => 1
  | .inr b => fun x => if x = b.upper then (-1) ^ multiIndexAbs j else 1

lemma norm_rootSign (j : Fin 3 → ℕ) (b : Root Λ) (x : Λ) : ‖rootSign j b x‖ = 1 := by
  rcases b with y | b
  · simp [rootSign]
  · simp only [rootSign]
    split_ifs <;> simp

lemma norm_rootWeight_le (j : Fin 3 → ℕ) (b : Root Λ) : ‖rootWeight j b‖ ≤ 1 := by
  rcases b with y | b
  · simp [rootWeight]
  · simp only [rootWeight, displacementMonomial, Int.cast_prod, Int.cast_pow, norm_prod, norm_pow]
    refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => pow_le_one₀ (norm_nonneg _) ?_
    have : (b.1.1.1 - b.upper.1) i = -(Pi.single b.1.2 1 : Fin 3 → ℤ) i := by
      simp [BondIndex.upper, coordVec]
    rw [this, Pi.single_apply]
    split_ifs <;> simp

lemma orbDisplace_direction (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) (j : Fin 3 → ℕ) (hj : j ≠ 0) :
    orbDisplace j (direction S ι) =
      rootWeight j ι.root • (orbDiag (rootSign j ι.root) * direction S ι) := by
  have h0 : displacementMonomial j 0 = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
  ext p q
  simp only [orbDisplace, Matrix.smul_apply, orbDiag, Matrix.diagonal_mul, smul_eq_mul]
  by_cases h : direction S ι p q = 0
  · simp [h]
  rw [← mul_assoc]
  congr 1
  have hs := direction_support S ι p q h
  split at hs
  · rename_i x hx
    rw [hx, hs.1, hs.2, sub_self, h0]
    simp [rootWeight]
  · rename_i b hb
    rw [hb]
    have hne : b.1.1 ≠ b.upper := by
      intro he
      have := congrFun (congrArg Subtype.val he) b.1.2
      simp [BondIndex.upper, coordVec] at this
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [rootWeight, rootSign, h1, h2, hne]
    · have : displacementMonomial j (b.upper.1 - b.1.1.1) =
          (-1) ^ multiIndexAbs j * displacementMonomial j (b.1.1.1 - b.upper.1) := by
        unfold displacementMonomial multiIndexAbs
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← mul_pow]
        congr 1
        simp
      simp only [rootWeight, rootSign, h1, h2, this, ↓reduceIte]
      push_cast
      ring

lemma orbDisplace_orbDiag (j : Fin 3 → ℕ) (hj : j ≠ 0) (f : Λ → ℂ) :
    orbDisplace j (orbDiag (M := M) f) = 0 := by
  have h0 : displacementMonomial j 0 = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
  ext p q
  by_cases h : p = q
  · simp [orbDisplace, h, h0]
  · simp [orbDisplace, orbDiag, h]

lemma orbDisplace_zero (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : orbDisplace 0 Z = Z := by
  ext p q
  simp [orbDisplace, displacementMonomial]

/-! ### Elementary matrix facts -/

lemma trace_conjTranspose_mul_self_eq {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.conj_mul']
  push_cast
  exact Finset.sum_comm

lemma sq_hsNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma orbDiag_posSemidef {t : Λ → ℂ} (ht : ∀ x, 0 ≤ t x) : (orbDiag (M := M) t).PosSemidef :=
  Matrix.PosSemidef.diagonal fun p => ht p.1

lemma conj_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) :
    0 ≤ A * Z * Aᴴ :=
  Matrix.nonneg_iff_posSemidef.2 (hZ.mul_mul_conjTranspose_same _)

lemma smul_le_smul_real {n : Type*} [Fintype n] {D : Matrix n n ℂ} (hD : D.PosSemidef) {a b : ℝ}
    (hab : a ≤ b) : (a : ℂ) • D ≤ (b : ℂ) • D := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact hD.smul (Complex.zero_le_real.2 (sub_nonneg.2 hab))

/-! ### The diagonal correction -/

/-- `∑_ι diag(g_ι) Z diag(g_ι)^* ⪯ 2 K² diag(S⟨Z⟩)` when `g` or its conjugate satisfies the dual bound
(proof of Lemma 6.5). -/
lemma sum_orbDiag_conj_le {ι : Type*} [Fintype ι] (S : Matrix Λ Λ ℝ) (hS0 : ∀ x y, 0 ≤ S x y)
    (hSd : ∀ x, 1 / 2 ≤ S x x) (hM : 1 ≤ M) (g : ι → Λ → ℂ) (K : ℝ)
    (hg : ∀ β : Λ → ℂ, ∑ i, ‖∑ x, conj (g i x) * β x‖ ^ 2 ≤ K ^ 2 / M * ∑ x, ‖β x‖ ^ 2)
    (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hZ : Z.PosSemidef) :
    ∑ i, orbDiag (g i) * Z * (orbDiag (g i))ᴴ ≤
      ((2 * K ^ 2 : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z = Bᴴ * B := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hZ)
    exact ⟨B, hB⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set t : Λ → ℝ := fun x => (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ r, ‖B r (x, a)‖ ^ 2 with ht
  have ht0 : ∀ x, 0 ≤ t x := fun x => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htr : siteTraces (Bᴴ * B) = fun x => ((t x : ℝ) : ℂ) := by
    funext x
    have : ∀ a : Fin M, (Bᴴ * B) (x, a) (x, a) = ((∑ r, ‖B r (x, a)‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul']
      push_cast
      rfl
    unfold siteTraces siteTrace
    simp_rw [this]
    rw [ht]
    push_cast
    rfl
  have hSt : cplx S *ᵥ siteTraces (Bᴴ * B) = fun x => (((S *ᵥ t) x : ℝ) : ℂ) := by
    rw [htr]
    funext x
    simp [Matrix.mulVec, dotProduct, cplx]
  have hhalf : ∀ x, t x ≤ 2 * (S *ᵥ t) x := by
    intro x
    have h1 : S x x * t x ≤ (S *ᵥ t) x :=
      Finset.single_le_sum (f := fun y => S x y * t y) (fun y _ => mul_nonneg (hS0 _ _) (ht0 _)) (Finset.mem_univ x)
    have h2 := mul_le_mul_of_nonneg_right (hSd x) (ht0 x)
    linarith
  have hD : (orbDiag (M := M) (cplx S *ᵥ siteTraces (Bᴴ * B))).PosSemidef := by
    rw [hSt]
    refine orbDiag_posSemidef fun x => Complex.zero_le_real.2 ?_
    have := hhalf x
    have := ht0 x
    linarith
  have hsum : (∑ i, orbDiag (g i) * (Bᴴ * B) * (orbDiag (M := M) (g i))ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (Matrix.posSemidef_conjTranspose_mul_self B).mul_mul_conjTranspose_same _
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hD.smul (Complex.zero_le_real.2 (by positivity))).isHermitian.sub hsum.isHermitian) fun v => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  set β : Λ × Fin M → Λ → ℂ := fun r x => ∑ a : Fin M, B r (x, a) * v (x, a) with hβ
  set nv : Λ → ℝ := fun x => ∑ a : Fin M, ‖v (x, a)‖ ^ 2 with hnv
  have hnv0 : ∀ x, 0 ≤ nv x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have lhs : star v ⬝ᵥ ((∑ i, orbDiag (g i) * (Bᴴ * B) * (orbDiag (g i))ᴴ) *ᵥ v) =
      ((∑ i, ∑ r, ‖∑ x, conj (g i x) * β r x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : orbDiag (g i) * (Bᴴ * B) * (orbDiag (M := M) (g i))ᴴ =
        (B * (orbDiag (g i))ᴴ)ᴴ * (B * (orbDiag (g i))ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have er : ((B * (orbDiag (g i))ᴴ) *ᵥ v) r = ∑ x, conj (g i x) * β r x := by
      rw [← Matrix.mulVec_mulVec]
      unfold Matrix.mulVec dotProduct
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hβ]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
      have : ∑ q, (orbDiag (M := M) (g i))ᴴ (x, a) q * v q = conj (g i x) * v (x, a) := by
        change ((orbDiag (M := M) (g i))ᴴ *ᵥ v) (x, a) = _
        rw [orbDiag, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
        rfl
      rw [this]
      ring
    rw [Pi.star_apply, er, RCLike.star_def, Complex.conj_mul']
    push_cast
    rfl
  have rhs : star v ⬝ᵥ ((((2 * K ^ 2 : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces (Bᴴ * B))) *ᵥ v) =
      ((2 * K ^ 2 * ∑ x, (S *ᵥ t) x * nv x : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hSt, Complex.ofReal_mul (2 * K ^ 2)]
    congr 1
    unfold dotProduct orbDiag
    rw [Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hnv]
    simp only [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    ring
  rw [lhs, rhs, Complex.real_le_real]
  have hβle : ∀ x, ∑ r, ‖β r x‖ ^ 2 ≤ (M : ℝ) * t x * nv x := by
    intro x
    have h1 : ∀ r, ‖β r x‖ ^ 2 ≤ (∑ a : Fin M, ‖B r (x, a)‖ ^ 2) * nv x := by
      intro r
      have h0 : ‖β r x‖ ≤ ∑ a : Fin M, ‖B r (x, a)‖ * ‖v (x, a)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    refine (Finset.sum_le_sum fun r _ => h1 r).trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_comm, ht]
    simp only
    rw [mul_inv_cancel_left₀ hM0.ne']
  calc ∑ i, ∑ r, ‖∑ x, conj (g i x) * β r x‖ ^ 2
      = ∑ r, ∑ i, ‖∑ x, conj (g i x) * β r x‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ r, K ^ 2 / M * ∑ x, ‖β r x‖ ^ 2 := Finset.sum_le_sum fun r _ => hg (β r)
    _ = K ^ 2 / M * ∑ x, ∑ r, ‖β r x‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ K ^ 2 / M * ∑ x, (M : ℝ) * t x * nv x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hβle x) (by positivity)
    _ = K ^ 2 * ∑ x, t x * nv x := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp
    _ ≤ K ^ 2 * ∑ x, (2 * (S *ᵥ t) x) * nv x :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hhalf x) (hnv0 x)) (sq_nonneg _)
    _ = 2 * K ^ 2 * ∑ x, (S *ᵥ t) x * nv x := by
        simp only [mul_assoc, ← Finset.mul_sum]
        ring

/-! ### The map bound -/

/-- `∑_{xy} S_{xy} ‖Z'_{yx}‖²_HS`. -/
noncomputable def covForm (S : Matrix Λ Λ ℝ) (Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block Z' y x) ^ 2

lemma covForm_nonneg {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    0 ≤ covForm S Z' :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hS0 _ _) (sq_nonneg _)

/-- The three bounds of (6.18) for a family `W`, over all directions and before normalization. -/
def Bounds (S : Matrix Λ Λ ℝ) (C : ℝ) (W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  (∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
    ∑ ι, W ι * Z * (W ι)ᴴ ≤ (C : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) ∧
    ∑ ι, (W ι)ᴴ * Z * W ι ≤ (C : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z)) ∧
  (∀ u w : Λ × Fin M → ℂ,
    ∑ ι, ‖(Matrix.vecMulVec u w * W ι).trace‖ ^ 2 ≤ C * (M : ℝ)⁻¹ * covForm S (Matrix.vecMulVec u w)) ∧
  ∀ Z', ∑ ι, ‖(Z' * W ι).trace‖ ^ 2 ≤ C * covForm S Z'

/-- (6.19) (proof of Lemma 6.5). -/
lemma map_bound (S : Matrix Λ Λ ℝ) (s C₀ : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hC₀ : 0 < C₀)
    (hτ0 : 0 ≤ 1 - s) (hSnorm : ‖cplx S‖ ≤ 1)
    (horth : ∀ ι κ : CubeDirection Λ M, ι ≠ κ → ((direction S ι)ᴴ * direction S κ).trace = 0)
    (hhs : ∀ ι : CubeDirection Λ M, hsNorm (direction S ι) ^ 2 ≤ (M : ℝ)⁻¹)
    (hgap : matOpNorm (traceSolve S s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ C₀)
    (h : CubeDirection Λ M → Λ → ℂ)
    (hh : h = fun ι => ((1 - s : ℝ) : ℂ) • (cplx S *ᵥ traceCoeff S s G (direction S ι)))
    (u : CubeDirection Λ M → ℂ) :
    ∑ x, ‖∑ ι, u ι * h ι x‖ ^ 2 ≤ (7 * C₀ ^ 2) ^ 2 / M * ∑ ι, ‖u ι‖ ^ 2 := by
  set K : ℝ := 7 * C₀ ^ 2 with hK
  set τ : ℝ := 1 - s with hτ
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := direction S with hV
  set Z0 := ∑ ι, u ι • V ι with hZ0
  set U := ∑ ι, ‖u ι‖ ^ 2 with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsupp : ∀ p q : Λ × Fin M, Z0 p q ≠ 0 → ∃ d, q.1.1 = p.1.1 + shift d := by
    intro p q hpq
    rw [hZ0, Matrix.sum_apply] at hpq
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpq
    exact direction_shift S ι p q (right_ne_zero_of_mul hι)
  have hHS : ∑ p, ∑ q, ‖Z0 p q‖ ^ 2 ≤ (M : ℝ)⁻¹ * U := by
    have e : (Z0ᴴ * Z0).trace = ∑ ι, ((‖u ι‖ ^ 2 : ℝ) : ℂ) * ((V ι)ᴴ * V ι).trace := by
      rw [hZ0, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single ι]
      · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
          smul_eq_mul, RCLike.star_def, Complex.conj_mul']
        push_cast
        rfl
      · intro κ _ hκ
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          horth ι κ hκ.symm, smul_zero, smul_zero]
      · simp
    simp only [trace_conjTranspose_mul_self_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_inj] at e
    rw [e, hU, Finset.mul_sum]
    refine Finset.sum_le_sum fun ι _ => ?_
    rw [mul_comm (M : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_hsNorm]
    exact hhs ι
  set v := siteTraces (G * Z0 * G) with hv
  have hlin : ∑ ι, u ι • siteTraces (G * V ι * G) = v := by
    funext x
    rw [hv, hZ0, Finset.sum_apply]
    simp only [siteTraces, siteTrace, Pi.smul_apply, smul_eq_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_comm (f := fun a ι => u ι * (G * V ι * G) (x, a) (x, a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hu : ∀ x, ∑ ι, u ι * h ι x = -((τ : ℂ) * (cplx S *ᵥ (traceSolve S s G *ᵥ v)) x) := by
    intro x
    have e : ∑ ι, u ι • h ι = -((τ : ℂ) • (cplx S *ᵥ (traceSolve S s G *ᵥ v))) := by
      rw [← hlin]
      simp only [hh, traceCoeff, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_neg, Finset.smul_sum,
        smul_neg, Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun ι _ => smul_comm _ _ _
    have := congrFun e x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] using this
  have hI : ‖traceSolve S s G‖ ≤ C₀ := by
    have h1 : matOpNorm (traceSolve S s G) = ‖traceSolve S s G‖ := by rw [Matrix.cstar_norm_def]; rfl
    have h2 : 0 ≤ τ * matOpNorm (twoRes G Gᴴ) := mul_nonneg hτ0 (norm_nonneg _)
    linarith
  have hX : τ * ‖twoRes G Gᴴ‖ ≤ C₀ := by
    have h1 : matOpNorm (twoRes G Gᴴ) = ‖twoRes G Gᴴ‖ := by rw [Matrix.cstar_norm_def]; rfl
    have h2 : 0 ≤ matOpNorm (traceSolve S s G) := norm_nonneg _
    rw [← h1]
    linarith
  have hv2 := sum_norm_sq_siteTraces_le G Z0 hsupp
  rw [← hv] at hv2
  have h3 := sum_norm_sq_mulVec_le (cplx S) (traceSolve S s G *ᵥ v)
  have h4 := sum_norm_sq_mulVec_le (traceSolve S s G) v
  have h5 : ∑ x, ‖(cplx S *ᵥ (traceSolve S s G *ᵥ v)) x‖ ^ 2 ≤
      C₀ ^ 2 * ((7 * ‖twoRes G Gᴴ‖) ^ 2 * ((M : ℝ)⁻¹ * U)) := by
    refine h3.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hSnorm)).trans (h4.trans ?_))
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hI 2)
      (hv2.trans (mul_le_mul_of_nonneg_left hHS (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  simp_rw [hu, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0, mul_pow]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans ?_
  have h6 := pow_le_pow_left₀ (mul_nonneg hτ0 (norm_nonneg _)) hX 2
  calc τ ^ 2 * (C₀ ^ 2 * ((7 * ‖twoRes G Gᴴ‖) ^ 2 * ((M : ℝ)⁻¹ * U)))
      = (τ * ‖twoRes G Gᴴ‖) ^ 2 * (49 * C₀ ^ 2 * ((M : ℝ)⁻¹ * U)) := by ring
    _ ≤ C₀ ^ 2 * (49 * C₀ ^ 2 * ((M : ℝ)⁻¹ * U)) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = K ^ 2 / M * U := by rw [hK]; ring
/-- (6.20) (proof of Lemma 6.5), from the dual bound. -/
lemma sum_trace_orbDiag_le {ι : Type*} [Fintype ι] (h : ι → Λ → ℂ) (L : ℝ)
    (hdual : ∀ w : Λ → ℂ, ∑ i, ‖∑ x, w x * h i x‖ ^ 2 ≤ L * ∑ x, ‖w x‖ ^ 2)
    (Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ i, ‖(Z' * orbDiag (h i)).trace‖ ^ 2 ≤ L * ∑ x, ‖(block Z' x x).trace‖ ^ 2 := by
  have e : ∀ i, (Z' * orbDiag (h i)).trace = ∑ x, (block Z' x x).trace * h i x := by
    intro i
    simp only [Matrix.trace, Matrix.diag_apply, orbDiag, Matrix.mul_diagonal, Fintype.sum_prod_type, block,
      Finset.sum_mul]
  simp_rw [e]
  exact hdual _

/-! ### `j = 0` -/

lemma bounds_zero (S : Matrix Λ Λ ℝ) (hS0 : ∀ x y, 0 ≤ S x y) (hSd : ∀ x, 1 / 2 ≤ S x x) (hM : 1 ≤ M)
    (V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hVh : ∀ ι, (V ι)ᴴ = V ι)
    (h : CubeDirection Λ M → Λ → ℂ) (K C : ℝ) (h2C : 2 + 4 * K ^ 2 ≤ C)
    (hdual : ∀ w : Λ → ℂ, ∑ ι, ‖∑ x, w x * h ι x‖ ^ 2 ≤ K ^ 2 / M * ∑ x, ‖w x‖ ^ 2)
    (hVZV : ∀ Z, ∑ ι, V ι * Z * (V ι)ᴴ = orbDiag (cplx S *ᵥ siteTraces Z))
    (hVtr : ∀ Z', ∑ ι, ‖(Z' * V ι).trace‖ ^ 2 = (M : ℝ)⁻¹ * covForm S Z')
    (W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hW : ∀ ι, W ι = V ι - orbDiag (h ι)) :
    Bounds S C W := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMi : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  have hMi0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have hQ0 := covForm_nonneg (M := M) hS0
  have hconj : ∀ β : Λ → ℂ, ∑ ι, ‖∑ x, conj (h ι x) * β x‖ ^ 2 ≤ K ^ 2 / M * ∑ x, ‖β x‖ ^ 2 := by
    intro β
    have e : ∀ ι, ‖∑ x, conj (h ι x) * β x‖ = ‖∑ x, conj (β x) * h ι x‖ := by
      intro ι
      rw [← RCLike.norm_conj, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    simp_rw [e]
    simpa only [RCLike.norm_conj] using hdual (fun x => conj (β x))
  have hplain : ∀ β : Λ → ℂ, ∑ ι, ‖∑ x, conj (conj (h ι x)) * β x‖ ^ 2 ≤ K ^ 2 / M * ∑ x, ‖β x‖ ^ 2 := by
    intro β
    simp only [Complex.conj_conj, mul_comm (h _ _)]
    exact hdual β
  have hdiagtr := sum_trace_orbDiag_le (M := M) h _ hdual
  have hD : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (orbDiag (M := M) (cplx S *ᵥ siteTraces Z)).PosSemidef := by
    intro Z hZ
    rw [← hVZV]
    exact Matrix.posSemidef_sum _ fun ι _ => hZ.mul_mul_conjTranspose_same _
  unfold Bounds
  have hstar : ∀ ι, (W ι)ᴴ = V ι - orbDiag (fun x => conj (h ι x)) := by
    intro ι
    rw [hW, Matrix.conjTranspose_sub, hVh, orbDiag, Matrix.diagonal_conjTranspose]
    rfl
  have htr : ∀ Z', ∑ ι, ‖(Z' * W ι).trace‖ ^ 2 ≤
      2 * ((M : ℝ)⁻¹ * covForm S Z') + 2 * (K ^ 2 / M * ∑ x, ‖(block Z' x x).trace‖ ^ 2) := by
    intro Z'
    have : ∀ ι, ‖(Z' * W ι).trace‖ ^ 2 ≤
        2 * ‖(Z' * V ι).trace‖ ^ 2 + 2 * ‖(Z' * orbDiag (h ι)).trace‖ ^ 2 := by
      intro ι
      rw [hW, Matrix.mul_sub, Matrix.trace_sub]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (Z' * V ι).trace (Z' * orbDiag (h ι)).trace) 2
      refine h1.trans ?_
      exact add_sq_le.trans_eq (by ring)
    refine (Finset.sum_le_sum fun ι _ => this ι).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hVtr]
    linarith [hdiagtr Z']
  have hdiagQ : ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∑ x, hsNorm (block Z' x x) ^ 2 ≤ 2 * covForm S Z' := by
    intro Z'
    unfold covForm
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : S x x * hsNorm (block Z' x x) ^ 2 ≤ ∑ y, S x y * hsNorm (block Z' y x) ^ 2 :=
      Finset.single_le_sum (f := fun y => S x y * hsNorm (block Z' y x) ^ 2)
        (fun y _ => mul_nonneg (hS0 _ _) (sq_nonneg _)) (Finset.mem_univ x)
    rw [← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_right (hSd x) (sq_nonneg (hsNorm (block Z' x x)))
    linarith
  have htrblock : ∀ A : Matrix (Fin M) (Fin M) ℂ, ‖A.trace‖ ^ 2 ≤ M * hsNorm A ^ 2 := by
    intro A
    have h1 : ‖A.trace‖ ^ 2 ≤ (M : ℝ) * ∑ a, ‖A a a‖ ^ 2 := by
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun a => A a a) 2
      refine h0.trans (le_of_le_of_eq (b := (∑ _a : Fin M, (1 : ℝ) ^ 2) * ∑ a, ‖A a a‖ ^ 2) ?_ (by simp))
      simpa only [one_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M => (1 : ℝ)) (fun a => ‖A a a‖)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [sq_hsNorm]
    exact Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (f := fun b => ‖A a b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  refine ⟨fun Z hZ => ?_, fun u w => ?_, fun Z' => ?_⟩
  · have hfin : ∀ g : CubeDirection Λ M → Λ → ℂ,
        (∀ β : Λ → ℂ, ∑ ι, ‖∑ x, conj (g ι x) * β x‖ ^ 2 ≤ K ^ 2 / M * ∑ x, ‖β x‖ ^ 2) →
        ∑ ι, (V ι - orbDiag (g ι)) * Z * (V ι - orbDiag (g ι))ᴴ ≤
          (C : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) := by
      intro g hg
      refine (Finset.sum_le_sum fun ι _ => two_square (V ι) (orbDiag (g ι)) Z hZ).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hVZV]
      have h1 := sum_orbDiag_conj_le S hS0 hSd hM g K hg Z hZ
      have h2 : (2 : ℂ) • ∑ ι, orbDiag (g ι) * Z * (orbDiag (M := M) (g ι))ᴴ ≤
          (2 : ℂ) • ((((2 * K ^ 2 : ℝ)) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z)) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.1 h1).smul zero_le_two
      refine (add_le_add le_rfl h2).trans ?_
      rw [smul_smul, ← add_smul]
      refine le_of_eq_of_le ?_ (smul_le_smul_real (hD Z hZ) h2C)
      congr 1
      push_cast
      ring
    constructor
    · simp only [hW]
      exact hfin h hconj
    · have e : ∀ ι, (W ι)ᴴ * Z * W ι = (V ι - orbDiag (fun x => conj (h ι x))) * Z *
          (V ι - orbDiag (fun x => conj (h ι x)))ᴴ := by
        intro ι
        rw [← hstar, Matrix.conjTranspose_conjTranspose]
      simp only [e]
      exact hfin _ hplain
  · set Z' := Matrix.vecMulVec u w with hZ'
    have hr : ∀ x, ‖(block Z' x x).trace‖ ^ 2 ≤ hsNorm (block Z' x x) ^ 2 := by
      intro x
      have e1 : (block Z' x x).trace = ∑ a : Fin M, u (x, a) * w (x, a) := rfl
      have e2 : hsNorm (block Z' x x) ^ 2 =
          (∑ a : Fin M, ‖u (x, a)‖ ^ 2) * ∑ a : Fin M, ‖w (x, a)‖ ^ 2 := by
        rw [sq_hsNorm, Finset.sum_mul_sum]
        simp only [block, hZ', Matrix.vecMulVec_apply, norm_mul, mul_pow]
      rw [e1, e2]
      have h0 : ‖∑ a : Fin M, u (x, a) * w (x, a)‖ ≤ ∑ a : Fin M, ‖u (x, a)‖ * ‖w (x, a)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    refine (htr Z').trans ?_
    have h1 := (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hr x).trans (hdiagQ Z')
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K ^ 2 / M by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2C (mul_nonneg hMi0 (hQ0 Z'))
    have e : K ^ 2 / M * (2 * covForm S Z') = 2 * K ^ 2 * ((M : ℝ)⁻¹ * covForm S Z') := by ring
    linarith
  · refine (htr Z').trans ?_
    have h1 : ∑ x, ‖(block Z' x x).trace‖ ^ 2 ≤ M * (2 * covForm S Z') := by
      refine (Finset.sum_le_sum fun x _ => htrblock _).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hdiagQ Z') (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K ^ 2 / M by positivity)
    have e : K ^ 2 / M * (M * (2 * covForm S Z')) = 2 * K ^ 2 * covForm S Z' := by field_simp
    have h3 := mul_le_mul_of_nonneg_right h2C (hQ0 Z')
    have h4 := mul_le_of_le_one_left (hQ0 Z') hMi
    linarith
/-! ### `j ≠ 0` -/

lemma bounds_ne (S : Matrix Λ Λ ℝ) (hS0 : ∀ x y, 0 ≤ S x y) (hM : 1 ≤ M) (C : ℝ) (h1C : 1 ≤ C)
    (hsumS : ∑ b : Root Λ, rootMatrix S b = S)
    (hcovb : ∀ (b : Root Λ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      ∑ ι : CubeDirection Λ M with ι.root = b, direction S ι * Z * direction S ι =
          orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces Z) ∧
        ∑ ι : CubeDirection Λ M with ι.root = b, ‖(Z * direction S ι).trace‖ ^ 2 =
          (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, rootMatrix S b x y * hsNorm (block Z y x) ^ 2)
    (j : Fin 3 → ℕ) (hj : j ≠ 0) (h : CubeDirection Λ M → Λ → ℂ)
    (W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hWdef : ∀ ι, W ι = orbDisplace j (direction S ι - orbDiag (h ι))) :
    Bounds S C W := by
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := direction S with hV
  have hMi : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  have hMi0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have hQ0 := covForm_nonneg (M := M) hS0
  have hroot0 : ∀ (b : Root Λ) x y, 0 ≤ rootMatrix S b x y ∧ rootMatrix S b x y ≤ S x y := by
    intro b x y
    rcases b with z | b <;> simp only [rootMatrix] <;> split_ifs <;> simp [hS0 x y]
  have hfib : ∀ {β : Type} [AddCommMonoid β] (F : CubeDirection Λ M → β),
      ∑ ι, F ι = ∑ b : Root Λ, ∑ ι with ι.root = b, F ι :=
    fun F => (Finset.sum_fiberwise _ _ _).symm
  have hdiagsum : ∀ t : Λ → ℂ, ∑ b : Root Λ, orbDiag (M := M) (cplx (rootMatrix S b) *ᵥ t) =
      orbDiag (cplx S *ᵥ t) := by
    intro t
    have e : ∑ b : Root Λ, cplx (rootMatrix S b) = cplx S := by
      ext x y
      have := congrFun (congrFun hsumS x) y
      rw [Matrix.sum_apply] at this
      simp only [Matrix.sum_apply, cplx, Matrix.map_apply, ← Complex.ofReal_sum, this]
    rw [← e, Matrix.sum_mulVec]
    ext p q
    rw [Matrix.sum_apply]
    by_cases hpq : p = q
    · subst hpq
      simp [orbDiag]
    · simp [orbDiag, hpq]
  have hVZV : ∀ Z, ∑ ι, V ι * Z * (V ι)ᴴ = orbDiag (cplx S *ᵥ siteTraces Z) := by
    intro Z
    rw [hfib, ← hdiagsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hV, (QD.Lib.Direction.isHermitian_direction S _).eq]
    exact (hcovb b Z).1
  have hrootQ : ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∑ b : Root Λ, (∑ x : Λ, ∑ y : Λ, rootMatrix S b x y * hsNorm (block Z' y x) ^ 2) =
      covForm S Z' := by
    intro Z'
    unfold covForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := congrFun (congrFun hsumS x) y
    rw [Matrix.sum_apply] at this
    rw [← Finset.sum_mul, this]
  have hW : ∀ b : Root Λ, ∀ ι : CubeDirection Λ M, ι.root = b →
      W ι = rootWeight j b • (orbDiag (rootSign j b) * V ι) := by
    intro b ι hι
    have e : W ι = orbDisplace j (V ι) - orbDisplace j (orbDiag (h ι)) := by
      rw [hWdef]
      ext p q
      simp [orbDisplace, mul_sub]
    rw [e, orbDisplace_orbDiag j hj, sub_zero, hV, orbDisplace_direction S ι j hj, hι]
  unfold Bounds
  have hw : ∀ b : Root Λ, ‖rootWeight j b‖ ^ 2 ≤ 1 := fun b =>
    pow_le_one₀ (norm_nonneg _) (norm_rootWeight_le j b)
  have hsign : ∀ (b : Root Λ) x, conj (rootSign j b x) * rootSign j b x = 1 := by
    intro b x
    rw [Complex.conj_mul', norm_rootSign]
    simp
  have htr : ∀ Z', ∑ ι, ‖(Z' * W ι).trace‖ ^ 2 ≤ (M : ℝ)⁻¹ * covForm S Z' := by
    intro Z'
    rw [hfib, ← hrootQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have e : ∀ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
        ‖(Z' * W ι).trace‖ ^ 2 =
          ‖rootWeight j b‖ ^ 2 * ‖((Z' * orbDiag (rootSign j b)) * V ι).trace‖ ^ 2 := by
      intro ι hι
      rw [hW b ι (Finset.mem_filter.1 hι).2, Matrix.mul_smul, Matrix.trace_smul, norm_smul, mul_pow,
        Matrix.mul_assoc]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, (hcovb b _).2]
    refine (mul_le_of_le_one_left ?_ (hw b)).trans_eq ?_
    · exact mul_nonneg hMi0 (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hroot0 b x y).1 (sq_nonneg _))
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [sq_hsNorm, sq_hsNorm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      simp [block, orbDiag, Matrix.mul_diagonal, norm_rootSign]
  refine ⟨fun Z hZ => ?_, fun u w => ?_, fun Z' => ?_⟩
  · have ht : ∀ x, 0 ≤ siteTraces Z x := by
      intro x
      refine mul_nonneg ?_ (Finset.sum_nonneg fun a _ => hZ.diag_nonneg)
      exact inv_nonneg.2 (Nat.cast_nonneg _)
    have hDb : ∀ b : Root Λ, (orbDiag (M := M) (cplx (rootMatrix S b) *ᵥ siteTraces Z)).PosSemidef := by
      intro b
      refine orbDiag_posSemidef fun x => Finset.sum_nonneg fun y _ => mul_nonneg ?_ (ht y)
      exact Complex.zero_le_real.2 (hroot0 b x y).1
    have hbound : ∀ F : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        (∀ b : Root Λ, ∑ ι with ι.root = b, F ι =
          ((‖rootWeight j b‖ ^ 2 : ℝ) : ℂ) • orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces Z)) →
        ∑ ι, F ι ≤ (C : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) := by
      intro F hF
      rw [hfib, ← hdiagsum, Finset.smul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [hF b]
      exact smul_le_smul_real (hDb b) ((hw b).trans h1C)
    have hc : ∀ b : Root Λ, rootWeight j b * star (rootWeight j b) =
        ((‖rootWeight j b‖ ^ 2 : ℝ) : ℂ) := by
      intro b
      rw [RCLike.star_def, Complex.mul_conj']
      push_cast
      rfl
    have hVh : ∀ ι, (V ι)ᴴ = V ι := fun ι => (QD.Lib.Direction.isHermitian_direction S ι).eq
    constructor
    · refine hbound _ fun b => ?_
      set E := orbDiag (M := M) (rootSign j b) with hE
      have e : ∀ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
          W ι * Z * (W ι)ᴴ = ((‖rootWeight j b‖ ^ 2 : ℝ) : ℂ) • (E * (V ι * Z * V ι) * Eᴴ) := by
        intro ι hι
        rw [hW b ι (Finset.mem_filter.1 hι).2, ← hE, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hVh,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl e, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, (hcovb b Z).1]
      congr 1
      rw [hE, orbDiag, orbDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext p
      rw [mul_comm (rootSign j b p.1), mul_assoc, Pi.star_apply, RCLike.star_def, mul_comm (rootSign j b p.1),
        hsign, mul_one]
    · refine hbound _ fun b => ?_
      set E := orbDiag (M := M) (rootSign j b) with hE
      have htrE : siteTraces (Eᴴ * Z * E) = siteTraces Z := by
        funext x
        unfold siteTraces siteTrace
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hE, orbDiag, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Pi.star_apply, RCLike.star_def, mul_right_comm, hsign, one_mul]
      have e : ∀ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
          (W ι)ᴴ * Z * W ι = ((‖rootWeight j b‖ ^ 2 : ℝ) : ℂ) • (V ι * (Eᴴ * Z * E) * V ι) := by
        intro ι hι
        rw [hW b ι (Finset.mem_filter.1 hι).2, ← hE, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hVh,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star _), hc]
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl e, ← Finset.smul_sum, (hcovb b _).1, htrE]
  · refine (htr _).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hMi0 (hQ0 _)) h1C
  · refine (htr _).trans ?_
    exact (mul_le_of_le_one_left (hQ0 _) hMi).trans (le_mul_of_one_le_left (hQ0 _) h1C)
/-! ### Normalization and restriction -/

lemma Bounds.scaled {S : Matrix Λ Λ ℝ} {C : ℝ} {W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hB : Bounds S C W) (g : ℝ) (D : Finset (CubeDirection Λ M))
    (V' : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hV' : ∀ ι, V' ι = (g : ℂ) • W ι) :
    (∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C * g ^ 2 : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι ∈ D, V' ι * Z * (V' ι)ᴴ).PosSemidef ∧
      (((C * g ^ 2 : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) - ∑ ι ∈ D, (V' ι)ᴴ * Z * V' ι).PosSemidef) ∧
    (∀ u w : Λ × Fin M → ℂ, ∑ ι ∈ D, ‖(Matrix.vecMulVec u w * V' ι).trace‖ ^ 2 ≤
      C * g ^ 2 * (M : ℝ)⁻¹ * covForm S (Matrix.vecMulVec u w)) ∧
    ∀ Z', ∑ ι ∈ D, ‖(Z' * V' ι).trace‖ ^ 2 ≤ C * g ^ 2 * covForm S Z' := by
  obtain ⟨hpos, hrank, hall⟩ := hB
  have hsq : ∀ (A : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      ∑ ι ∈ D, ‖(A ι * V' ι).trace‖ ^ 2 = g ^ 2 * ∑ ι ∈ D, ‖(A ι * W ι).trace‖ ^ 2 := by
    intro A
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hV', Matrix.mul_smul, Matrix.trace_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htrb : ∀ (Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (B : ℝ),
      ∑ ι, ‖(Z' * W ι).trace‖ ^ 2 ≤ B → ∑ ι ∈ D, ‖(Z' * V' ι).trace‖ ^ 2 ≤ g ^ 2 * B := by
    intro Z' B hB
    rw [hsq (fun _ => Z')]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hB) (sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  refine ⟨fun Z hZ => ?_, fun u w => ?_, fun Z' => ?_⟩
  · have hmat : ∀ A : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        ∑ ι, A ι * Z * (A ι)ᴴ ≤ (C : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) →
        (((C * g ^ 2 : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
          ∑ ι ∈ D, ((g : ℂ) • A ι) * Z * ((g : ℂ) • A ι)ᴴ).PosSemidef := by
      intro A hA
      have e : ∑ ι ∈ D, ((g : ℂ) • A ι) * Z * ((g : ℂ) • A ι)ᴴ =
          ((g ^ 2 : ℝ) : ℂ) • ∑ ι ∈ D, A ι * Z * (A ι)ᴴ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ι _ => ?_
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          RCLike.star_def, Complex.conj_ofReal, sq, Complex.ofReal_mul]
      have h1 : ∑ ι ∈ D, A ι * Z * (A ι)ᴴ ≤ (C : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun ι _ _ => conj_nonneg (A ι) hZ).trans hA
      have h2 := (Matrix.le_iff.1 h1).smul (Complex.zero_le_real.2 (sq_nonneg g))
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_comm] at h2
      rwa [e]
    constructor
    · simp only [hV']
      exact hmat W (hpos Z hZ).1
    · have e : ∀ ι, (V' ι)ᴴ * Z * V' ι = ((g : ℂ) • (W ι)ᴴ) * Z * ((g : ℂ) • (W ι)ᴴ)ᴴ := by
        intro ι
        rw [hV', Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_smul,
          RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_conjTranspose]
      simp only [e]
      refine hmat (fun ι => (W ι)ᴴ) ?_
      simp only [Matrix.conjTranspose_conjTranspose]
      exact (hpos Z hZ).2
  · refine (htrb _ _ (hrank u w)).trans_eq ?_
    ring
  · refine (htrb _ _ (hall Z')).trans_eq ?_
    ring
/-! ### The proof -/

theorem proof : QD.M2CovarianceClaim.Stmt → QD.M2GapClaim.Stmt → QD.SPsdClaim.Stmt →
    QD.MscEquationClaim.Stmt → QD.M2Bracket.Stmt := by
  intro hcov _ hpsd _ C₀ hC₀
  set K : ℝ := 7 * C₀ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set C : ℝ := 4 + 4 * K ^ 2 + K with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro cstar hcs hcs' n Λ hn hcube c hc hdeg M hM s G hs0 hs1 S hunit hgap
  obtain ⟨hcovb, hsumS, horth, hhs⟩ := hcov cstar hcs hcs' n Λ hcube c hc hdeg M hM
  obtain ⟨hSd, hS0, -, -⟩ := hpsd cstar hcs hcs' c hc hdeg Λ
  change ∀ x : Λ, 1 / 2 ≤ S x x at hSd
  change ∀ x y : Λ, 0 ≤ S x y at hS0
  change ∑ b : Root Λ, rootMatrix S b = S at hsumS
  have hSnorm : ‖cplx S‖ ≤ 1 := by
    obtain ⟨_, _, _, h, _⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (cf := c)
      (fun x j => hcs.le.trans (hc x j)) hdeg
    exact h
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set τ : ℝ := 1 - s with hτ
  have hτ0 : 0 ≤ τ := by linarith
  set V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := direction S with hV
  set h : CubeDirection Λ M → Λ → ℂ := fun ι => (τ : ℂ) • (cplx S *ᵥ traceCoeff S s G (V ι)) with hh
  have hmod : ∀ ι, modDirection S s G (V ι) = V ι - orbDiag (h ι) := by
    intro ι
    unfold modDirection orbDiag
    rw [← Matrix.diagonal_smul]
    rfl
  have hmap : ∀ u : CubeDirection Λ M → ℂ,
      ∑ x, ‖∑ ι, u ι * h ι x‖ ^ 2 ≤ K ^ 2 / M * ∑ ι, ‖u ι‖ ^ 2 :=
    map_bound S s C₀ G hC₀ hτ0 hSnorm horth hhs hgap h rfl
  have hdual := dual_bound h (K ^ 2 / M) (by positivity) hmap
  have hfib : ∀ {β : Type} [AddCommMonoid β] (F : CubeDirection Λ M → β),
      ∑ ι, F ι = ∑ b : Root Λ, ∑ ι with ι.root = b, F ι :=
    fun F => (Finset.sum_fiberwise _ _ _).symm
  have hdiagsum : ∀ t : Λ → ℂ, ∑ b : Root Λ, orbDiag (M := M) (cplx (rootMatrix S b) *ᵥ t) =
      orbDiag (cplx S *ᵥ t) := by
    intro t
    have e : ∑ b : Root Λ, cplx (rootMatrix S b) = cplx S := by
      ext x y
      have := congrFun (congrFun hsumS x) y
      rw [Matrix.sum_apply] at this
      simp only [Matrix.sum_apply, cplx, Matrix.map_apply, ← Complex.ofReal_sum, this]
    rw [← e, Matrix.sum_mulVec]
    ext p q
    rw [Matrix.sum_apply]
    by_cases hpq : p = q
    · subst hpq
      simp [orbDiag]
    · simp [orbDiag, hpq]
  have hVZV : ∀ Z, ∑ ι, V ι * Z * (V ι)ᴴ = orbDiag (cplx S *ᵥ siteTraces Z) := by
    intro Z
    rw [hfib, ← hdiagsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hV, (QD.Lib.Direction.isHermitian_direction S _).eq]
    exact (hcovb b Z).1
  have hrootQ : ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ∑ b : Root Λ, (∑ x : Λ, ∑ y : Λ, rootMatrix S b x y * hsNorm (block Z' y x) ^ 2) = covForm S Z' := by
    intro Z'
    unfold covForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := congrFun (congrFun hsumS x) y
    rw [Matrix.sum_apply] at this
    rw [← Finset.sum_mul, this]
  have hVtr : ∀ Z', ∑ ι, ‖(Z' * V ι).trace‖ ^ 2 = (M : ℝ)⁻¹ * covForm S Z' := by
    intro Z'
    rw [hfib, ← hrootQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (hcovb b Z').2.1
  have key : ∀ j : Fin 3 → ℕ, Bounds S C (fun ι => orbDisplace j (modDirection S s G (V ι))) := by
    intro j
    have h1C : 1 ≤ C := by have := sq_nonneg K; linarith
    have h2C : 2 + 4 * K ^ 2 ≤ C := by linarith
    by_cases hj : j = 0
    · refine bounds_zero S hS0 hSd hM V (fun ι => (QD.Lib.Direction.isHermitian_direction S ι).eq) h K C h2C hdual hVZV hVtr _
        fun ι => ?_
      rw [hj, orbDisplace_zero, hmod]
    · exact bounds_ne S hS0 hM C h1C hsumS (fun b Z => ⟨(hcovb b Z).1, (hcovb b Z).2.1⟩) j hj h _
        fun ι => by rw [hmod]
  refine ⟨?_, ?_, ?_⟩
  -- (6.18)
  · intro γ _ j D V'
    set g : ℝ := (γ (multiIndexAbs j))⁻¹ with hg
    have hg2 : (γ (multiIndexAbs j) ^ 2)⁻¹ = g ^ 2 := by rw [hg, inv_pow]
    rw [hg2]
    refine (key j).scaled g D V' fun ι => ?_
    simp only [V', hg, Complex.ofReal_inv]
    rfl
  -- `‖V'_ι‖`
  · intro ι
    have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
    constructor
    · have e : matOpNorm (modDirection S s G (V ι)) = ‖modDirection S s G (V ι)‖ := by
        rw [Matrix.cstar_norm_def]; rfl
      have hV1 : ‖V ι‖ ≤ 1 / √M := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [div_pow, one_pow, Real.sq_sqrt hM0.le, one_div]
        refine (norm_sq_le_sum _).trans ?_
        rw [← sq_hsNorm]
        exact hhs ι
      have hh1 : ∀ x, ‖h ι x‖ ≤ K / √M := by
        intro x
        classical
        have h1 := hmap (Pi.single ι 1)
        have e1 : ∀ y, ∑ κ, (Pi.single ι (1 : ℂ) : CubeDirection Λ M → ℂ) κ * h κ y = h ι y := by
          intro y
          rw [Fintype.sum_eq_single ι fun κ hκ => by rw [Pi.single_eq_of_ne hκ, zero_mul], Pi.single_eq_same,
            one_mul]
        have e2 : ∑ κ, ‖(Pi.single ι (1 : ℂ) : CubeDirection Λ M → ℂ) κ‖ ^ 2 = 1 := by
          rw [Fintype.sum_eq_single ι fun κ hκ => by
            rw [Pi.single_eq_of_ne hκ, norm_zero, zero_pow two_ne_zero], Pi.single_eq_same, norm_one, one_pow]
        simp only [e1, e2, mul_one] at h1
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [div_pow, Real.sq_sqrt hM0.le]
        exact (Finset.single_le_sum (f := fun y => ‖h ι y‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ x)).trans h1
      have hd : ‖orbDiag (M := M) (h ι)‖ ≤ K / √M := by
        rw [orbDiag, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => hh1 p.1
      rw [e, hmod]
      refine (norm_sub_le _ _).trans ((add_le_add hV1 hd).trans ?_)
      rw [← add_div]
      gcongr
      have := sq_nonneg K
      linarith
    · have h1 : C / √M ≤ C := div_le_self hC0.le (Real.one_le_sqrt.2 (by exact_mod_cast hM))
      have h2 : C ≤ (2 : ℝ) ^ C := by
        have h5 : 1 ≤ C := by have := sq_nonneg K; linarith
        have h3 := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) h5
        rw [mul_one, one_add_one_eq_two] at h3
        linarith
      refine h1.trans (h2.trans (Real.rpow_le_rpow zero_le_two ?_ hC0.le))
      exact_mod_cast (show 2 ≤ n + M by omega)
  -- (6.20)
  · intro Z'
    have e : ∀ ι : CubeDirection Λ M,
        ((τ : ℝ) : ℂ) • orbDiag (M := M) (cplx S *ᵥ traceCoeff S s G (V ι)) = orbDiag (h ι) := by
      intro ι
      unfold orbDiag
      rw [← Matrix.diagonal_smul]
      rfl
    simp only [e]
    refine (sum_trace_orbDiag_le h _ hdual Z').trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith

end QD.M2Bracket
