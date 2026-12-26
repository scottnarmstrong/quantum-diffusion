module

public import QD.Proofs.RowsEvolution.Squares
public import QD.Lib.TraceCalculus
public import QD.Defs.M3.Columns
public import QD.Lib.ColumnWeight

/-!
# The trace coefficients `f_ι` (Step 2 of Lemma 18.5)

* `traceCoeff_eq`: `f_ι = -⟨G V'_ι G⟩` when `1 - τ X⁺⁺ S` is invertible ("`ξ_ι(x) = -M⁻¹ Tr(P_x G V'_ι G P_x)`", Step 1).
* `sum_norm_traceCoeff_sq_le`: averaging over an orthonormal basis at the site and the rank-one estimate (6.18) for the
  vectors `G e`, `G^* e`, whose squared site norms have Euclidean norm at most `B` (the fourth-power tests),
  `∑_ι |f_ι(y)|² ≤ K B²`.
* `sum_norm_walk_sq_le`: Jensen's inequality for the walk.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma siteTraces_sub (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : siteTraces (A - B) = siteTraces A - siteTraces B := by
  funext y
  simp only [siteTraces, siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub, Pi.sub_apply]

lemma siteTraces_smul (c : ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : siteTraces (c • A) = c • siteTraces A := by
  funext y
  simp only [siteTraces, siteTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.smul_apply]
  ring

/-- **`f_ι = -⟨G V'_ι G⟩`** (Step 1). -/
lemma traceCoeff_eq (S : Matrix Λ Λ ℝ) (s : ℝ) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hu : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S))) :
    traceCoeff S s G V = -siteTraces (G * modDirection S s G V * G) := by
  set A := 1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S) with hA
  set t := siteTraces (G * V * G) with ht
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hu
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have e1 : siteTraces (G * modDirection S s G V * G) =
      t - ((1 - s : ℝ) : ℂ) • (twoRes G G *ᵥ (cplx S *ᵥ traceCoeff S s G V)) := by
    rw [modDirection, Matrix.mul_sub, Matrix.sub_mul, siteTraces_sub, Matrix.mul_smul, Matrix.smul_mul, siteTraces_smul,
      QD.Lib.TraceCalculus.siteTraces_orbDiag_sandwich]
  have e2 : traceCoeff S s G V = -(A⁻¹ *ᵥ t) := rfl
  set w := A⁻¹ *ᵥ t with hw
  have e3 : w = t + ((1 - s : ℝ) : ℂ) • (twoRes G G *ᵥ (cplx S *ᵥ w)) := by
    have h : A *ᵥ w = t := by rw [hw, Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
    rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h
    rw [← h]
    abel
  rw [e1, e2, Matrix.mulVec_neg, Matrix.mulVec_neg, smul_neg, sub_neg_eq_add, ← e3]

/-- The entry of a sandwich as the trace of a rank-one product. -/
lemma sandwich_apply_eq_trace (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p : Λ × Fin M) :
    (G * V * G) p p = (Matrix.vecMulVec (fun q => G q p) (fun q => G p q) * V).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- The Hilbert–Schmidt norm of a block of a rank-one matrix. -/
lemma hsNorm_block_vecMulVec_sq (u w : Λ × Fin M → ℂ) (x y : Λ) :
    hsNorm (block (Matrix.vecMulVec u w) y x) ^ 2 =
      (∑ b : Fin M, ‖u (y, b)‖ ^ 2) * ∑ c : Fin M, ‖w (x, c)‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [block, Matrix.vecMulVec_apply, mul_pow]

/-- Jensen's inequality for one row of the walk. -/
lemma walk_sq_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (v : Λ → ℝ) (x : Λ) :
    (∑ y, S x y * v y) ^ 2 ≤ ∑ y, S x y * v y ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => √(S x y)) (fun y => √(S x y) * v y)
  have e1 : ∑ y, √(S x y) * (√(S x y) * v y) = ∑ y, S x y * v y :=
    Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (hS x y)]
  have e2 : ∑ y, √(S x y) ^ 2 = 1 := by
    rw [← hrow x]
    exact Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hS x y)
  have e3 : ∑ y, (√(S x y) * v y) ^ 2 = ∑ y, S x y * v y ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hS x y)]
  rw [e1, e2, e3, one_mul] at this
  exact this

/-- A bilinear walk sum of two site functions. -/
lemma walk_bilinear_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (hsym : ∀ x y, S x y = S y x) (p q : Λ → ℝ) :
    ∑ x, ∑ y, S x y * (p y * q x) ≤ √(∑ x, p x ^ 2) * √(∑ x, q x ^ 2) := by
  have hcol : ∀ y, ∑ x, S x y = 1 := fun y => by simp_rw [hsym _ y]; exact hrow y
  have hsum : ∑ x, (∑ y, S x y * p y) ^ 2 ≤ ∑ x, p x ^ 2 := by
    calc ∑ x, (∑ y, S x y * p y) ^ 2 ≤ ∑ x, ∑ y, S x y * p y ^ 2 :=
          Finset.sum_le_sum fun x _ => walk_sq_le hS hrow p x
      _ = ∑ y, (∑ x, S x y) * p y ^ 2 := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = ∑ x, p x ^ 2 := by simp_rw [hcol, one_mul]
  calc ∑ x, ∑ y, S x y * (p y * q x) = ∑ x, (∑ y, S x y * p y) * q x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ √(∑ x, (∑ y, S x y * p y) ^ 2) * √(∑ x, q x ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ x, p x ^ 2) * √(∑ x, q x ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)

/-- **The trace coefficients** (Step 2): `∑_ι |f_ι(y)|² ≤ K B²` from the rank-one estimate with constant `K` and the
fourth-power bound `B` in both orientations. -/
lemma sum_norm_traceCoeff_sq_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (hsym : ∀ x y, S x y = S y x) (hM : 1 ≤ M) {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hu : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S))) {ι : Type*} [Fintype ι]
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {K B : ℝ} (hK : 0 ≤ K)
    (hrank : ∀ u w : Λ × Fin M → ℂ, ∑ i, ‖(Matrix.vecMulVec u w * modDirection S s G (V i)).trace‖ ^ 2 ≤
      K * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec u w) y x) ^ 2)
    (hB : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      √(∑ x, M3.columnWeight G' x₀ ψ x ^ 2) ≤ B) (y : Λ) :
    ∑ i, ‖traceCoeff S s G (V i) y‖ ^ 2 ≤ K * B ^ 2 := by
  -- the rank-one bound at each basis vector `e_a` of the site `y`
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB G (by simp) y (Pi.single ⟨0, hM⟩ 1)
    (QD.Lib.isUnitVec_single _))
  have ht : ∀ a : Fin M, ∑ i, ‖(G * modDirection S s G (V i) * G) (y, a) (y, a)‖ ^ 2 ≤ K * B ^ 2 := by
    intro a
    have he : M3.IsUnitVec (Pi.single a (1 : ℂ)) := QD.Lib.isUnitVec_single a
    set p : Λ → ℝ := fun x => ∑ b : Fin M, ‖G (x, b) (y, a)‖ ^ 2 with hp
    set q : Λ → ℝ := fun x => ∑ c : Fin M, ‖G (y, a) (x, c)‖ ^ 2 with hq
    have hpw : ∀ x, p x = M3.columnWeight G y (Pi.single a 1) x := by
      intro x
      simp [hp, M3.columnWeight, M3.euclidNormSq, block, Matrix.mulVec_single]
    have hqw : ∀ x, q x = M3.columnWeight Gᴴ y (Pi.single a 1) x := by
      intro x
      simp [hq, M3.columnWeight, M3.euclidNormSq, block, Matrix.mulVec_single, Matrix.conjTranspose_apply]
    have h1 := hrank (fun r => G r (y, a)) (fun r => G (y, a) r)
    simp only [hsNorm_block_vecMulVec_sq] at h1
    have h2 := walk_bilinear_le hS hrow hsym p q
    have hP : √(∑ x, p x ^ 2) ≤ B := by simp only [hpw]; exact hB G (by simp) y _ he
    have hQ : √(∑ x, q x ^ 2) ≤ B := by simp only [hqw]; exact hB Gᴴ (by simp) y _ he
    simp only [sandwich_apply_eq_trace]
    refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hK)
    rw [sq]
    exact mul_le_mul hP hQ (Real.sqrt_nonneg _) hB0
  -- `f_ι(y) = -M⁻¹ ∑_a t_a` and Cauchy–Schwarz over the basis
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hf : ∀ i, ‖traceCoeff S s G (V i) y‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ a : Fin M, ‖(G * modDirection S s G (V i) * G) (y, a) (y, a)‖ ^ 2 := by
    intro i
    rw [traceCoeff_eq S s G (V i) hu, Pi.neg_apply, norm_neg]
    simp only [siteTraces, siteTrace, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have hcs := (norm_sum_le Finset.univ fun a : Fin M => (G * modDirection S s G (V i) * G) (y, a) (y, a))
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M => (1 : ℝ))
      (fun a : Fin M => ‖(G * modDirection S s G (V i) * G) (y, a) (y, a)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    calc (M : ℝ)⁻¹ ^ 2 * ‖∑ a : Fin M, (G * modDirection S s G (V i) * G) (y, a) (y, a)‖ ^ 2
        ≤ (M : ℝ)⁻¹ ^ 2 * (M * ∑ a : Fin M, ‖(G * modDirection S s G (V i) * G) (y, a) (y, a)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans hcs2) (sq_nonneg _)
      _ = _ := by field_simp
  calc ∑ i, ‖traceCoeff S s G (V i) y‖ ^ 2
      ≤ ∑ i, (M : ℝ)⁻¹ * ∑ a : Fin M, ‖(G * modDirection S s G (V i) * G) (y, a) (y, a)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hf i
    _ = (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ i, ‖(G * modDirection S s G (V i) * G) (y, a) (y, a)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (M : ℝ)⁻¹ * ∑ _a : Fin M, K * B ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ht a) (inv_nonneg.2 hM0.le)
    _ = K * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **Jensen's inequality for the walk**: `∑_ι |(S f_ι)_x|² ≤ sup_y ∑_ι |f_ι(y)|²`. -/
lemma sum_norm_walk_sq_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) {ι : Type*}
    [Fintype ι] (f : ι → Λ → ℂ) {F : ℝ} (hF : ∀ y, ∑ i, ‖f i y‖ ^ 2 ≤ F) (x : Λ) :
    ∑ i, ‖(cplx S *ᵥ f i) x‖ ^ 2 ≤ F := by
  have h1 : ∀ i, ‖(cplx S *ᵥ f i) x‖ ^ 2 ≤ ∑ y, S x y * ‖f i y‖ ^ 2 := by
    intro i
    have h2 : ‖(cplx S *ᵥ f i) x‖ ≤ ∑ y, S x y * ‖f i y‖ := by
      simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS x y)]
    have h4 := walk_sq_le hS hrow (fun y => ‖f i y‖) x
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h4
  calc ∑ i, ‖(cplx S *ᵥ f i) x‖ ^ 2 ≤ ∑ i, ∑ y, S x y * ‖f i y‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ y, S x y * ∑ i, ‖f i y‖ ^ 2 := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ y, S x y * F := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hF y) (hS x y)
    _ = F := by rw [← Finset.sum_mul, hrow, one_mul]

end QD.RowsEvolution
