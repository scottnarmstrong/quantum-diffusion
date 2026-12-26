module

public import QD.Defs.M2.Displacement
public import QD.Lib.MatrixNorms
public import QD.Lib.Walk
public import QD.Lib.NormSq

/-!
# Operator norms of orbital matrices through their blocks

A bilinear-form criterion, a weighted Schur test for block matrices, the bound for a sum of products with two diagonal
factors, and bounds for blocks and columns.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M3Drift

open QD.Lib.NormSq

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The operator norm is bounded by a bound for the bilinear form. -/
lemma norm_le_of_bilin {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (B : ℝ) (hB : 0 ≤ B)
    (H : ∀ u v : n → ℂ, ‖∑ p, ∑ q, conj (u p) * A p q * v q‖ ≤ B * √(∑ p, ‖u p‖ ^ 2) * √(∑ q, ‖v q‖ ^ 2)) :
    ‖A‖ ≤ B := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  set w : n → ℂ := A *ᵥ v.ofLp with hw
  have e : (Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp = w := Matrix.ofLp_toEuclideanCLM _ _
  rw [e]
  have h1 : ∑ p, ∑ q, conj (w p) * A p q * v.ofLp q = ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.conj_mul', hw, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 := H w v.ofLp
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  set N := ∑ p, ‖w p‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
    rw [Real.mul_self_sqrt hN0]
    exact h2.trans_eq (by ring)

/-- The Euclidean norm of the fibre of a vector at a site. -/
noncomputable def fibre (u : σ × Fin M → ℂ) (x : σ) : ℝ :=
  √(∑ a, ‖u (x, a)‖ ^ 2)

omit [Fintype σ] [DecidableEq σ] in
lemma fibre_sq (u : σ × Fin M → ℂ) (x : σ) : fibre u x ^ 2 = ∑ a, ‖u (x, a)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq σ] in
lemma sum_fibre_sq (u : σ × Fin M → ℂ) : ∑ x, fibre u x ^ 2 = ∑ p, ‖u p‖ ^ 2 := by
  simp only [fibre_sq, Fintype.sum_prod_type]

/-- The bilinear form of one block. -/
lemma norm_bilin_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (u v : n → ℂ) :
    ‖∑ a, ∑ b, conj (u a) * A a b * v b‖ ≤ ‖A‖ * √(∑ a, ‖u a‖ ^ 2) * √(∑ b, ‖v b‖ ^ 2) := by
  have e : ∑ a, ∑ b, conj (u a) * A a b * v b = ∑ a, conj (u a) * (A *ᵥ v) a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h1 : √(∑ a, ‖(A *ᵥ v) a‖ ^ 2) ≤ ‖A‖ * √(∑ b, ‖v b‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A v)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq ?_
  ring

/-- Weighted Schur test: a block matrix `∑_z w_{xz} P_{xyz} Q_{zy}` with symmetric substochastic weights. -/
lemma norm_le_schur (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (w : σ → σ → ℝ) (hw : ∀ x z, 0 ≤ w x z)
    (hrow : ∀ x, ∑ z, w x z ≤ 1) (hcol : ∀ z, ∑ x, w x z ≤ 1) (P : σ → σ → σ → Matrix (Fin M) (Fin M) ℂ)
    (Q : σ → σ → Matrix (Fin M) (Fin M) ℂ)
    (hZ : ∀ x y a b, Z (x, a) (y, b) = ∑ z, (w x z : ℂ) * (P x y z * Q z y) a b)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hP : ∀ x z, w x z ≠ 0 → ∑ y, ‖P x y z‖ ^ 2 ≤ α)
    (hQ : ∀ y, ∑ z, ‖Q z y‖ ^ 2 ≤ β) : ‖Z‖ ≤ √α * √β := by
  refine norm_le_of_bilin Z _ (by positivity) fun u v => ?_
  set F : σ × σ × σ → ℝ := fun t => √(w t.1 t.2.2) * (fibre u t.1 * ‖P t.1 t.2.1 t.2.2‖) with hF
  set G : σ × σ × σ → ℝ := fun t => √(w t.1 t.2.2) * (‖Q t.2.2 t.2.1‖ * fibre v t.2.1) with hG
  have e : ∑ p, ∑ q, conj (u p) * Z p q * v q =
      ∑ x, ∑ y, ∑ z, (w x z : ℂ) * ∑ a, ∑ b, conj (u (x, a)) * (P x y z * Q z y) a b * v (y, b) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hZ, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => by ring
  have h1 : ‖∑ p, ∑ q, conj (u p) * Z p q * v q‖ ≤ ∑ t, F t * G t := by
    rw [e]
    simp only [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    have h2 := norm_bilin_le (P x y z * Q z y) (fun a => u (x, a)) (fun b => v (y, b))
    have h3 : ‖∑ a, ∑ b, conj (u (x, a)) * (P x y z * Q z y) a b * v (y, b)‖ ≤
        ‖P x y z‖ * ‖Q z y‖ * fibre u x * fibre v y :=
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x z)]
    refine (mul_le_mul_of_nonneg_left h3 (hw x z)).trans_eq ?_
    simp only [hF, hG]
    conv_lhs => rw [← Real.mul_self_sqrt (hw x z)]
    ring
  have hFs : ∑ t, F t ^ 2 ≤ α * ∑ p, ‖u p‖ ^ 2 := by
    rw [← sum_fibre_sq, Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ z, ∑ y, F (x, y, z) ^ 2 ≤ w x z * (α * fibre u x ^ 2) := by
      intro z
      have h3 : ∑ y, F (x, y, z) ^ 2 = w x z * ((∑ y, ‖P x y z‖ ^ 2) * fibre u x ^ 2) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hF, mul_pow, Real.sq_sqrt (hw x z)]
        ring
      rw [h3]
      rcases eq_or_ne (w x z) 0 with h0 | h0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hP x z h0) (sq_nonneg _)) (hw x z)
    refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (mul_nonneg hα (sq_nonneg _)) (hrow x)
  have hGs : ∑ t, G t ^ 2 ≤ β * ∑ q, ‖v q‖ ^ 2 := by
    rw [← sum_fibre_sq, Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ z, ∑ x, G (x, y, z) ^ 2 ≤ ‖Q z y‖ ^ 2 * fibre v y ^ 2 := by
      intro z
      have h3 : ∑ x, G (x, y, z) ^ 2 = (∑ x, w x z) * (‖Q z y‖ ^ 2 * fibre v y ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hG, mul_pow, Real.sq_sqrt (hw x z)]
      rw [h3]
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hcol z)
    refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hQ y) (sq_nonneg _)
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  refine (mul_le_mul (Real.sqrt_le_sqrt hFs) (Real.sqrt_le_sqrt hGs) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul hα, Real.sqrt_mul hβ]
  ring

/-- `‖∑_ι D_ι B D_ι‖ ≤ ‖B‖ sup_p ∑_ι |d_ι(p)|²` for diagonal matrices `D_ι`. -/
lemma norm_sum_diagonal_le {ι n : Type*} [Fintype n] [DecidableEq n] (I : Finset ι) (d : ι → n → ℂ)
    (B : Matrix n n ℂ) (s : ℝ) (hs : 0 ≤ s) (hd : ∀ p, ∑ i ∈ I, ‖d i p‖ ^ 2 ≤ s) :
    ‖∑ i ∈ I, Matrix.diagonal (d i) * B * Matrix.diagonal (d i)‖ ≤ ‖B‖ * s := by
  refine norm_le_of_bilin _ _ (mul_nonneg (norm_nonneg _) hs) fun u v => ?_
  have e : ∑ p, ∑ q, conj (u p) * (∑ i ∈ I, Matrix.diagonal (d i) * B * Matrix.diagonal (d i)) p q * v q =
      ∑ i ∈ I, ∑ p, ∑ q, conj (conj (d i p) * u p) * B p q * (d i q * v q) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, map_mul, Complex.conj_conj]
    ring
  have key : ∀ (e : ι → n → ℂ) (w : n → ℂ), (∀ i p, ‖e i p‖ = ‖d i p‖) →
      ∑ i ∈ I, √(∑ p, ‖e i p * w p‖ ^ 2) ^ 2 ≤ s * ∑ p, ‖w p‖ ^ 2 := by
    intro e w he
    have h3 : ∀ i, √(∑ p, ‖e i p * w p‖ ^ 2) ^ 2 = ∑ p, ‖d i p‖ ^ 2 * ‖w p‖ ^ 2 := by
      intro i
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [norm_mul, he, mul_pow]
    simp only [h3]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hd p) (sq_nonneg _)
  have h1 := key (fun i p => conj (d i p)) u fun i p => RCLike.norm_conj _
  have h2 := key d v fun _ _ => rfl
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    norm_bilin_le B (fun p => conj (d i p) * u p) (fun q => d i q * v q)).trans ?_)
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul hs, Real.sqrt_mul hs, mul_mul_mul_comm, Real.mul_self_sqrt hs]

/-- The blocks of one column of sites: `∑_z ‖B_{zy}‖² ≤ M ‖B P_y‖²`. -/
lemma sum_block_sq_le (B : Matrix (σ × Fin M) (σ × Fin M) ℂ) (y : σ) :
    ∑ z, ‖block B z y‖ ^ 2 ≤ M * ‖B * siteProj M y‖ ^ 2 := by
  have h1 : ∀ z, ‖block B z y‖ ^ 2 ≤ ∑ b, ∑ a, ‖(B * siteProj M y) (z, a) (y, b)‖ ^ 2 := by
    intro z
    refine (QD.Lib.MatrixNorms.norm_sq_le_sum _).trans_eq ?_
    rw [Finset.sum_comm]
    simp [block, siteProj, Matrix.mul_diagonal]
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ b : Fin M, ∑ z, ∑ a, ‖(B * siteProj M y) (z, a) (y, b)‖ ^ 2 ≤ ‖B * siteProj M y‖ ^ 2 := by
    intro b
    have := sum_norm_sq_col_le (B * siteProj M y) (y, b)
    rwa [Fintype.sum_prod_type] at this
  refine (Finset.sum_le_sum fun b _ => h2 b).trans_eq ?_
  simp

/-- A block is bounded by the compressed matrix. -/
lemma norm_block_le (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖block Z x y‖ ≤ ‖siteProj M x * Z * siteProj M y‖ := by
  set W := siteProj M x * Z * siteProj M y with hW
  have hentry : ∀ a b, block Z x y a b = W (x, a) (y, b) := by
    intro a b
    simp [hW, block, siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine norm_le_of_bilin _ _ (norm_nonneg _) fun u v => ?_
  set U : σ × Fin M → ℂ := fun p => if p.1 = x then u p.2 else 0 with hU
  set V : σ × Fin M → ℂ := fun p => if p.1 = y then v p.2 else 0 with hV
  have restrict : ∀ {R : Type} [AddCommMonoid R] (t : σ) (f : σ × Fin M → R), (∀ p : σ × Fin M, p.1 ≠ t → f p = 0) →
      ∑ p, f p = ∑ a, f (t, a) := by
    intro R _ t f hf
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun a _ => hf (s, a) hs) (by simp)
  have e : ∑ a, ∑ b, conj (u a) * block Z x y a b * v b = ∑ p, ∑ q, conj (U p) * W p q * V q := by
    rw [restrict x _ fun p hp => by simp [hU, hp]]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [restrict y _ fun q hq => by simp [hV, hq]]
    exact Finset.sum_congr rfl fun b _ => by simp [hU, hV, hentry]
  have nU : ∑ p, ‖U p‖ ^ 2 = ∑ a, ‖u a‖ ^ 2 := by
    rw [restrict x (fun p => ‖U p‖ ^ 2) fun p hp => by simp [hU, hp]]
    simp [hU]
  have nV : ∑ p, ‖V p‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
    rw [restrict y (fun p => ‖V p‖ ^ 2) fun p hp => by simp [hV, hp]]
    simp [hV]
  rw [e, ← nU, ← nV]
  exact norm_bilin_le W U V

/-- A normalized site trace of `A U A` is bounded by the two one-sided norms of `A` and the norm of `U`. -/
lemma norm_siteTrace_le (hM : 0 < M) (A U : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) (a u : ℝ) (ha : 0 ≤ a)
    (hl : ‖siteProj M x * A‖ ≤ a) (hr : ‖A * siteProj M x‖ ≤ a) (hU : ‖U‖ ≤ u) :
    ‖siteTrace (A * U * A) x‖ ≤ a * u * a := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hU
  have h1 : ∀ i : Fin M, ‖(A * U * A) (x, i) (x, i)‖ ≤ a * u * a := by
    intro i
    have e : (A * U * A) (x, i) (x, i) = ((siteProj M x * A) * U * (A * siteProj M x)) (x, i) (x, i) := by
      have : (siteProj M x * A) * U * (A * siteProj M x) = siteProj M x * (A * U * A) * siteProj M x := by
        simp only [Matrix.mul_assoc]
      rw [this]
      simp [siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [e]
    refine (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans ?_
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ hr (norm_nonneg _) (mul_nonneg ha hu))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hl hU (norm_nonneg _) ha)
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [siteTrace, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h1 i))
    (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM']

end QD.M3Drift
