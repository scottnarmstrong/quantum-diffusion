module

public import QD.Statements.M3.M3Trace
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Ward
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Lib.Walk
public import QD.Lib.MatrixNorms

/-!
# Proof of `QD.M3Trace.Stmt` (Lemma 7.3) 

The bare coefficients `⟨G V_ι G⟩` are bounded with the covariance identity and the fourth-power bounds of Lemma 7.2; the
bounds of `𝓘` (and of `S 𝓘`) then give the trace estimates. The block estimate is the rank-one bracket of Lemma 6.5.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M3Trace

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [DecidableEq σ] in
/-- A weighted pairing of two vectors with a matrix whose row and column sums are at most one. -/
lemma sum_weight_mul_le (A : σ → σ → ℝ) (hA : ∀ a b, 0 ≤ A a b) (hrow : ∀ a, ∑ b, A a b ≤ 1)
    (hcol : ∀ b, ∑ a, A a b ≤ 1) (u v : σ → ℝ) (K : ℝ) (hu : ∑ a, u a ^ 2 ≤ K) (hv : ∑ b, v b ^ 2 ≤ K) :
    ∑ a, ∑ b, A a b * (u a * v b) ≤ K := by
  have h1 : ∑ a, ∑ b, A a b * u a ^ 2 ≤ K := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) hu
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hrow a)
  have h2 : ∑ a, ∑ b, A a b * v b ^ 2 ≤ K := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) hv
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hcol b)
  have h3 : ∑ a, ∑ b, A a b * (u a * v b) ≤ ∑ a, ∑ b, (A a b * u a ^ 2 + A a b * v b ^ 2) / 2 := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (u a) (v b)) (hA a b)
    linarith
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at h3
  linarith

/-- The Hilbert–Schmidt norm of a product of two square blocks through the operator norms. -/
lemma hsNorm_mul_sq_le (A B : Matrix (Fin M) (Fin M) ℂ) :
    hsNorm (A * B) ^ 2 ≤ M * (‖A‖ ^ 2 * ‖B‖ ^ 2) := by
  have hB : ∀ j, ∑ k, ‖B k j‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    intro j
    have h := Lib.MatrixNorms.sum_norm_sq_mulVec_le B (Pi.single j 1)
    have h1 : ∑ i, ‖(Pi.single j 1 : Fin M → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [h1, mul_one] at h
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using h
  have hcol : ∀ j, ∑ i, ‖(A * B) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    intro j
    exact (Lib.MatrixNorms.sum_norm_sq_mulVec_le A fun k => B k j).trans
      (mul_le_mul_of_nonneg_left (hB j) (sq_nonneg _))
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => hcol j).trans_eq ?_
  simp

/-- `⟨G V G⟩ₓ` is the normalized trace of `G Pₓ G V`. -/
lemma siteTraces_eq_trace (G V : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    siteTrace (G * V * G) x = (M : ℂ)⁻¹ * (G * siteProj M x * G * V).trace := by
  have h : (G * siteProj M x * G * V).trace = (siteProj M x * (G * V * G)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h, siteTrace]
  congr 1
  simp only [siteProj, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

lemma block_mul_siteProj_mul (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x a b : σ) :
    block (G * siteProj M x * G) b a = block G b x * block G x a := by
  ext i j
  simp only [block, siteProj, Matrix.mul_apply (N := G), Matrix.mul_diagonal, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [Matrix.mul_apply, ite_true]
    rfl
  · intro y _ hy
    simp [hy]
  · simp

section Roots

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The entries of `S_r` are nonnegative and their total sum is at most two. -/
lemma rootMatrix_facts (S : Matrix Λ Λ ℝ) (h0 : ∀ a b, 0 ≤ S a b) (h1 : ∀ a b, S a b ≤ 1) (r : Root Λ) :
    (∀ a b, 0 ≤ rootMatrix S r a b) ∧ ∑ a, ∑ b, rootMatrix S r a b ≤ 2 := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : Λ, ∀ a b, rootMatrix S r a b =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then S a b else 0 := by
    rcases r with y | e
    · exact ⟨y, y, fun a b => by simp [rootMatrix]⟩
    · exact ⟨e.1.1, e.upper, fun a b => by simp [rootMatrix]⟩
  refine ⟨fun a b => ?_, ?_⟩
  · rw [hpq]
    split_ifs
    exacts [h0 a b, le_rfl]
  have hle : ∀ a b, rootMatrix S r a b ≤
      (if a = p then (if b = q then (1 : ℝ) else 0) else 0) +
        (if a = q then (if b = p then (1 : ℝ) else 0) else 0) := by
    intro a b
    have hn : ∀ (c d : Prop) [Decidable c] [Decidable d], (0 : ℝ) ≤ if c then (if d then 1 else 0) else 0 := by
      intro c d _ _
      split_ifs <;> norm_num
    rw [hpq]
    by_cases h : (a = p ∧ b = q) ∨ (a = q ∧ b = p)
    · rw [ite_eq_left h]
      rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · refine (h1 a b).trans (le_add_of_le_of_nonneg ?_ (hn _ _))
        rw [ite_eq_left h2, ite_eq_left h3]
      · refine (h1 a b).trans (le_add_of_nonneg_of_le (hn _ _) ?_)
        rw [ite_eq_left h2, ite_eq_left h3]
    · rw [ite_eq_right h]
      exact add_nonneg (hn _ _) (hn _ _)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b).trans_eq ?_
  simp [Finset.sum_add_distrib, one_add_one_eq_two]

/-- The bare coefficients over one root, (7.11). -/
lemma sum_root_le (hC : M2CovarianceClaim.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (r : Root Λ) (x : Λ) :
    ∑ ι : CubeDirection Λ M with ι.root = r, ‖siteTrace (G * direction (walkMatrix c Λ) ι * G) x‖ ^ 2 ≤
      ((M : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, rootMatrix (walkMatrix c Λ) r a b * (‖block G b x‖ ^ 2 * ‖block G x a‖ ^ 2) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hcov := ((hC cstar hcs hcs' n Λ hΛ c hc hdeg M hM).1 r (G * siteProj M x * G)).2.1
  have hS0 : ∀ a b, 0 ≤ walkMatrix c Λ a b :=
    Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg
  have hS1 : ∀ a b, walkMatrix c Λ a b ≤ 1 := fun a b =>
    (Finset.single_le_sum (fun b _ => hS0 a b) (Finset.mem_univ b)).trans_eq
      (Lib.Walk.walkMatrix_row_sum a)
  have hr := (rootMatrix_facts _ hS0 hS1 r).1
  have h1 : ∑ ι : CubeDirection Λ M with ι.root = r, ‖siteTrace (G * direction (walkMatrix c Λ) ι * G) x‖ ^ 2 =
      ((M : ℝ) ^ 2)⁻¹ * ∑ ι : CubeDirection Λ M with ι.root = r,
        ‖(G * siteProj M x * G * direction (walkMatrix c Λ) ι).trace‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [siteTraces_eq_trace, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [h1, hcov]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [block_mul_siteProj_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hr a b)
  rw [inv_mul_le_iff₀ hM0]
  exact hsNorm_mul_sq_le _ _

/-- The two bounds of the bare coefficients: over all the chosen roots at one output, and over all outputs at one root. -/
lemma bare_bounds (hC : M2CovarianceClaim.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (B : ℝ)
    (hrow : ∀ a, ∑ b, ‖block G a b‖ ^ 4 ≤ ((M : ℝ) * B) ^ 2)
    (hcol : ∀ b, ∑ a, ‖block G a b‖ ^ 4 ≤ ((M : ℝ) * B) ^ 2) :
    (∀ (𝒮 : Finset (Root Λ)) (x : Λ), ∑ r ∈ 𝒮, ∑ ι : CubeDirection Λ M with ι.root = r,
        ‖siteTrace (G * direction (walkMatrix c Λ) ι * G) x‖ ^ 2 ≤ B ^ 2) ∧
      ∀ r : Root Λ, ∑ x, ∑ ι : CubeDirection Λ M with ι.root = r,
        ‖siteTrace (G * direction (walkMatrix c Λ) ι * G) x‖ ^ 2 ≤ 2 * B ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM2 : ((M : ℝ) ^ 2)⁻¹ * (((M : ℝ) * B) ^ 2) = B ^ 2 := by
    rw [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hM0.ne')]
  set S := walkMatrix c Λ with hS
  have hS0 : ∀ a b, 0 ≤ S a b := Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg
  have hSr : ∀ a, ∑ b, S a b = 1 := Lib.Walk.walkMatrix_row_sum
  have hSc : ∀ b, ∑ a, S a b = 1 := fun b => by
    rw [← hSr b]
    exact Finset.sum_congr rfl fun a _ => Lib.Walk.walkMatrix_symm a b
  have hS1 : ∀ a b, S a b ≤ 1 := fun a b =>
    (Finset.single_le_sum (fun b _ => hS0 a b) (Finset.mem_univ b)).trans_eq (hSr a)
  have h4 : ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 := fun t => by ring
  refine ⟨fun 𝒮 x => ?_, fun r => ?_⟩
  · have hall : ∑ r : Root Λ, rootMatrix S r = S := (hC cstar hcs hcs' n Λ hΛ c hc hdeg M hM).2.1
    have hsum : ∀ a b, ∑ r ∈ 𝒮, rootMatrix S r a b ≤ S a b := by
      intro a b
      refine (Finset.sum_le_univ_sum_of_nonneg fun r => (rootMatrix_facts _ hS0 hS1 r).1 a b).trans_eq ?_
      have := congrFun (congrFun hall a) b
      rwa [Matrix.sum_apply] at this
    refine (Finset.sum_le_sum fun r _ => sum_root_le hC hcs hcs' hΛ c hc hdeg hM G r x).trans ?_
    rw [← Finset.mul_sum, ← hM2]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
    rw [Finset.sum_comm]
    have h2 : ∑ a, ∑ r ∈ 𝒮, ∑ b, rootMatrix S r a b * (‖block G b x‖ ^ 2 * ‖block G x a‖ ^ 2) ≤
        ∑ a, ∑ b, S a b * (‖block G x a‖ ^ 2 * ‖block G b x‖ ^ 2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.sum_mul, mul_comm (‖block G b x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hsum a b) (by positivity)
    refine h2.trans (sum_weight_mul_le S hS0 (fun a => (hSr a).le) (fun b => (hSc b).le) _ _ _ ?_ ?_)
    · simp only [h4]
      exact hrow x
    · simp only [h4]
      exact hcol x
  · refine (Finset.sum_le_sum fun x _ => sum_root_le hC hcs hcs' hΛ c hc hdeg hM G r x).trans ?_
    have hr := rootMatrix_facts _ hS0 hS1 r
    have hx : ∀ a b, ∑ x, ‖block G b x‖ ^ 2 * ‖block G x a‖ ^ 2 ≤ ((M : ℝ) * B) ^ 2 := by
      intro a b
      have h := sum_weight_mul_le (σ := Λ) (fun x y => if x = y then 1 else 0)
        (fun x y => by split_ifs <;> norm_num) (fun x => by simp) (fun y => by simp)
        (fun x => ‖block G b x‖ ^ 2) (fun x => ‖block G x a‖ ^ 2) (((M : ℝ) * B) ^ 2)
        (by simp only [h4]; exact hrow b) (by simp only [h4]; exact hcol a)
      simpa [ite_mul] using h
    have h2 : ∑ x, ∑ a, ∑ b, rootMatrix S r a b * (‖block G b x‖ ^ 2 * ‖block G x a‖ ^ 2) ≤
        2 * ((M : ℝ) * B) ^ 2 := by
      rw [Finset.sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hr.2 (sq_nonneg ((M : ℝ) * B)))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hx a b) (hr.1 a b)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (sq_nonneg _))).trans_eq ?_
    rw [mul_left_comm, hM2]

end Roots

/-- A matrix applied to a family of site vectors: the row sums control the supremum over outputs, the operator norm the sum
over outputs. -/
lemma trace_bounds {ι : Type*} (A : Matrix σ σ ℂ) (f : ι → σ → ℂ) (E D : Finset ι) (K B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ x, ∑ y, ‖A x y‖ ≤ K) (hA : ‖A‖ ≤ 2) (hE : ∀ x, ∑ i ∈ E, ‖f i x‖ ^ 2 ≤ B ^ 2)
    (hD : ∑ x, ∑ i ∈ D, ‖f i x‖ ^ 2 ≤ 2 * B ^ 2) (x : σ) :
    √(∑ i ∈ E, ‖(A *ᵥ f i) x‖ ^ 2) + √(∑ x', ∑ i ∈ D, ‖(A *ᵥ f i) x'‖ ^ 2) ≤ (K + 3) * B := by
  have h1 : √(∑ i ∈ E, ‖(A *ᵥ f i) x‖ ^ 2) ≤ K * B := by
    let v : σ → EuclideanSpace ℂ E := fun y => WithLp.toLp 2 fun i => f i.1 y
    have hv : ∀ y, ‖v y‖ ≤ B := by
      intro y
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hB]
      exact (Finset.sum_coe_sort E fun i => ‖f i y‖ ^ 2).trans_le (hE y)
    have he : ‖∑ y, A x y • v y‖ = √(∑ i ∈ E, ‖(A *ᵥ f i) x‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort E fun i => ‖(A *ᵥ f i) x‖ ^ 2]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [v, Matrix.mulVec, dotProduct]
    rw [← he]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow x) hB)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv y) (norm_nonneg _)
  have h2 : √(∑ x', ∑ i ∈ D, ‖(A *ᵥ f i) x'‖ ^ 2) ≤ 3 * B := by
    rw [Real.sqrt_le_left (by positivity), Finset.sum_comm]
    have h3 : ∑ i ∈ D, ∑ x', ‖(A *ᵥ f i) x'‖ ^ 2 ≤ ∑ i ∈ D, 2 ^ 2 * ∑ x', ‖f i x'‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Lib.MatrixNorms.sum_norm_sq_mulVec_le A (f i)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← Finset.mul_sum, Finset.sum_comm (s := D) (f := fun i x' => ‖f i x'‖ ^ 2)] at h3
    nlinarith [sq_nonneg B]
  linarith

/-- The block of `G V G` paired with two vectors at two sites is the trace of a rank-one matrix against `V`. -/
lemma dot_block_eq_trace (G V : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) (u u' : Fin M → ℂ) :
    star u ⬝ᵥ (block (G * V * G) x y *ᵥ u') =
      (Matrix.vecMulVec (G *ᵥ fun p => if p.1 = y then u' p.2 else 0)
        ((star fun p : σ × Fin M => if p.1 = x then u p.2 else 0) ᵥ* G) * V).trace := by
  have hsum : ∀ (z : σ) (F : σ × Fin M → ℂ) (w : Fin M → ℂ),
      ∑ p : σ × Fin M, F p * (if p.1 = z then w p.2 else 0) = ∑ a, F (z, a) * w a := by
    intro z F w
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  have h1 : star u ⬝ᵥ (block (G * V * G) x y *ᵥ u') =
      (star fun p : σ × Fin M => if p.1 = x then u p.2 else 0) ⬝ᵥ
        ((G * V * G) *ᵥ fun p => if p.1 = y then u' p.2 else 0) := by
    have h2 : ∀ p, ((G * V * G) *ᵥ fun p => if p.1 = y then u' p.2 else 0) p =
        ∑ a, (G * V * G) p (y, a) * u' a := fun p => hsum y _ u'
    have h3 : ∀ p : σ × Fin M, (star fun p : σ × Fin M => if p.1 = x then u p.2 else 0) p =
        if p.1 = x then star u p.2 else 0 := by
      intro p
      simp only [Pi.star_apply]
      split_ifs <;> simp
    simp only [dotProduct, h2, h3, ite_mul, zero_mul]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [ite_true]
      rfl
    · intro t _ ht
      simp [ht]
    · simp
  rw [h1, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    dotProduct_comm (G *ᵥ _), ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

omit [Fintype σ] [DecidableEq σ] in
/-- The squared Hilbert–Schmidt norm of a block of a rank-one matrix. -/
lemma hsNorm_block_vecMulVec_sq (p q : σ × Fin M → ℂ) (x y : σ) :
    hsNorm (block (Matrix.vecMulVec p q) y x) ^ 2 = (∑ i, ‖p (y, i)‖ ^ 2) * ∑ j, ‖q (x, j)‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_mul_sum]
  simp [block, Matrix.vecMulVec_apply, mul_pow]

/-- The column weights of `G` through `u` at the site `z`. -/
lemma columnWeight_eq (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (z t : σ) (u : Fin M → ℂ) :
    M3.columnWeight G z u t = ∑ i, ‖(G *ᵥ fun p => if p.1 = z then u p.2 else 0) (t, i)‖ ^ 2 := by
  unfold M3.columnWeight M3.euclidNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [Matrix.mulVec, dotProduct, block]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

lemma columnWeight_conjTranspose_eq (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (z t : σ) (u : Fin M → ℂ) :
    M3.columnWeight Gᴴ z u t = ∑ j, ‖((star fun p : σ × Fin M => if p.1 = z then u p.2 else 0) ᵥ* G) (t, j)‖ ^ 2 := by
  rw [columnWeight_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h := Matrix.star_vecMul G (star fun p : σ × Fin M => if p.1 = z then u p.2 else 0)
  rw [star_star] at h
  rw [← h, Pi.star_apply, norm_star]

theorem proof : M2Bracket.Stmt → M2Ito.Stmt → M3Ward.Stmt → M2CovarianceClaim.Stmt → Stmt := by
  classical
  intro hB _ hW hC cstar hcs hcs' a b ha hab hb
  obtain ⟨CB, hCB, hB⟩ := hB 6 (by norm_num)
  obtain ⟨CW, L₀, ε₂₀, hCW, hL₀, hε, hW⟩ := hW cstar hcs hcs' a b ha hab hb
  refine ⟨CW + 3 + CB, L₀, ε₂₀, by positivity, hL₀, hε, ?_⟩
  intro ν₀ hν hν' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM H' hH s hs hs1 E η hE hη hη1 g hg υ hυ hυ1
    S z G h m R hF hD G' hG'
  obtain ⟨-, hL2, hGb, hgb, hXp, -⟩ := id hD
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) hν.le
  have hW' := hW ν₀ hν hν' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM H' hH s hs hs1 E η hE hη hη1 g hg
  obtain ⟨-, hW2, hW3⟩ := hW'
  obtain ⟨hunit, hInorm, hIrow⟩ := hW2 hD G' hG'
  refine ⟨hunit, fun 𝒮 r hr => ?_⟩
  intro D g'
  have hn : 1 ≤ n := by
    obtain ⟨a₀, hΛ'⟩ := hΛ
    have hx : (r.site : Fin 3 → ℤ) ∈ cube a₀ n := (Finset.ext_iff.1 hΛ' _).1 r.site.2
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [h0] at hx
    have h1 := Finset.mem_Icc.1 hx
    have h2 : a₀ 0 + 1 ≤ (r.site : Fin 3 → ℤ) 0 := h1.1 0
    have h3 : (r.site : Fin 3 → ℤ) 0 ≤ a₀ 0 + ((0 : ℕ) : ℤ) := h1.2 0
    push_cast at h3
    omega
  -- the rows and columns of the block norms of `G'`
  have hh : 1 ≤ h := by
    change 1 ≤ heightLength (1 - s) η
    linarith
  have hh0 : 0 ≤ υ * h := mul_nonneg hυ.le (zero_le_one.trans hh)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMB : (M : ℝ) * υ * h = M * (υ * h) := mul_assoc _ _ _
  have hsq : ∀ w : Λ → ℝ, √(∑ t, w t ^ 4) ≤ M * υ * h → ∑ t, w t ^ 4 ≤ ((M : ℝ) * (υ * h)) ^ 2 := by
    intro w hw
    rw [hMB, Real.sqrt_le_left (mul_nonneg hM0.le hh0)] at hw
    exact hw
  have hGrow : ∀ p, ∑ q, ‖block G p q‖ ^ 4 ≤ ((M : ℝ) * (υ * h)) ^ 2 :=
    fun p => hsq _ ((hW3 υ hF).1 p)
  have hGcol : ∀ q, ∑ p, ‖block G p q‖ ^ 4 ≤ ((M : ℝ) * (υ * h)) ^ 2 :=
    fun q => hsq (fun p => ‖block G p q‖) ((hW3 υ hF).2 q)
  have hblock : ∀ p q : Λ, ‖block Gᴴ p q‖ = ‖block G q p‖ := by
    intro p q
    have : block Gᴴ p q = (block G q p)ᴴ := rfl
    rw [this, Matrix.l2_opNorm_conjTranspose]
  have hrc : (∀ p, ∑ q, ‖block G' p q‖ ^ 4 ≤ ((M : ℝ) * (υ * h)) ^ 2) ∧
      ∀ q, ∑ p, ‖block G' p q‖ ^ 4 ≤ ((M : ℝ) * (υ * h)) ^ 2 := by
    rcases hG' with rfl | hG'
    · exact ⟨hGrow, hGcol⟩
    · rw [Set.mem_singleton_iff.1 hG']
      simp only [hblock]
      exact ⟨hGcol, hGrow⟩
  have hbare := bare_bounds hC hcs hcs' hΛ c hc hdeg hM G' (υ * h) hrc.1 hrc.2
  -- the directions of the chosen roots
  have hdisj : (𝒮 : Set (Root Λ)).PairwiseDisjoint D := by
    intro r₁ _ r₂ _ h12
    refine Finset.disjoint_left.2 fun ι h1 h2 => h12 ?_
    exact (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
  have hsplit : ∀ F : CubeDirection Λ M → ℝ, ∑ r' ∈ 𝒮, ∑ ι ∈ D r', F ι = ∑ ι ∈ 𝒮.biUnion D, F ι :=
    fun F => (Finset.sum_biUnion hdisj).symm
  have hDr : ∑ x', ∑ ι ∈ D r, ‖siteTraces (G' * direction S ι * G') x'‖ ^ 2 ≤ 2 * (υ * h) ^ 2 := hbare.2 r
  -- the trace estimates
  have hIrow' : ∀ x, ∑ y, ‖traceSolve S s G' x y‖ ≤ CW * R ^ 10 := fun x =>
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (hIrow x x)
  have hS0 : ∀ p q, 0 ≤ S p q := Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg
  have hSr : ∀ p, ∑ q, S p q = 1 := Lib.Walk.walkMatrix_row_sum
  have hSsymm : ∀ p q, S p q = S q p := Lib.Walk.walkMatrix_symm
  have hSnorm : ‖cplx S‖ ≤ 1 := Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hSsymm hS0 hSr
  have hSIrow : ∀ x, ∑ y, ‖(cplx S * traceSolve S s G') x y‖ ≤ CW * R ^ 10 := by
    intro x
    have h1 : ∀ y, ‖(cplx S * traceSolve S s G') x y‖ ≤ ∑ t, S x t * ‖traceSolve S s G' t y‖ := by
      intro y
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
      rw [norm_mul]
      congr 1
      exact Complex.norm_of_nonneg (hS0 x t)
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun t _ => ?_).trans_eq
      (show ∑ t, S x t * (CW * R ^ 10) = CW * R ^ 10 by rw [← Finset.sum_mul, hSr, one_mul])
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hIrow' t) (hS0 x t)
  have hSInorm : ‖cplx S * traceSolve S s G'‖ ≤ 2 := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact (mul_le_mul hSnorm hInorm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfinal : (CW * R ^ 10 + 3) * (υ * h) ≤ (CW + 3 + CB) * R ^ 30 * υ * h := by
    have h10 : R ^ 10 ≤ R ^ 30 := pow_le_pow_right₀ hR (by norm_num)
    have h30 : 1 ≤ R ^ 30 := one_le_pow₀ hR
    have hk : CW * R ^ 10 + 3 ≤ (CW + 3 + CB) * R ^ 30 := by
      have h5 := mul_le_mul_of_nonneg_left h10 hCW.le
      have h6 : 0 ≤ CB * R ^ 30 := mul_nonneg hCB.le (zero_le_one.trans h30)
      nlinarith
    exact (mul_le_mul_of_nonneg_right hk hh0).trans_eq (by ring)
  have hbounds : ∀ A : Matrix Λ Λ ℂ, (∀ x, ∑ y, ‖A x y‖ ≤ CW * R ^ 10) → ‖A‖ ≤ 2 → ∀ x,
      √(∑ r' ∈ 𝒮, ∑ ι ∈ D r', ‖(A *ᵥ siteTraces (G' * direction S ι * G')) x‖ ^ 2) +
        √(∑ x' : Λ, ∑ ι ∈ D r, ‖(A *ᵥ siteTraces (G' * direction S ι * G')) x'‖ ^ 2) ≤
          (CW + 3 + CB) * R ^ 30 * υ * h := by
    intro A hArow hAnorm x
    rw [hsplit]
    exact (trace_bounds A (fun ι => siteTraces (G' * direction S ι * G')) (𝒮.biUnion D) (D r) _ _ hh0 hArow hAnorm
      (fun x => (hsplit _).symm.trans_le (hbare.1 𝒮 x)) hDr x).trans hfinal
  have hg' : ∀ ι, g' ι = -(traceSolve S s G' *ᵥ siteTraces (G' * direction S ι * G')) := fun ι => rfl
  have hSg' : ∀ ι, cplx S *ᵥ g' ι = -((cplx S * traceSolve S s G') *ᵥ siteTraces (G' * direction S ι * G')) := by
    intro ι
    rw [hg', Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  refine ⟨fun x => ?_, fun x => ?_, fun x y u u' hu hu' => ?_⟩
  · simp only [hg', Pi.neg_apply, norm_neg]
    exact hbounds _ hIrow' hInorm x
  · simp only [hSg', Pi.neg_apply, norm_neg]
    exact hbounds _ hSIrow hSInorm x
  -- the block estimate
  have hτ : 0 ≤ 1 - s := by linarith
  have hXnorm : ‖twoRes G' G'ᴴ‖ ≤ 4 * h ^ 2 := by
    have hXp' : ‖twoRes G Gᴴ‖ ≤ 4 * h ^ 2 := hXp
    rcases hG' with rfl | hG'
    · exact hXp'
    · rw [Set.mem_singleton_iff.1 hG', Matrix.conjTranspose_conjTranspose]
      have : twoRes Gᴴ G = (twoRes G Gᴴ)ᴴ := by
        ext p q
        rw [Matrix.conjTranspose_apply]
        simp only [twoRes, Matrix.conjTranspose_apply, star_mul', star_sum, star_inv₀, star_natCast,
          star_star, mul_comm]
        rw [Finset.sum_comm]
      rw [this, Matrix.l2_opNorm_conjTranspose]
      exact hXp'
  have hτh : (1 - s) * h ^ 2 ≤ 1 := by
    have hpos : 0 < 1 - s + η := by
      by_contra hcon
      have h0 : 1 - s + η = 0 := le_antisymm (not_lt.1 hcon) (by linarith)
      have : h = 0 := by
        change (1 - s + η) ^ (-(1 / 2 : ℝ)) = 0
        rw [h0, Real.zero_rpow (by norm_num)]
      linarith
    have h2 : h ^ 2 = (1 - s + η)⁻¹ := by
      change ((1 - s + η) ^ (-(1 / 2 : ℝ))) ^ 2 = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num [Real.rpow_neg_one]
    rw [h2, ← div_eq_mul_inv, div_le_one hpos]
    linarith
  have hgap : matOpNorm (traceSolve S s G') + (1 - s) * matOpNorm (twoRes G' G'ᴴ) ≤ 6 := by
    have h1 : matOpNorm (traceSolve S s G') ≤ 2 := hInorm
    have h2 : (1 - s) * matOpNorm (twoRes G' G'ᴴ) ≤ (1 - s) * (4 * h ^ 2) :=
      mul_le_mul_of_nonneg_left hXnorm hτ
    nlinarith
  have hbr := ((hB cstar hcs hcs' n Λ hn hΛ c hc hdeg M hM s G' hs hs1 hunit hgap).1 (fun _ => 1)
    ⟨fun _ => one_pos, rfl⟩ 0 (𝒮.biUnion D)).2.1
    (G' *ᵥ fun p => if p.1 = y then u' p.2 else 0) ((star fun p : Λ × Fin M => if p.1 = x then u p.2 else 0) ᵥ* G')
  have hV : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ => 1) 0 Z = Z := by
    intro Z
    ext p q
    simp [orbDisplaceNorm, orbDisplace, displacementMonomial]
  simp only [hV, one_pow, inv_one, mul_one] at hbr
  have hterm : ∀ ι : CubeDirection Λ M,
      ‖star u ⬝ᵥ (block (resolventNoise S s G' ι) x y *ᵥ u')‖ =
        ‖(Matrix.vecMulVec (G' *ᵥ fun p => if p.1 = y then u' p.2 else 0)
          ((star fun p : Λ × Fin M => if p.1 = x then u p.2 else 0) ᵥ* G') *
            modDirection S s G' (direction S ι)).trace‖ := by
    intro ι
    have h1 : block (resolventNoise S s G' ι) x y = -block (G' * modDirection S s G' (direction S ι) * G') x y := rfl
    rw [h1, Matrix.neg_mulVec, dotProduct_neg, norm_neg, dot_block_eq_trace]
  rw [hsplit]
  simp only [hterm]
  refine hbr.trans ?_
  have hFP : ∀ K ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ t : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      ∑ w, M3.columnWeight K t ψ w ^ 2 ≤ (υ * h) ^ 2 := by
    intro K hK t ψ hψ
    have h1 := hF K hK t ψ hψ
    rwa [Real.sqrt_le_left hh0] at h1
  have hmem : G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) ∧
      G'ᴴ ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    rcases hG' with rfl | hG'
    · exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩
    · rw [Set.mem_singleton_iff.1 hG', Matrix.conjTranspose_conjTranspose]
      exact ⟨Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩
  have hSc : ∀ q, ∑ p, S p q = 1 := fun q => by
    rw [← hSr q]
    exact Finset.sum_congr rfl fun p _ => hSsymm p q
  have hsum : ∑ p, ∑ q, S p q * hsNorm (block (Matrix.vecMulVec
        (G' *ᵥ fun p => if p.1 = y then u' p.2 else 0)
        ((star fun p : Λ × Fin M => if p.1 = x then u p.2 else 0) ᵥ* G')) q p) ^ 2 ≤ (υ * h) ^ 2 := by
    simp only [hsNorm_block_vecMulVec_sq, ← columnWeight_eq, ← columnWeight_conjTranspose_eq]
    refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_).trans
      (sum_weight_mul_le S hS0 (fun p => (hSr p).le) (fun q => (hSc q).le)
        (fun p => M3.columnWeight G'ᴴ x u p) (fun q => M3.columnWeight G' y u' q) _
        (hFP _ hmem.2 x u hu) (hFP _ hmem.1 y u' hu'))
    rw [mul_comm (M3.columnWeight G' y u' q)]
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg hCB.le (inv_nonneg.2 hM0.le))).trans ?_
  have h1 : CB ≤ CW + 3 + CB := by linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hM0.le)) (sq_nonneg _)).trans_eq ?_
  ring

end QD.M3Trace
