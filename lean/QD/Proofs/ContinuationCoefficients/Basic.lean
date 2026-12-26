module

public import QD.Defs.M2.Ito
public import QD.Lib.Direction
public import QD.Lib.MatrixNorms
public import QD.Lib.Eigenbasis
public import QD.Lib.MatrixBasics
public import QD.Lib.Resolvent
public import QD.Lib.SiteTrace

/-!
# Lemma 11.4: Schur sums, Hilbert–Schmidt sums and the contraction of the directions

Tools for the proof of Lemma 11.4.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.ContinuationCoefficients

open QD.Lib.Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared Hilbert–Schmidt norm. -/
noncomputable def hs2 (A : Matrix n n ℂ) : ℝ :=
  ∑ p, ∑ q, ‖A p q‖ ^ 2

omit [DecidableEq n] in
lemma hs2_nonneg (A : Matrix n n ℂ) : 0 ≤ hs2 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
lemma hs2_conjTranspose (A : Matrix n n ℂ) : hs2 Aᴴ = hs2 A := by
  unfold hs2
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

lemma hs2_mul_le (U A : Matrix n n ℂ) : hs2 (U * A) ≤ ‖U‖ ^ 2 * hs2 A := by
  unfold hs2
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p q => ‖A p q‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  exact QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le U fun p => A p q

omit [DecidableEq n] in
/-- Cauchy–Schwarz for the trace of a product. -/
lemma norm_trace_mul_le (A B : Matrix n n ℂ) : ‖(A * B).trace‖ ≤ √(hs2 A) * √(hs2 B) := by
  have h1 : ‖(A * B).trace‖ ≤ ∑ x : n × n, ‖A x.1 x.2‖ * ‖B x.2 x.1‖ := by
    rw [Fintype.sum_prod_type]
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_mul _ _).le)
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_))
  unfold hs2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right (f := fun x : n × n => ‖B x.2 x.1‖ ^ 2)]

/-- `|Tr (U A B)| ≤ ‖U‖ ‖A‖_HS ‖B‖_HS`. -/
lemma norm_trace_mul_mul_le (U A B : Matrix n n ℂ) {u a b : ℝ} (hU : ‖U‖ ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : hs2 A ≤ a ^ 2) (hB : hs2 B ≤ b ^ 2) : ‖(U * A * B).trace‖ ≤ u * a * b := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hU
  have h1 : hs2 (U * A) ≤ (u * a) ^ 2 := by
    rw [mul_pow]
    exact (hs2_mul_le U A).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hU 2) hA (hs2_nonneg _) (sq_nonneg _))
  refine (norm_trace_mul_le _ _).trans ?_
  exact mul_le_mul ((Real.sqrt_le_left (mul_nonneg hu ha)).2 h1) ((Real.sqrt_le_left hb).2 hB) (Real.sqrt_nonneg _)
    (mul_nonneg hu ha)

omit [DecidableEq n] in
/-- Schur's test for a nonnegative bilinear form. -/
lemma sum_schur_le {Q : n → n → ℝ} (hQ : ∀ x z, 0 ≤ Q x z) {L : ℝ} (hrow : ∀ x, ∑ z, Q x z ≤ L)
    (hcol : ∀ z, ∑ x, Q x z ≤ L) (w : n → ℝ) : ∑ x, ∑ z, Q x z * (w x * w z) ≤ L * ∑ x, w x ^ 2 := by
  have h1 : ∑ x, ∑ z, Q x z * (w x * w z) ≤ ∑ x, ∑ z, (Q x z * w x ^ 2 / 2 + Q x z * w z ^ 2 / 2) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (w x) (w z)) (hQ x z)
    linarith
  have h2 : ∑ x, ∑ z, Q x z * w x ^ 2 / 2 ≤ L * (∑ x, w x ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)) zero_le_two
  have h3 : ∑ x, ∑ z, Q x z * w z ^ 2 / 2 ≤ L * (∑ x, w x ^ 2) / 2 := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hcol z) (sq_nonneg _)) zero_le_two
  refine h1.trans ?_
  simp only [Finset.sum_add_distrib]
  linarith

omit [DecidableEq n] in
/-- The sum of the noise bound: split `A ≤ q + A²/q`; the first part uses the total sum of `B`, the second Schur's test. -/
lemma sum_split_schur_le {S A B : n → n → ℝ} (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrowS : ∀ x, ∑ y, S x y = 1) (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y) {q K BT N W : ℝ} (hq : 0 < q)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hArow : ∀ x, ∑ y, A x y ^ 2 ≤ K) (hAcol : ∀ y, ∑ x, A x y ^ 2 ≤ K)
    (hBT : ∑ z, ∑ x, B z x ≤ BT) (w : n → ℝ) (hBw : ∀ z x, B z x ≤ N * (w z * w x)) (hW : ∑ x, w x ^ 2 ≤ W) :
    ∑ x, ∑ y, ∑ z, S y z * (B z x * A x y) ≤ q * BT + K / q * N * W := by
  have hcolS : ∀ z, ∑ y, S y z = 1 := fun z => by
    rw [← hrowS z]
    exact Finset.sum_congr rfl fun y _ => hsymm _ _
  set Q : n → n → ℝ := fun x z => ∑ y, A x y ^ 2 * S y z with hQ
  have hQ0 : ∀ x z, 0 ≤ Q x z := fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hS _ _)
  have h1 : ∑ x, ∑ y, ∑ z, S y z * (B z x * A x y) ≤
      ∑ x, ∑ y, ∑ z, (q * (S y z * B z x) + q⁻¹ * (A x y ^ 2 * S y z * B z x)) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    have hle : A x y ≤ q + q⁻¹ * A x y ^ 2 := by
      rcases le_total (A x y) q with h | h
      · have : 0 ≤ q⁻¹ * A x y ^ 2 := mul_nonneg (inv_nonneg.2 hq.le) (sq_nonneg _)
        linarith
      · have : A x y ≤ q⁻¹ * A x y ^ 2 := by
          rw [le_inv_mul_iff₀ hq, sq]
          exact mul_le_mul_of_nonneg_right h (hA _ _)
        linarith
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg (hS y z) (hB z x))
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have h2 : ∑ x, ∑ y, ∑ z, q * (S y z * B z x) ≤ q * BT := by
    have e : ∑ x, ∑ y, ∑ z, q * (S y z * B z x) = q * ∑ z, ∑ x, B z x := by
      rw [Finset.mul_sum]
      conv_rhs => enter [2, z]; rw [Finset.mul_sum]
      rw [Finset.sum_comm (f := fun z x => q * B z x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, hcolS, one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left hBT hq.le
  have h3 : ∑ x, ∑ y, ∑ z, q⁻¹ * (A x y ^ 2 * S y z * B z x) ≤ K / q * N * W := by
    have e : ∑ x, ∑ y, ∑ z, q⁻¹ * (A x y ^ 2 * S y z * B z x) = q⁻¹ * ∑ x, ∑ z, Q x z * B z x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hQ, Finset.sum_mul, Finset.mul_sum]
    have hQB : ∑ x, ∑ z, Q x z * B z x ≤ N * (K * W) := by
      have s1 : ∑ x, ∑ z, Q x z * B z x ≤ N * ∑ x, ∑ z, Q x z * (w x * w z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have := mul_le_mul_of_nonneg_left (hBw z x) (hQ0 x z)
        refine this.trans (le_of_eq (by ring))
      refine s1.trans (mul_le_mul_of_nonneg_left ?_ hN)
      refine (sum_schur_le hQ0 (L := K) (fun x => ?_) (fun z => ?_) w).trans (mul_le_mul_of_nonneg_left hW hK)
      · rw [hQ, Finset.sum_comm]
        refine le_trans (le_of_eq ?_) (hArow x)
        exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hrowS, mul_one]
      · rw [hQ, Finset.sum_comm]
        have : ∀ y, ∑ x, A x y ^ 2 * S y z ≤ K * S y z := fun y => by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hAcol y) (hS _ _)
        refine (Finset.sum_le_sum fun y _ => this y).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, hcolS, mul_one]
    rw [e]
    refine (mul_le_mul_of_nonneg_left hQB (inv_nonneg.2 hq.le)).trans (le_of_eq ?_)
    ring
  refine h1.trans ?_
  simp only [Finset.sum_add_distrib]
  exact add_le_add h2 h3

/-- The operator norm of `∑ Nᵢ^* Nᵢ` from the sum of the squares `‖Nᵢ f‖²`. -/
lemma norm_sum_conjTranspose_mul_le {ι : Type*} [Fintype ι] (N : ι → Matrix n n ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ f : n → ℂ, ∑ i, ∑ x, ‖(N i *ᵥ f) x‖ ^ 2 ≤ K * ∑ x, ‖f x‖ ^ 2) : ‖∑ i, (N i)ᴴ * N i‖ ≤ K := by
  refine QD.Lib.norm_le_of_dot hK fun f g => ?_
  have e : star f ⬝ᵥ ((∑ i, (N i)ᴴ * N i) *ᵥ g) = ∑ i, ∑ x, star ((N i *ᵥ f) x) * (N i *ᵥ g) x := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rfl
  have hsq : ∀ v : n → ℂ, QD.Lib.nv v ^ 2 = ∑ x, ‖v x‖ ^ 2 := fun v => by
    unfold QD.Lib.nv
    rw [EuclideanSpace.norm_sq_eq]
  have hroot : ∀ v : n → ℂ, √(∑ p : ι × n, ‖(N p.1 *ᵥ v) p.2‖ ^ 2) ≤ √K * QD.Lib.nv v := by
    intro v
    have h0 : 0 ≤ QD.Lib.nv v := norm_nonneg _
    rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) h0), mul_pow, Real.sq_sqrt hK, hsq, Fintype.sum_prod_type]
    exact h v
  have h1 : ‖star f ⬝ᵥ ((∑ i, (N i)ᴴ * N i) *ᵥ g)‖ ≤ ∑ p : ι × n, ‖(N p.1 *ᵥ f) p.2‖ * ‖(N p.1 *ᵥ g) p.2‖ := by
    rw [e, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    rw [norm_mul, norm_star]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  refine (mul_le_mul (hroot f) (hroot g) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).trans (le_of_eq ?_)
  calc √K * QD.Lib.nv f * (√K * QD.Lib.nv g) = (√K * √K) * QD.Lib.nv f * QD.Lib.nv g := by ring
    _ = K * QD.Lib.nv f * QD.Lib.nv g := by rw [Real.mul_self_sqrt hK]

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

open scoped Classical in
/-- The contraction of the directions over a set `𝒜` of roots. -/
lemma sum_norm_sq_contraction {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (𝒜 : Finset (Root Λ)) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ ι : CubeDirection Λ M with ι.root ∈ 𝒜, ‖∑ p, ∑ q, direction S ι p q * Z q p‖ ^ 2 =
      ∑ p : Λ × Fin M, ∑ q : Λ × Fin M, (∑ b ∈ 𝒜, rootMatrix S b p.1 q.1) / M * ‖Z q p‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hfib : ∀ F : CubeDirection Λ M → ℂ, ∑ ι : CubeDirection Λ M with ι.root ∈ 𝒜, F ι =
      ∑ b ∈ 𝒜, ∑ ι : CubeDirection Λ M with ι.root = b, F ι := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι : CubeDirection Λ M => ι.root) (t := 𝒜)
      (fun ι hι => (Finset.mem_filter.1 hι).2)]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ fun _ _ => rfl
    ext ι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  have hexp : ∀ ι : CubeDirection Λ M, ((‖∑ p, ∑ q, direction S ι p q * Z q p‖ : ℂ)) ^ 2 =
      ∑ x : (Λ × Fin M) × (Λ × Fin M), ∑ y : (Λ × Fin M) × (Λ × Fin M),
        (Z x.2 x.1 * conj (Z y.2 y.1)) * (direction S ι x.1 x.2 * direction S ι y.2 y.1) := by
    intro ι
    rw [← Complex.mul_conj', ← Fintype.sum_prod_type', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have h : conj (direction S ι y.1 y.2) = direction S ι y.2 y.1 :=
      (QD.Lib.Direction.isHermitian_direction S ι).apply y.2 y.1
    rw [map_mul, h]
    ring
  have hb : ∀ b : Root Λ, ∑ ι : CubeDirection Λ M with ι.root = b,
      ((‖∑ p, ∑ q, direction S ι p q * Z q p‖ : ℂ)) ^ 2 =
      ∑ x : (Λ × Fin M) × (Λ × Fin M), (rootMatrix S b x.1.1 x.2.1 : ℂ) / M * ((‖Z x.2 x.1‖ : ℂ)) ^ 2 := by
    intro b
    simp only [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, QD.Lib.Direction.sum_direction_mul S hS hsymm, ite_eq_left ⟨rfl, rfl⟩, Complex.mul_conj']
      ring
    · intro y _ hy
      rw [← Finset.mul_sum, QD.Lib.Direction.sum_direction_mul S hS hsymm, ite_eq_right, mul_zero]
      rintro ⟨h1, h2⟩
      exact hy (Prod.ext h2 h1)
    · simp
  rw [hfib]
  simp only [hb]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_div, Finset.sum_mul]

end QD.ContinuationCoefficients
