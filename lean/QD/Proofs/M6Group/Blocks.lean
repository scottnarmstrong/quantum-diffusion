module

public import QD.Defs.M2.Ito
public import QD.Lib.Direction
public import QD.Lib.NormSq
public import QD.Lib.BlockSum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lemma 10.5: block algebra, the covariance of one group of directions and the Gaussian contraction
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Group

open QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized trace of a block. -/
noncomputable def nt (Z : Matrix (Fin M) (Fin M) ℂ) : ℂ := (M : ℂ)⁻¹ * Z.trace

lemma nt_def (Z : Matrix (Fin M) (Fin M) ℂ) : nt Z = (M : ℂ)⁻¹ * Z.trace := (rfl)

lemma norm_entry_le (Z : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M) : ‖Z a b‖ ≤ ‖Z‖ := by
  have h := Matrix.l2_opNorm_mulVec Z (WithLp.toLp 2 (Pi.single b 1))
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine le_trans ?_ (PiLp.norm_apply_le _ a)
  simp

lemma norm_nt_le (Z : Matrix (Fin M) (Fin M) ℂ) : ‖nt Z‖ ≤ ‖Z‖ := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h
    simp [nt]
  have h1 : ‖Z.trace‖ ≤ M * ‖Z‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => norm_entry_le Z a a).trans_eq ?_
    simp
  rw [nt, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  rw [inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr h.ne'

lemma nt_sub (Y Z : Matrix (Fin M) (Fin M) ℂ) : nt (Y - Z) = nt Y - nt Z := by
  simp only [nt, Matrix.trace_sub, mul_sub]

lemma nt_neg (Y : Matrix (Fin M) (Fin M) ℂ) : nt (-Y) = -nt Y := by
  simp only [nt, Matrix.trace_neg, mul_neg]

lemma nt_smul (c : ℂ) (Y : Matrix (Fin M) (Fin M) ℂ) : nt (c • Y) = c * nt Y := by
  simp only [nt, Matrix.trace_smul, smul_eq_mul]
  ring

lemma nt_sum {ι : Type*} (s : Finset ι) (Y : ι → Matrix (Fin M) (Fin M) ℂ) : nt (∑ i ∈ s, Y i) = ∑ i ∈ s, nt (Y i) := by
  simp only [nt, Matrix.trace_sum, Finset.mul_sum]

lemma nt_mul_comm (Y Z : Matrix (Fin M) (Fin M) ℂ) : nt (Y * Z) = nt (Z * Y) := by
  rw [nt, nt, Matrix.trace_mul_comm]

lemma block_add (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (A + B) x y = block A x y + block B x y := rfl

lemma block_sub (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (A - B) x y = block A x y - block B x y := rfl

lemma block_neg (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (-A) x y = -block A x y := rfl

lemma block_smul (c : ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (c • A) x y = c • block A x y := rfl

lemma block_mul_mul (A V B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (A * V * B) x y = ∑ w, ∑ w', block A x w * block V w w' * block B w' y := by
  rw [block_mul]
  simp only [block_mul, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma twoRes_eq_nt (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    twoRes A B x y = nt (block A x y * block B y x) := (rfl)

lemma siteTraces_eq_nt (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : siteTraces Z x = nt (block Z x x) := (rfl)

/-- The directions of the group `b`. -/
abbrev Dir (M : ℕ) (b : Root Λ) : Type := {ι : CubeDirection Λ M // ι.root = b}

variable (S : Matrix Λ Λ ℝ) (b : Root Λ)

lemma sum_dir_mul (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (p q r t : Λ × Fin M) :
    ∑ ι : Dir M b, direction S ι.1 p q * direction S ι.1 r t =
      if r = q ∧ t = p then (rootMatrix S b p.1 q.1 : ℂ) / M else 0 := by
  rw [← Lib.Direction.sum_direction_mul S hS hsymm b p q r t]
  exact (Finset.sum_subtype _ (fun ι => by simp) fun ι => direction S ι p q * direction S ι r t).symm

/-- The covariance of one group is diagonal in the matrix entries. -/
lemma sum_norm_sq_dir (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (a : (Λ × Fin M) × (Λ × Fin M) → ℂ) :
    ∑ ι : Dir M b, ‖∑ e, direction S ι.1 e.1 e.2 * a e‖ ^ 2 =
      ∑ e, rootMatrix S b e.1.1 e.2.1 / M * ‖a e‖ ^ 2 := by
  have hcov : ∀ e e' : (Λ × Fin M) × (Λ × Fin M),
      ∑ ι : Dir M b, direction S ι.1 e.1 e.2 * conj (direction S ι.1 e'.1 e'.2) =
        if e' = e then (rootMatrix S b e.1.1 e.2.1 : ℂ) / M else 0 := by
    intro e e'
    have h : ∀ ι : CubeDirection Λ M, conj (direction S ι e'.1 e'.2) = direction S ι e'.2 e'.1 := fun ι =>
      (Lib.Direction.isHermitian_direction S ι).apply e'.2 e'.1
    simp only [h]
    rw [sum_dir_mul S b hS hsymm]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · rintro rfl
      exact ⟨rfl, rfl⟩
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  have : ∀ e', ∑ ι : Dir M b, direction S ι.1 e.1 e.2 * a e * (conj (direction S ι.1 e'.1 e'.2) * conj (a e')) =
      if e' = e then (rootMatrix S b e.1.1 e.2.1 : ℂ) / M * (a e * conj (a e')) else 0 := by
    intro e'
    have h1 : ∀ ι : Dir M b, direction S ι.1 e.1 e.2 * a e * (conj (direction S ι.1 e'.1 e'.2) * conj (a e')) =
        (direction S ι.1 e.1 e.2 * conj (direction S ι.1 e'.1 e'.2)) * (a e * conj (a e')) := fun ι => by ring
    simp only [h1, ← Finset.sum_mul, hcov, ite_mul, zero_mul]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A contraction of one group of directions against blocks bounded on the support of `S_b`. -/
lemma norm_toLp_trace_le (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (htot : ∑ w, ∑ w', rootMatrix S b w w' ≤ 2) (hM : 0 < M) (K : Λ → Λ → Matrix (Fin M) (Fin M) ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hK : ∀ w w', rootMatrix S b w w' ≠ 0 → ‖K w' w‖ ≤ B) :
    ‖(WithLp.toLp 2 fun ι : Dir M b => ∑ w, ∑ w', (block (direction S ι.1) w w' * K w' w).trace :
      EuclideanSpace ℂ (Dir M b))‖ ≤ 2 * B := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have hrm : ∀ w w', 0 ≤ rootMatrix S b w w' := fun w w' => by
    cases b with
    | inl z => simp only [rootMatrix]; split_ifs <;> [exact hS _ _; exact le_rfl]
    | inr z => simp only [rootMatrix]; split_ifs <;> [exact hS _ _; exact le_rfl]
  have h1 : ∀ ι : Dir M b, ∑ w, ∑ w', (block (direction S ι.1) w w' * K w' w).trace =
      ∑ e : (Λ × Fin M) × (Λ × Fin M), direction S ι.1 e.1 e.2 * K e.2.1 e.1.1 e.2.2 e.1.2 := by
    intro ι
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, block, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  simp only [h1]
  rw [sum_norm_sq_dir S b hS hsymm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h2 : ∀ w, ∑ a : Fin M, ∑ q : Λ × Fin M, rootMatrix S b w q.1 / M * ‖K q.1 w q.2 a‖ ^ 2 ≤
      ∑ w', rootMatrix S b w w' * B ^ 2 := by
    intro w
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w' _ => ?_
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]
    by_cases h0 : rootMatrix S b w w' = 0
    · simp [h0]
    have h3 := (Lib.NormSq.sum_sum_norm_sq_le (K w' w)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hK w w' h0) 2) (Nat.cast_nonneg M))
    refine (mul_le_mul_of_nonneg_left h3 (div_nonneg (hrm _ _) (Nat.cast_nonneg M))).trans_eq ?_
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp
  refine (Finset.sum_le_sum fun w _ => h2 w).trans ?_
  simp only [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right htot (sq_nonneg B)).trans (by nlinarith [sq_nonneg B])

/-- The Gaussian contraction of the direction against the trace coefficient ((10.19)). -/
lemma contraction (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (J : Matrix Λ Λ ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u w w' : Λ) :
    ∑ ι : Dir M b, (-(J *ᵥ siteTraces (G * direction S ι.1 * G)) u) • block (direction S ι.1) w w' =
      -(((rootMatrix S b w w' : ℂ) / M * (M : ℂ)⁻¹) • ∑ v, J u v • (block G w v * block G v w')) := by
  ext a a'
  simp only [Matrix.sum_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, neg_inj]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have key : ∑ ι : Dir M b, siteTraces (G * direction S ι.1 * G) v * block (direction S ι.1) w w' a a' =
      (rootMatrix S b w w' : ℂ) / M * (M : ℂ)⁻¹ * (block G w v * block G v w') a a' := by
    have h1 : ∀ ι : Dir M b, siteTraces (G * direction S ι.1 * G) v * block (direction S ι.1) w w' a a' =
        (M : ℂ)⁻¹ * ∑ c : Fin M, ∑ t : Λ × Fin M, ∑ r : Λ × Fin M,
          G (v, c) r * G t (v, c) * (direction S ι.1 (w, a) (w', a') * direction S ι.1 r t) := by
      intro ι
      simp only [siteTraces, siteTrace, block, mul_assoc, Matrix.mul_apply (M := G * direction S ι.1),
        Matrix.mul_apply (M := G), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    simp only [h1, ← Finset.mul_sum]
    have h2 : ∑ ι : Dir M b, ∑ c : Fin M, ∑ t : Λ × Fin M, ∑ r : Λ × Fin M,
          G (v, c) r * G t (v, c) * (direction S ι.1 (w, a) (w', a') * direction S ι.1 r t) =
        ∑ c : Fin M, ∑ t : Λ × Fin M, ∑ r : Λ × Fin M,
          G (v, c) r * G t (v, c) *
            (if r = (w', a') ∧ t = (w, a) then (rootMatrix S b w w' : ℂ) / M else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, sum_dir_mul S b hS hsymm]
    rw [h2]
    simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Matrix.mul_apply, block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  calc ∑ ι : Dir M b, J u v * siteTraces (G * direction S ι.1 * G) v * block (direction S ι.1) w w' a a'
      = J u v * ∑ ι : Dir M b, siteTraces (G * direction S ι.1 * G) v * block (direction S ι.1) w w' a a' := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ι _ => mul_assoc _ _ _
    _ = _ := by
        rw [key]
        ring

end QD.M6Group
