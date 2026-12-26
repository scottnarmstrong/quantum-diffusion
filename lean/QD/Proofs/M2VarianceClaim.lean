module

public import QD.Statements.M2.M2Interp
public import QD.Statements.M2.M2VarianceClaim
public import QD.Lib.FamilyVariance

/-!
# Proof of the claim `M2VarianceClaim` (§6.4)

`√𝒱(B)` is the larger of the norms of the row and column concatenations. The bounds for products follow by writing the row of
`Z B Z'` and the sum `∑ B Z B'` as products with the block diagonal of copies of a matrix; the displacement bound is
Lemma 6.4 applied to both concatenations.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M2VarianceClaim

open QD.Lib.FamilyVariance

variable {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
/-- An isometry has norm at most one. -/
lemma norm_le_one_of_isometry (P : Matrix m n ℂ) (h : Pᴴ * P = 1) : ‖P‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
  rw [← h, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  nlinarith [norm_nonneg P]

/-- The selection of the directions of `D` has norm at most one. -/
lemma norm_select_le (D : Finset ι) (a : Type*) [Fintype a] [DecidableEq a] :
    ‖(1 : Matrix (ι × a) (ι × a) ℂ).submatrix id (fun x : D × a => ((x.1 : ι), x.2))‖ ≤ 1 := by
  refine norm_le_one_of_isometry _ ?_
  have hf : Function.Injective fun x : D × a => ((x.1 : ι), x.2) := fun x y h =>
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul, Matrix.submatrix_one _ hf]

/-- Restriction to a subset of directions decreases the variance. -/
lemma familyVariance_restrict_le (B : ι → Matrix m n ℂ) (D : Finset ι) :
    familyVariance (fun i : D => B i) ≤ familyVariance B := by
  rw [← Real.sqrt_le_sqrt_iff (familyVariance_nonneg _), sqrt_familyVariance, sqrt_familyVariance]
  refine max_le_max ?_ ?_
  · have e : row (fun i : D => B i) = row B *
        (1 : Matrix (ι × n) (ι × n) ℂ).submatrix id (fun x : D × n => ((x.1 : ι), x.2)) := by
      ext p x
      rw [Matrix.mul_apply]
      simp [row, Matrix.one_apply]
    rw [e]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_select_le D n))
  · have e : col (fun i : D => B i) =
        ((1 : Matrix (ι × m) (ι × m) ℂ).submatrix id (fun x : D × m => ((x.1 : ι), x.2)))ᴴ * col B := by
      ext x q
      rw [Matrix.mul_apply]
      simp [col, Matrix.one_apply, apply_ite (star : ℂ → ℂ)]
    rw [e]
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_select_le D m

omit [DecidableEq ι] in
lemma familyVariance_conjTranspose (B : ι → Matrix m n ℂ) : familyVariance (fun i => (B i)ᴴ) = familyVariance B := by
  unfold familyVariance
  simp only [Matrix.conjTranspose_conjTranspose]
  exact max_comm _ _

omit [DecidableEq ι] in
lemma familyVariance_map_conj (B : ι → Matrix m n ℂ) :
    familyVariance (fun i => (B i).map conj) = familyVariance B := by
  have e : (fun i => (B i).map conj) = fun i => ((B i)ᵀ)ᴴ := by
    funext i
    rfl
  rw [e, familyVariance_conjTranspose (fun i => (B i)ᵀ), familyVariance_transpose]

/-- The displacement of a family by the monomial of order `j`. -/
@[expose] def displaced (B : ι → Matrix m n ℂ) (π₁ : m → Fin 3 → ℤ) (π₂ : n → Fin 3 → ℤ) (j : Fin 3 → ℕ) (i : ι) :
    Matrix m n ℂ :=
  Matrix.of fun a r => (displacementMonomial j (π₁ a - π₂ r) : ℂ) * B i a r

/-- Interpolation for `𝒱^{1/2}`, from interpolation for both concatenations. -/
lemma sqrt_familyVariance_displace_le (B : ι → Matrix m n ℂ) (π₁ : m → Fin 3 → ℤ) (π₂ : n → Fin 3 → ℤ)
    {q : ℕ} {k : Fin 3 → ℕ} {C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hkq : multiIndexAbs k < q)
    (hR : ∀ Z : Matrix m (ι × n) ℂ,
      ‖Matrix.of fun p r => (displacementMonomial k (π₁ p - π₂ r.2) : ℂ) * Z p r‖ ≤
        C * ‖Z‖ ^ (1 - (multiIndexAbs k : ℝ) / q) *
          (max (max ‖Matrix.of fun p r => (displacementMonomial (Pi.single 0 q) (π₁ p - π₂ r.2) : ℂ) * Z p r‖
                    ‖Matrix.of fun p r => (displacementMonomial (Pi.single 1 q) (π₁ p - π₂ r.2) : ℂ) * Z p r‖)
                ‖Matrix.of fun p r => (displacementMonomial (Pi.single 2 q) (π₁ p - π₂ r.2) : ℂ) * Z p r‖) ^
            ((multiIndexAbs k : ℝ) / q))
    (hK : ∀ Z : Matrix (ι × m) n ℂ,
      ‖Matrix.of fun p r => (displacementMonomial k (π₁ p.2 - π₂ r) : ℂ) * Z p r‖ ≤
        C * ‖Z‖ ^ (1 - (multiIndexAbs k : ℝ) / q) *
          (max (max ‖Matrix.of fun p r => (displacementMonomial (Pi.single 0 q) (π₁ p.2 - π₂ r) : ℂ) * Z p r‖
                    ‖Matrix.of fun p r => (displacementMonomial (Pi.single 1 q) (π₁ p.2 - π₂ r) : ℂ) * Z p r‖)
                ‖Matrix.of fun p r => (displacementMonomial (Pi.single 2 q) (π₁ p.2 - π₂ r) : ℂ) * Z p r‖) ^
            ((multiIndexAbs k : ℝ) / q)) :
    √(familyVariance (displaced B π₁ π₂ k)) ≤
      C * √(familyVariance B) ^ (1 - (multiIndexAbs k : ℝ) / q) *
        (max (max (√(familyVariance (displaced B π₁ π₂ (Pi.single 0 q))))
            (√(familyVariance (displaced B π₁ π₂ (Pi.single 1 q)))))
          (√(familyVariance (displaced B π₁ π₂ (Pi.single 2 q))))) ^ ((multiIndexAbs k : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hθ0 : 0 ≤ (multiIndexAbs k : ℝ) / q := by positivity
  have hθ1 : 0 ≤ 1 - (multiIndexAbs k : ℝ) / q := by
    rw [sub_nonneg, div_le_one hq0]
    exact_mod_cast hkq.le
  have hrow : ∀ X : ι → Matrix m n ℂ, ‖row X‖ ≤ √(familyVariance X) := fun X =>
    (le_max_left _ _).trans_eq (sqrt_familyVariance X).symm
  have hcol : ∀ X : ι → Matrix m n ℂ, ‖col X‖ ≤ √(familyVariance X) := fun X =>
    (le_max_right _ _).trans_eq (sqrt_familyVariance X).symm
  have mono : ∀ a a₀ a₁ a₂ b b₀ b₁ b₂ : ℝ, 0 ≤ a → a ≤ b → 0 ≤ a₀ → a₀ ≤ b₀ → a₁ ≤ b₁ → a₂ ≤ b₂ →
      C * a ^ (1 - (multiIndexAbs k : ℝ) / q) * (max (max a₀ a₁) a₂) ^ ((multiIndexAbs k : ℝ) / q) ≤
        C * b ^ (1 - (multiIndexAbs k : ℝ) / q) * (max (max b₀ b₁) b₂) ^ ((multiIndexAbs k : ℝ) / q) := by
    intro a a₀ a₁ a₂ b b₀ b₁ b₂ ha ha' h0 h0' h1' h2'
    have hm : 0 ≤ max (max a₀ a₁) a₂ := le_max_of_le_left (le_max_of_le_left h0)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha ha' hθ1) hC)
      (Real.rpow_le_rpow hm (max_le_max (max_le_max h0' h1') h2') hθ0) (Real.rpow_nonneg hm _)
      (mul_nonneg hC (Real.rpow_nonneg (ha.trans ha') _))
  rw [sqrt_familyVariance (displaced B π₁ π₂ k)]
  refine max_le ?_ ?_
  · exact (hR (row B)).trans (mono _ _ _ _ _ _ _ _ (norm_nonneg _) (hrow B) (norm_nonneg _)
      (hrow (displaced B π₁ π₂ (Pi.single 0 q))) (hrow (displaced B π₁ π₂ (Pi.single 1 q)))
      (hrow (displaced B π₁ π₂ (Pi.single 2 q))))
  · exact (hK (col B)).trans (mono _ _ _ _ _ _ _ _ (norm_nonneg _) (hcol B) (norm_nonneg _)
      (hcol (displaced B π₁ π₂ (Pi.single 0 q))) (hcol (displaced B π₁ π₂ (Pi.single 1 q)))
      (hcol (displaced B π₁ π₂ (Pi.single 2 q))))

end QD.M2VarianceClaim

open QD QD.M2VarianceClaim QD.Lib.FamilyVariance in
theorem QD.M2VarianceClaim.proof : QD.M2Interp.Stmt → QD.M2VarianceClaim.Stmt := by
  intro hinterp
  refine ⟨fun ι m n _ _ _ _ _ _ B => ?_, fun q hq => ?_⟩
  · exact ⟨sqrt_familyVariance B, familyVariance_restrict_le B, familyVariance_transpose B,
      familyVariance_map_conj B, familyVariance_conjTranspose B,
      fun m' n' _ _ _ _ Z Z' => sqrt_familyVariance_mul_le B Z Z', fun n' p _ _ _ _ Z B' => norm_sum_mul_le B Z B'⟩
  obtain ⟨C, hC, H⟩ := hinterp q hq
  refine ⟨C, hC, fun ι m n _ _ _ _ _ _ B π₁ π₂ k hk hkq => ?_⟩
  exact sqrt_familyVariance_displace_le B π₁ π₂ hq hC.le hkq
    (fun Z => (H m (ι × n) π₁ (fun x => π₂ x.2) Z).1 k hk hkq)
    (fun Z => (H (ι × m) n (fun x => π₁ x.2) π₂ Z).1 k hk hkq)
