module

public import QD.Proofs.Schatten.Tail
public import QD.Lib.OrbitalNorms
public import QD.Statements.M2.M2Schatten
public import QD.Defs.M4.Tests
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The derivative of the squared Schatten norm of the restricted weighted displacement (Step 4)

The map `Z ↦ ‖P Φ^{[k]}(Z) P'‖²_{2q}` is the squared Schatten norm of Lemma 6.7 composed with a linear map; its derivative at
`G` is `X ↦ Re Tr(∇^* P Φ^{[k]}(X) P')` with `‖∇‖₁ ≤ 2 rank^{1/2q} ‖P Φ^{[k]}(G) P'‖_{2q}` (proof of Lemma 8.18).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm QD.Lib.PersistShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDisplaceNorm_smul (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (c : ℝ) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (c • X) = c • orbDisplaceNorm γ k X := by
  ext p q
  simp only [QD.Lib.orbDisplaceNorm_apply, Matrix.smul_apply, Complex.real_smul]
  ring

/-- The restricted weighted displacement as a real linear map on `m → n → ℂ`. -/
noncomputable def restrictLin (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ)
    (γ : ℕ → ℝ) (k : Fin 3 → ℕ) :
    ((Λ × Fin M) → (Λ × Fin M) → ℂ) →ₗ[ℝ] ((Λ × Fin M) → (Λ × Fin M) → ℂ) where
  toFun Z := Matrix.of.symm (Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of Z) * Pr)
  map_add' X Y := by
    change Matrix.of.symm (Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of X + Matrix.of Y) * Pr) = _
    simp only [M4.weightedDisplaced, QD.Lib.orbDisplaceNorm_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c X := by
    change Matrix.of.symm (Pl * M4.weightedDisplaced S g₀ γ k (c • Matrix.of X) * Pr) = _
    simp only [M4.weightedDisplaced, orbDisplaceNorm_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- **The derivative** of `Z ↦ ‖P Φ(Z) P'‖²_{2q}`, from Lemma 6.7 (i). -/
lemma deriv_restrict (hMS : QD.M2Schatten.Stmt) {q : ℕ} (hq : 1 ≤ q)
    (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (Z₀ : (Λ × Fin M) → (Λ × Fin M) → ℂ) :
    ∃ Γ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      DifferentiableAt ℝ (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ =>
        schattenNorm (2 * q) (Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of Z) * Pr) ^ 2) Z₀ ∧
      (∀ X, fderiv ℝ (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ =>
        schattenNorm (2 * q) (Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of Z) * Pr) ^ 2) Z₀ X =
          (Γᴴ * (Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of X) * Pr)).trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of Z₀) * Pr).rank : ℝ) ^ (1 / (2 * q : ℝ)) *
        schattenNorm (2 * q) (Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of Z₀) * Pr) := by
  obtain ⟨C, -, hC⟩ := hMS
  have h1 := (hC q hq (Λ × Fin M) (Λ × Fin M)).1
  set T := restrictLin Pl Pr S g₀ γ k with hT
  obtain ⟨L, Γ, hL, hLΓ, -, hΓ⟩ := h1 (T Z₀)
  let Tc : ((Λ × Fin M) → (Λ × Fin M) → ℂ) →L[ℝ] ((Λ × Fin M) → (Λ × Fin M) → ℂ) := LinearMap.toContinuousLinearMap T
  have hTc : HasFDerivAt (fun Z => T Z) Tc Z₀ := Tc.hasFDerivAt
  have hcomp := hL.comp Z₀ hTc
  have efun : (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ =>
      schattenNorm (2 * q) (Pl * M4.weightedDisplaced S g₀ γ k (Matrix.of Z) * Pr) ^ 2) =
      (fun Z => schattenNorm (2 * q) (Matrix.of (T Z)) ^ 2) := rfl
  refine ⟨Γ, ?_, ?_, ?_⟩
  · rw [efun]
    exact hcomp.differentiableAt
  · intro X
    have hcomp' : HasFDerivAt (fun Z => schattenNorm (2 * q) (Matrix.of (T Z)) ^ 2) (L.comp Tc) Z₀ := hcomp
    rw [efun, hcomp'.fderiv, ContinuousLinearMap.comp_apply, hLΓ]
    rfl
  · exact hΓ

lemma rank_orbProjSet_le (Λ' : Finset (Fin 3 → ℤ)) :
    (orbProjSet M Λ' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).rank ≤ M * Λ'.card := by
  classical
  rw [orbProjSet, rank_diagonal]
  have hinj : Function.Injective (fun p : {p : Λ × Fin M // (if p.1.1 ∈ Λ' then (1 : ℂ) else 0) ≠ 0} =>
      ((⟨p.1.1.1, by
        by_contra h
        exact p.2 (by simp [h])⟩ : Λ'), p.1.2)) := by
    intro p p' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)
  refine (Fintype.card_le_of_injective _ hinj).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]

/-- The rank of a matrix restricted on one side to the sites of `Λ'`. -/
lemma rank_restrict_le (Λ' : Finset (Fin 3 → ℤ)) (left : Bool) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ((if left then orbProjSet M Λ' else 1) * X * (if left then 1 else orbProjSet M Λ')).rank ≤ M * Λ'.card := by
  cases left
  · simp only [Bool.false_eq_true, ite_false, Matrix.one_mul]
    exact (rank_mul_le_right _ _).trans (rank_orbProjSet_le Λ')
  · simp only [ite_true, Matrix.mul_one]
    exact (rank_mul_le_left _ _).trans (rank_orbProjSet_le Λ')

/-- The unnormalized weighted displacement is `γ_{|k|}` times the normalized one. -/
lemma weightedDisplaced_one (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {γ : ℕ → ℝ} (k : Fin 3 → ℕ)
    (hγ : γ (multiIndexAbs k) ≠ 0) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M4.weightedDisplaced S g₀ (fun _ => 1) k X = ((γ (multiIndexAbs k) : ℝ) : ℂ) • M4.weightedDisplaced S g₀ γ k X := by
  have h : orbDisplaceNorm (fun _ => 1) k X = ((γ (multiIndexAbs k) : ℝ) : ℂ) • orbDisplaceNorm γ k X := by
    ext p r
    simp only [QD.Lib.orbDisplaceNorm_apply, Matrix.smul_apply, smul_eq_mul]
    have : (γ (multiIndexAbs k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
    field_simp
    simp
  simp only [M4.weightedDisplaced, h, Matrix.mul_smul, Matrix.smul_mul]

/-- The operator norm of the restricted weighted displacement. -/
lemma norm_restrict_le (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {R : ℝ} (hR : 0 ≤ R) (hW : ∀ x, M4.weightField S g₀ x ≤ R)
    (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (Λ' : Finset (Fin 3 → ℤ)) (left : Bool) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖(if left then orbProjSet M Λ' else 1) * M4.weightedDisplaced S g₀ γ k X * (if left then 1 else orbProjSet M Λ')‖ ≤
      R * ‖orbDisplaceNorm γ k X‖ := by
  have hP : ∀ b : Bool, ‖(if b then orbProjSet M Λ' else (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))‖ ≤ 1 := by
    intro b
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact QD.Lib.norm_diagonal_le zero_le_one fun _ => by simp
    · exact norm_orbProjSet_le Λ'
  have hP' : ∀ b : Bool, ‖(if b then 1 else orbProjSet M Λ' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 1 := by
    intro b
    cases b
    · exact norm_orbProjSet_le Λ'
    · simp only [ite_true]
      exact QD.Lib.norm_diagonal_le zero_le_one fun _ => by simp
  have hwh := norm_whalf_le (M := M) hW
  have e : M4.weightedDisplaced S g₀ γ k X = whalf (M4.weightField S g₀) * orbDisplaceNorm γ k X *
      whalf (M4.weightField S g₀) := rfl
  rw [e]
  calc _ ≤ ‖(if left then orbProjSet M Λ' else 1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) *
        (whalf (M4.weightField S g₀) * orbDisplaceNorm γ k X * whalf (M4.weightField S g₀))‖ *
        ‖(if left then 1 else orbProjSet M Λ' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ := norm_mul_le _ _
    _ ≤ (1 * (√R * ‖orbDisplaceNorm γ k X‖ * √R)) * 1 := by
        refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (hP left) ?_ (norm_nonneg _) zero_le_one)) (hP' left)
          (norm_nonneg _) (by positivity)
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) hwh (norm_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right hwh (norm_nonneg _)
    _ = R * ‖orbDisplaceNorm γ k X‖ := by
        rw [one_mul, mul_one, mul_comm (√R), mul_assoc, Real.mul_self_sqrt hR]
        ring

end QD.Schatten
