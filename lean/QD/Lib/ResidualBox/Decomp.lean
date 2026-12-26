module

public import QD.Lib.ResidualBox.Cov

/-!
# Library: The residual drift as single drifts and cross terms

With `V'_ι = V_ι - τ diag(S g'_ι)`, the residual drift over `𝒮` is the two single drifts `𝒳(𝒲₁, G₂) + 𝒳(G₁, 𝒲₂)` plus, for each
direction of `𝒮`, the three products with at least one diagonal factor (§7.3, proof of Lemma 7.8).
-/

public section

open scoped Matrix

namespace QD.Lib.ResidualBox

section Bilinear

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_add_left (A B C : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes (A + B) C = twoRes A C + twoRes B C := by
  ext x y
  simp only [twoRes, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_add_right (A B C : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes A (B + C) = twoRes A B + twoRes A C := by
  ext x y
  simp only [twoRes, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_sub_left (A B C : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes (A - B) C = twoRes A C - twoRes B C := by
  ext x y
  simp only [twoRes, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_sub_right (A B C : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes A (B - C) = twoRes A B - twoRes A C := by
  ext x y
  simp only [twoRes, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_smul_left (c : ℂ) (A C : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes (c • A) C = c • twoRes A C := by
  ext x y
  simp only [twoRes, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_smul_right (c : ℂ) (A C : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes A (c • C) = c • twoRes A C := by
  ext x y
  simp only [twoRes, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_zero_left (C : Matrix (σ × Fin M) (σ × Fin M) ℂ) : twoRes 0 C = 0 := by
  ext x y
  simp [twoRes]

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_zero_right (C : Matrix (σ × Fin M) (σ × Fin M) ℂ) : twoRes C 0 = 0 := by
  ext x y
  simp [twoRes]

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_sum_left {ι : Type*} (s : Finset ι) (A : ι → Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (C : Matrix (σ × Fin M) (σ × Fin M) ℂ) : twoRes (∑ i ∈ s, A i) C = ∑ i ∈ s, twoRes (A i) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twoRes_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, twoRes_add_left, ih]

omit [Fintype σ] [DecidableEq σ] in
lemma twoRes_sum_right {ι : Type*} (s : Finset ι) (A : ι → Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (C : Matrix (σ × Fin M) (σ × Fin M) ℂ) : twoRes C (∑ i ∈ s, A i) = ∑ i ∈ s, twoRes C (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twoRes_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, twoRes_add_right, ih]

omit [DecidableEq σ] in
/-- The cross terms of one direction. -/
lemma twoRes_mod (c : ℂ) (G₁ G₂ V D₁ D₂ : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    twoRes (G₁ * (V - c • D₁) * G₁) (G₂ * (V - c • D₂) * G₂) - twoRes (G₁ * V * G₁) (G₂ * V * G₂) =
      -(c • twoRes (G₁ * V * G₁) (G₂ * D₂ * G₂)) - c • twoRes (G₁ * D₁ * G₁) (G₂ * V * G₂) +
        c ^ 2 • twoRes (G₁ * D₁ * G₁) (G₂ * D₂ * G₂) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, twoRes_sub_left, twoRes_sub_right,
    twoRes_smul_left, twoRes_smul_right]
  module

end Bilinear

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma siteTraces_add (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    siteTraces (A + B) = siteTraces A + siteTraces B := by
  ext x
  simp only [siteTraces, siteTrace, Matrix.add_apply, Finset.sum_add_distrib, mul_add, Pi.add_apply]

lemma siteTraces_zero : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  ext x
  simp [siteTraces, siteTrace]

lemma orbDiag_add (f g : Λ → ℂ) :
    (orbDiag (f + g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbDiag f + orbDiag g := by
  simp only [orbDiag, Pi.add_apply]
  exact (Matrix.diagonal_add _ _).symm

lemma orbDiag_zero : (orbDiag (0 : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  simp [orbDiag]

/-- `∑_{b ∈ 𝒮} Υ_b = Υ` over `𝒮`. -/
lemma sum_upsilon (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    ∑ b ∈ 𝒮, upsilon S s G b = M3.upsilonOn S s G 𝒮 := by
  classical
  set L : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun U =>
    ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ (traceSolve S s G *ᵥ siteTraces (G * U * G))) with hL
  have hadd : ∀ U U', L (U + U') = L U + L U' := by
    intro U U'
    simp only [hL, Matrix.mul_add, Matrix.add_mul, siteTraces_add, Matrix.mulVec_add, orbDiag_add, smul_add]
  have hzero : L 0 = 0 := by
    simp only [hL, Matrix.mul_zero, Matrix.zero_mul, siteTraces_zero, Matrix.mulVec_zero, orbDiag_zero, smul_zero]
  have hsum : ∀ t : Finset (Root Λ), L (∑ b ∈ t, upsilonZero S s G b) = ∑ b ∈ t, L (upsilonZero S s G b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hzero
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
  have e1 : ∀ b, upsilon S s G b = upsilonZero S s G b + L (upsilonZero S s G b) := fun b => rfl
  have e2 : M3.upsilonOn S s G 𝒮 = ∑ b ∈ 𝒮, upsilonZero S s G b + L (∑ b ∈ 𝒮, upsilonZero S s G b) := rfl
  rw [e2, hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => e1 b

/-- `∑_{b ∈ 𝒮} 𝒲_b = 𝒲` over `𝒮`. -/
lemma sum_rootDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    ∑ b ∈ 𝒮, rootDrift S s G b = M3.resolventDriftOn S s G 𝒮 := by
  simp only [rootDrift, M3.resolventDriftOn, ← sum_upsilon S s G 𝒮, Matrix.mul_sum, Matrix.sum_mul]

/-- The diagonal factor `diag(S g'_ι)` of a direction at a resolvent. -/
noncomputable abbrev diagF (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι))

/-- The residual drift as the two single drifts and the cross terms. -/
lemma residual_eq (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ))
    (h1 : M3.residualDrift S s G₁ G₂ 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b) :
    M3.residualDrift S s G₁ G₂ 𝒮 =
      twoRes (M3.resolventDriftOn S s G₁ 𝒮) G₂ + twoRes G₁ (M3.resolventDriftOn S s G₂ 𝒮) +
        ∑ k ∈ 𝒮.sigma (rootDirs (M := M)),
          (-(((1 - s : ℝ) : ℂ) • twoRes (G₁ * direction S k.2 * G₁) (G₂ * diagF S s G₂ k.2 * G₂)) -
            ((1 - s : ℝ) : ℂ) • twoRes (G₁ * diagF S s G₁ k.2 * G₁) (G₂ * direction S k.2 * G₂) +
            ((1 - s : ℝ) : ℂ) ^ 2 • twoRes (G₁ * diagF S s G₁ k.2 * G₁) (G₂ * diagF S s G₂ k.2 * G₂) :
            Matrix Λ Λ ℂ) := by
  rw [h1, Finset.sum_sigma]
  have e : ∀ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b = twoRes (rootDrift S s G₁ b) G₂ + twoRes G₁ (rootDrift S s G₂ b) +
      ∑ ι ∈ rootDirs b,
        (-(((1 - s : ℝ) : ℂ) • twoRes (G₁ * direction S ι * G₁) (G₂ * diagF S s G₂ ι * G₂)) -
          ((1 - s : ℝ) : ℂ) • twoRes (G₁ * diagF S s G₁ ι * G₁) (G₂ * direction S ι * G₂) +
          ((1 - s : ℝ) : ℂ) ^ 2 • twoRes (G₁ * diagF S s G₁ ι * G₁) (G₂ * diagF S s G₂ ι * G₂)) := by
    intro b _
    rw [pairRootDrift]
    congr 1
    exact Finset.sum_congr rfl fun ι _ => twoRes_mod _ G₁ G₂ _ _ _
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← twoRes_sum_left, ← twoRes_sum_right,
    sum_rootDrift, sum_rootDrift]

lemma transpose_twoRes (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : (twoRes A B)ᵀ = twoRes B A :=
  (Lib.twoRes_swap A B).symm

/-- Interchanging the two resolvents transposes the residual drift. -/
lemma residual_transpose (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x) (s : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    (M3.residualDrift S s G₁ G₂ 𝒮)ᵀ = M3.residualDrift S s G₂ G₁ 𝒮 := by
  have hC : ∀ b, (cplx (rootMatrix S b))ᵀ = cplx (rootMatrix S b) := by
    intro b
    ext x y
    simp [cplx, Lib.Direction.rootMatrix_symm S hsymm b x y]
  simp only [M3.residualDrift, M3.pairDriftOn, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_sum,
    transpose_twoRes, Matrix.transpose_mul, hC, Matrix.mul_assoc]
  rw [add_comm (twoRes G₂ _)]

end QD.Lib.ResidualBox
