module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Lib.Direction
public import QD.Lib.ModDirection
public import QD.Lib.ContinuationMap
public import QD.Lib.ResidualAlgebra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebra of the pair coefficients (Lemma 6.2)

The covariance contraction `∑_{ι ∈ b} 𝒳(G₁ V_ι G₁, G₂ V_ι G₂) = X S_b X` and the two drifts. (The adjoint coefficients and `𝒳`
as a bilinear map are in `QD.Lib.ContinuationMap`.)
-/

public section

open scoped Matrix ComplexConjugate
open QD.Lib QD.Lib.Direction QD.Lib.ContinuationMap QD.Lib.ResidualAlgebra

namespace QD.M2Continuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (s : ℝ)

/-! ### The covariance contraction -/

lemma twoRes_eq_trace (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    twoRes A B x y = (M : ℂ)⁻¹ * (siteProj M x * A * siteProj M y * B).trace := by
  change (M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * B (y, b) (x, a) = _
  congr 1
  have h : ∀ p : Λ × Fin M, (siteProj M x * A * siteProj M y * B) p p =
      if p.1 = x then ∑ b, A p (y, b) * B (y, b) p else 0 := by
    intro p
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
      zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs <;> simp
  simp only [Matrix.trace, Matrix.diag_apply, h]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma trace_orbDiag_mul (h : Λ → ℂ) (C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (orbDiag h * C).trace = ∑ z, h z * ∑ a, C (z, a) (z, a) := by
  simp only [Matrix.trace, Matrix.diag_apply, orbDiag, Matrix.diagonal_mul]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

/-- `∑_{ι ∈ b} 𝒳(G₁ V_ι G₁, G₂ V_ι G₂) = X S_b X`, from the first contraction of (6.2). -/
lemma sum_twoRes_direction (hM : 1 ≤ M) (r : Root Λ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hcov : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ∑ ι : CubeDirection Λ M with ι.root = r, direction S ι * Z * direction S ι =
        orbDiag (cplx (rootMatrix S r) *ᵥ siteTraces Z)) :
    ∑ ι : CubeDirection Λ M with ι.root = r,
        twoRes (G₁ * direction S ι * G₁) (G₂ * direction S ι * G₂) =
      twoRes G₁ G₂ * cplx (rootMatrix S r) * twoRes G₁ G₂ := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  ext x y
  have hcyc : ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (siteProj M x * (G₁ * V * G₁) * siteProj M y * (G₂ * V * G₂)).trace =
        (V * (G₁ * siteProj M y * G₂) * V * (G₂ * siteProj M x * G₁)).trace := by
    intro V
    have e1 : siteProj M x * (G₁ * V * G₁) * siteProj M y * (G₂ * V * G₂) =
        (siteProj M x * G₁) * (V * G₁ * siteProj M y * G₂ * V * G₂) := by
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hz : ∀ z, siteTraces (G₁ * siteProj M y * G₂) z = twoRes G₁ G₂ z y := by
    intro z
    change (M : ℂ)⁻¹ * ∑ a, (G₁ * siteProj M y * G₂) (z, a) (z, a) =
      (M : ℂ)⁻¹ * ∑ a, ∑ b, G₁ (z, a) (y, b) * G₂ (y, b) (z, a)
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [siteProj, Matrix.mul_diagonal, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hx : ∀ z, ∑ a, (G₂ * siteProj M x * G₁) (z, a) (z, a) = (M : ℂ) * twoRes G₁ G₂ x z := by
    intro z
    change _ = (M : ℂ) * ((M : ℂ)⁻¹ * ∑ a, ∑ b, G₁ (x, a) (z, b) * G₂ (z, b) (x, a))
    rw [mul_inv_cancel_left₀ hM0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [siteProj, Matrix.mul_diagonal, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [Matrix.sum_apply]
  simp only [twoRes_eq_trace (G₁ * _ * G₁), hcyc]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hcov, trace_orbDiag_mul, Matrix.mul_assoc (twoRes G₁ G₂),
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hmv : (cplx (rootMatrix S r) *ᵥ siteTraces (G₁ * siteProj M y * G₂)) z =
      (cplx (rootMatrix S r) * twoRes G₁ G₂) z y := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hz]
  rw [hmv, hx]
  field_simp

/-! ### The two drifts -/

/-- The drift of `X` is the product rule applied to the two drifts of the resolvents. -/
lemma pairDrift_eq (hM : 1 ≤ M) (G₁ G₂ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hcov : ∀ (r : Root Λ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      ∑ ι : CubeDirection Λ M with ι.root = r, direction S ι * Z * direction S ι =
        orbDiag (cplx (rootMatrix S r) *ᵥ siteTraces Z)) :
    ∑ r : Root Λ, (twoRes G₁ G₂ * cplx (rootMatrix S r) * twoRes G₁ G₂ + pairRootDrift S s G₁ G₂ r) +
        (twoRes (inputDrift S s G₁ H) G₂ + twoRes G₁ (inputDrift S s G₂ H)) =
      twoRes (resolventDrift S s G₁ + inputDrift S s G₁ H) G₂ +
        twoRes G₁ (resolventDrift S s G₂ + inputDrift S s G₂ H) +
        ∑ ι : CubeDirection Λ M, twoRes (resolventNoise S s G₁ ι) (resolventNoise S s G₂ ι) := by
  have hroot : ∀ r : Root Λ, twoRes G₁ G₂ * cplx (rootMatrix S r) * twoRes G₁ G₂ + pairRootDrift S s G₁ G₂ r =
      twoRes (rootDrift S s G₁ r) G₂ + twoRes G₁ (rootDrift S s G₂ r) +
        ∑ ι : CubeDirection Λ M with ι.root = r, twoRes (resolventNoise S s G₁ ι) (resolventNoise S s G₂ ι) := by
    intro r
    rw [pairRootDrift, ← sum_twoRes_direction S hM r G₁ G₂ (hcov r), Finset.sum_sub_distrib]
    simp only [resolventNoise, twoRes_neg_neg]
    abel
  have hd : ∀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, resolventDrift S s G = ∑ r : Root Λ, rootDrift S s G r := by
    intro G
    simp only [resolventDrift, rootDrift, Finset.mul_sum, Finset.sum_mul]
  have h1 : twoRes (∑ r : Root Λ, rootDrift S s G₁ r) G₂ = ∑ r : Root Λ, twoRes (rootDrift S s G₁ r) G₂ :=
    twoRes_sum_left _ _ _
  have h2 : twoRes G₁ (∑ r : Root Λ, rootDrift S s G₂ r) = ∑ r : Root Λ, twoRes G₁ (rootDrift S s G₂ r) :=
    twoRes_sum_right _ _ _
  have h3 : ∀ A B C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, twoRes (A + B) C = twoRes A C + twoRes B C :=
by
    intro A B C
    simpa only [LinearMap.flip_apply, twoResLin_apply] using map_add ((twoResLin (Λ := Λ) (M := M)).flip C) A B
  have h4 : ∀ A B C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, twoRes A (B + C) = twoRes A B + twoRes A C :=
by
    intro A B C
    simpa only [twoResLin_apply] using map_add (twoResLin A) B C
  simp only [hroot, Finset.sum_add_distrib, hd, h3, h4, h1, h2,
    Finset.sum_fiberwise Finset.univ (fun ι : CubeDirection Λ M => ι.root)
      (fun ι => twoRes (resolventNoise S s G₁ ι) (resolventNoise S s G₂ ι))]
  abel

/-- The drift of `𝒴`: the second-order terms, and `-𝓡XSX𝓡'` cancels `∑_b 𝓡XS_bX𝓡'`. -/
lemma contDrift_eq (δ : ℂ) (X R R' Sc inX : Matrix Λ Λ ℂ) (Sr Ψ : Root Λ → Matrix Λ Λ ℂ)
    (N : CubeDirection Λ M → Matrix Λ Λ ℂ) (hS : ∑ r, Sr r = Sc) (hR : R * X = X * R') :
    ∑ r : Root Λ, R * (Ψ r + δ • ∑ ι : CubeDirection Λ M with ι.root = r, N ι * Sc * R * N ι) * R' + R * inX * R' =
      (R * (∑ r : Root Λ, (X * Sr r * X + Ψ r) + inX) * R' - R * X * Sc * R * X) +
        δ • ∑ ι : CubeDirection Λ M, R * N ι * Sc * R * N ι * R' := by
  have hX : ∑ r : Root Λ, X * Sr r * X = X * Sc * X := by
    rw [← hS, Finset.mul_sum, Finset.sum_mul]
  have hc : R * (X * Sc * X) * R' = R * X * Sc * R * X := by
    simp only [Matrix.mul_assoc, ← hR]
  rw [Finset.sum_add_distrib, hX]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib,
    Matrix.mul_sum, Matrix.sum_mul, hc, ← Finset.smul_sum,
    Finset.sum_fiberwise Finset.univ (fun ι : CubeDirection Λ M => ι.root)]
  simp only [Matrix.mul_assoc]
  abel

end QD.M2Continuation
