module

public import QD.Lib.ContinuationMap
public import QD.Lib.ResidualAlgebra
public import QD.Lib.ModDirection
public import QD.Defs.M7.Continuation

/-!
# Lemma 11.3, Step 1: the drift of the pair `X = 𝒳(G₁, G₂)` as a generator

proof of Lemma 11.3: `Ψ_b` is the derivative of `X` in the root variation `u`, minus `X S_b X` (the change of the
continuation), plus half the sum over `ι ∈ 𝒜(b)` of the second derivatives of `X` in the directions `V_ι`.
-/

@[expose] public section

open scoped Matrix
open QD.Lib.ContinuationMap

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma rootDrift_conjTranspose (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) :
    rootDrift S s Gᴴ b = (rootDrift S s G b)ᴴ := by
  rw [rootDrift, rootDrift, upsilon_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- `Ψ_b` as the generator of the pair: `u`-derivative, minus `X S_b X`, plus half the second derivatives. -/
theorem pairRootDrift_eq (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (s : ℝ)
    (G₁ Ĝ₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) (U₁ U₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (D₁ D₂ : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h₁ : rootDrift S s G₁ b = U₁ + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, D₁ ι)
    (h₂ : rootDrift S s Ĝ₂ b = U₂ + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, D₂ ι) :
    let W₁ : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι =>
      -(G₁ * modDirection S s G₁ (direction S ι) * G₁)
    let W₂ : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι =>
      -(Ĝ₂ * modDirection S s Ĝ₂ (direction S ι) * Ĝ₂)
    pairRootDrift S s G₁ Ĝ₂ᴴ b = twoRes G₁ U₂ᴴ + twoRes U₁ Ĝ₂ᴴ -
        twoRes G₁ Ĝ₂ᴴ * cplx (rootMatrix S b) * twoRes G₁ Ĝ₂ᴴ +
      (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, (twoRes G₁ (D₂ ι)ᴴ + twoRes (W₁ ι) (W₂ ι)ᴴ +
        (twoRes (W₁ ι) (W₂ ι)ᴴ + twoRes (D₁ ι) Ĝ₂ᴴ)) := by
  intro W₁ W₂
  have hcross : ∀ ι : CubeDirection Λ M, twoRes (G₁ * modDirection S s G₁ (direction S ι) * G₁)
      (Ĝ₂ᴴ * modDirection S s Ĝ₂ᴴ (direction S ι) * Ĝ₂ᴴ) = twoRes (W₁ ι) (W₂ ι)ᴴ := fun ι => by
    rw [QD.Lib.modDirection_conjTranspose S s Ĝ₂ _ (QD.Lib.Direction.isHermitian_direction S ι).eq]
    simp only [W₁, W₂, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      QD.Lib.ResidualAlgebra.twoRes_neg_neg]
  have hsum := QD.Lib.ResidualAlgebra.sum_twoRes_direction (M := M) S hS hsymm b G₁ Ĝ₂ᴴ
  rw [pairRootDrift, rootDrift_conjTranspose, h₁, h₂, Finset.sum_sub_distrib, hsum]
  change twoRes (U₁ + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, D₁ ι) Ĝ₂ᴴ +
      twoRes G₁ (U₂ + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, D₂ ι)ᴴ +
      (∑ ι ∈ M7.directionSet b, twoRes (G₁ * modDirection S s G₁ (direction S ι) * G₁)
        (Ĝ₂ᴴ * modDirection S s Ĝ₂ᴴ (direction S ι) * Ĝ₂ᴴ) -
        twoRes G₁ Ĝ₂ᴴ * cplx (rootMatrix S b) * twoRes G₁ Ĝ₂ᴴ) = _
  simp only [hcross, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_trivial,
    ← twoResLin_apply, map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.sum_add_distrib, smul_add]
  module

end QD.ContinuationLocal
