module

public import QD.Defs.M3.Drift
public import QD.Lib.Direction

/-!
# Library: the residual drift of the two-resolvent matrix is the sum of the root drifts (§7)

The drift of the trace field is linear in `Υ⁰`, so the drift of a resolvent over a set of roots is the sum of the root drifts. The
product of the two uncorrected noise terms `-G V_ι G`, summed over `ι ∈ 𝗋`, is `X S_𝗋 X`. Hence
`∑_{b ∈ 𝒮} Ψ_b = X_res` over `𝒮` (§7.3).
-/

public section

open scoped Matrix
open QD.Lib.Direction

namespace QD.Lib.ResidualAlgebra

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma twoRes_sum_left {κ : Type*} (s : Finset κ) (Z : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes (∑ i ∈ s, Z i) Z' = ∑ i ∈ s, twoRes (Z i) Z' := by
  ext x y
  simp only [twoRes, Matrix.sum_apply, Finset.sum_mul]
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma twoRes_sum_right {κ : Type*} (s : Finset κ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Z' : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Z (∑ i ∈ s, Z' i) = ∑ i ∈ s, twoRes Z (Z' i) := by
  ext x y
  simp only [twoRes, Matrix.sum_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma twoRes_neg_neg (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes (-Z) (-Z') = twoRes Z Z' := by
  ext x y
  simp [twoRes]

lemma siteTraces_sum {κ : Type*} (s : Finset κ) (Z : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    siteTraces (∑ i ∈ s, Z i) = ∑ i ∈ s, siteTraces (Z i) := by
  funext x
  simp only [siteTraces, siteTrace, Matrix.sum_apply, Finset.sum_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]

lemma orbDiag_sum {κ : Type*} (s : Finset κ) (f : κ → Λ → ℂ) :
    (orbDiag (∑ i ∈ s, f i) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ∑ i ∈ s, orbDiag (f i) := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [orbDiag, Matrix.sum_apply]
  · simp [orbDiag, Matrix.sum_apply, h]

/-- The drifts of the trace field at the roots of `𝒮` sum to its drift over `𝒮`. -/
lemma sum_rootTraceDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    ∑ b ∈ 𝒮, rootTraceDrift S s G b = M3.traceDriftOn S s G 𝒮 := by
  simp only [M3.traceDriftOn, M3.upsilonZeroOn, rootTraceDrift, Matrix.mul_sum, Matrix.sum_mul, siteTraces_sum,
    Matrix.mulVec_sum]

lemma resolventDriftOn_eq_sum (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (𝒮 : Finset (Root Λ)) : M3.resolventDriftOn S s G 𝒮 = ∑ b ∈ 𝒮, rootDrift S s G b := by
  have h : M3.upsilonOn S s G 𝒮 = ∑ b ∈ 𝒮, upsilon S s G b := by
    simp only [M3.upsilonOn, M3.traceDriftOn, M3.upsilonZeroOn, upsilon, rootTraceDrift, Matrix.mul_sum,
      Matrix.sum_mul, siteTraces_sum, Matrix.mulVec_sum, orbDiag_sum, Finset.smul_sum, Finset.sum_add_distrib]
  simp only [M3.resolventDriftOn, h, rootDrift, Matrix.mul_sum, Matrix.sum_mul]

/-- The product of the two uncorrected noise terms, summed over the directions of a root. -/
lemma sum_twoRes_direction (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (b : Root Λ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (∑ ι : CubeDirection Λ M with ι.root = b,
        twoRes (G₁ * direction S ι * G₁) (G₂ * direction S ι * G₂)) =
      twoRes G₁ G₂ * cplx (rootMatrix S b) * twoRes G₁ G₂ := by
  ext x y
  have hentry : ∀ (A V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (i j : Λ × Fin M),
      (A * V * A) i j = ∑ r, ∑ t, A i r * V r t * A t j := by
    intro A V i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have key : ∀ i j : Λ × Fin M,
      (∑ ι : CubeDirection Λ M with ι.root = b,
          (G₁ * direction S ι * G₁) i j * (G₂ * direction S ι * G₂) j i) =
        ∑ r : Λ × Fin M, ∑ t : Λ × Fin M,
          (M : ℂ)⁻¹ * (rootMatrix S b r.1 t.1 : ℂ) * (G₁ i r * G₂ r i) * (G₁ t j * G₂ j t) := by
    intro i j
    have h1 : ∀ ι : CubeDirection Λ M, (G₁ * direction S ι * G₁) i j * (G₂ * direction S ι * G₂) j i =
        ∑ r, ∑ t, ∑ u, ∑ v, G₁ i r * G₁ t j * G₂ j u * G₂ v i * (direction S ι r t * direction S ι u v) := by
      intro ι
      rw [hentry, hentry, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2 : (∑ ι : CubeDirection Λ M with ι.root = b, ∑ u, ∑ v,
          G₁ i r * G₁ t j * G₂ j u * G₂ v i * (direction S ι r t * direction S ι u v)) =
        ∑ u, ∑ v, G₁ i r * G₁ t j * G₂ j u * G₂ v i *
          ∑ ι : CubeDirection Λ M with ι.root = b, direction S ι r t * direction S ι u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    rw [h2]
    simp only [sum_direction_mul S hS hsymm, ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hR : (twoRes G₁ G₂ * cplx (rootMatrix S b) * twoRes G₁ G₂) x y =
      ∑ p, ∑ q, twoRes G₁ G₂ x p * (rootMatrix S b p q : ℂ) * twoRes G₁ G₂ q y := by
    simp only [Matrix.mul_apply, Finset.sum_mul, cplx, Matrix.map_apply]
    exact Finset.sum_comm
  have hL : (∑ ι : CubeDirection Λ M with ι.root = b,
        twoRes (G₁ * direction S ι * G₁) (G₂ * direction S ι * G₂)) x y =
      (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ c : Fin M, ∑ ι : CubeDirection Λ M with ι.root = b,
        (G₁ * direction S ι * G₁) (x, a) (y, c) * (G₂ * direction S ι * G₂) (y, c) (x, a) := by
    simp only [Matrix.sum_apply, twoRes]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hL, hR]
  simp only [key, Fintype.sum_prod_type, twoRes, Finset.mul_sum, Finset.sum_mul]
  -- reorder `a c p e q f` into `p q f c e a`
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun (a, c, p, e, q, f) => (p, q, f, c, a, e)
      invFun := fun (p, q, f, c, a, e) => (a, c, p, e, q, f)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun w => ?_
  simp only [Equiv.coe_fn_mk]
  ring

/-- The root drifts `Ψ_b` of `X = 𝒳(G₁, G₂)` over `𝒮` sum to the residual drift over `𝒮`. -/
lemma sum_pairRootDrift (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (s : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b = M3.residualDrift S s G₁ G₂ 𝒮 := by
  symm
  simp only [M3.residualDrift, M3.pairDriftOn, resolventDriftOn_eq_sum, twoRes_sum_left, twoRes_sum_right,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pairRootDrift, resolventNoise, twoRes_neg_neg, Finset.sum_sub_distrib,
    sum_twoRes_direction S hS hsymm]
  abel

end QD.Lib.ResidualAlgebra
