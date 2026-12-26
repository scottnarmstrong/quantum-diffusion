module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import QD.Lib.DirectionContraction
public import QD.Lib.ResidualAlgebra
public import QD.Lib.ContinuationMap
public import QD.Lib.Approx

/-!
# The generator `∂_r + ½ ∑_{ι ∈ b} ∂²_{V_ι}` gives the drifts of the root `b`

proof of Lemma 6.3: "Thus the drifts of `g` and `G` are `f_b^dr` and `𝒲_b`, and the drift of `𝒴` is exactly the
summand of `b` in (6.9)." The derivatives of the family at the given data are written out; here they are summed.
-/

public section

open scoped Matrix

namespace QD.M2Cancellation

open QD.Lib.ResidualAlgebra

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (S : Matrix Λ Λ ℝ) (t : ℝ) (b : Root Λ)

lemma half_smul_two_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : (1 / 2 : ℝ) • (2 : ℝ) • x = x := by
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- `G Υ⁰_b G` as the sum of the products of the modified directions minus the unmodified quadratic product. -/
lemma sandwich_upsilonZero (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    G * upsilonZero S t G b * G =
      (∑ ι : CubeDirection Λ M with ι.root = b,
          G * modDirection S t G (direction S ι) * G * modDirection S t G (direction S ι) * G) -
        G * orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces G) * G := by
  rw [← QD.Lib.DirectionContraction.sum_direction_mul_mul S hS hsymm b G]
  simp only [upsilonZero, Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

/-- The drift of the trace field at the root `b`. -/
lemma traceDrift_generator (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    -(traceSolve S t G *ᵥ siteTraces (G * orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces G) * G)) +
        (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = b, traceSolve S t G *ᵥ ((2 : ℝ) •
          siteTraces (G * modDirection S t G (direction S ι) * G * modDirection S t G (direction S ι) * G)) =
      rootTraceDrift S t G b := by
  simp only [Matrix.mulVec_smul, ← Finset.smul_sum, half_smul_two_smul]
  rw [rootTraceDrift, sandwich_upsilonZero S t b hS hsymm, QD.Lib.Approx.siteTraces_sub', siteTraces_sum, Matrix.mulVec_sub,
    Matrix.mulVec_sum]
  abel

/-- The drift of the shifted resolvent at the root `b`. -/
lemma resolventDrift_generator (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (d : Λ → ℂ) (E : CubeDirection Λ M → Λ → ℂ)
    (hde : d + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = b, E ι = rootTraceDrift S t G b) :
    -(G * (orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces G) - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ d)) * G) +
        (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = b,
          ((2 : ℝ) • (G * modDirection S t G (direction S ι) * G * modDirection S t G (direction S ι) * G) +
            ((1 - t : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ E ι) * G)) =
      rootDrift S t G b := by
  have hsum : (∑ ι : CubeDirection Λ M with ι.root = b, G * orbDiag (cplx S *ᵥ E ι) * G) =
      G * orbDiag (cplx S *ᵥ ∑ ι : CubeDirection Λ M with ι.root = b, E ι) * G := by
    rw [Matrix.mulVec_sum, orbDiag_sum, Matrix.mul_sum, Matrix.sum_mul]
  have hD : (orbDiag (cplx S *ᵥ rootTraceDrift S t G b) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      orbDiag (cplx S *ᵥ d) +
        (1 / 2 : ℝ) • orbDiag (cplx S *ᵥ ∑ ι : CubeDirection Λ M with ι.root = b, E ι) := by
    have h : ∀ f g : Λ → ℂ, (orbDiag (cplx S *ᵥ (f + (1 / 2 : ℝ) • g)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
        orbDiag (cplx S *ᵥ f) + (1 / 2 : ℝ) • orbDiag (cplx S *ᵥ g) := by
      intro f g
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, orbDiag, orbDiag, orbDiag, ← Matrix.diagonal_smul,
        Matrix.diagonal_add]
      rfl
    rw [← hde, h]
  have hW : rootDrift S t G b = G * upsilonZero S t G b * G +
      ((1 - t : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ rootTraceDrift S t G b) * G) := by
    rw [rootDrift, upsilon, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, half_smul_two_smul, ← Finset.smul_sum, hsum, hW,
    sandwich_upsilonZero S t b hS hsymm, hD]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_comm (1 / 2 : ℝ) ((1 - t : ℝ) : ℂ)]
  abel

/-- The drift of `X = 𝒳(G₁, G₂)` at the root `b`, from the drifts `W₁, W₂` of the resolvents. -/
lemma pairDrift_generator (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (G₁ G₂ Gr₁ Gr₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (F₁ F₂ : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h₁ : Gr₁ + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = b, F₁ ι = rootDrift S t G₁ b)
    (h₂ : Gr₂ + (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = b, F₂ ι = rootDrift S t G₂ b) :
    twoRes Gr₁ G₂ + twoRes G₁ Gr₂ +
        (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = b,
          (twoRes (F₁ ι) G₂ + twoRes (resolventNoise S t G₁ ι) (resolventNoise S t G₂ ι) +
            (twoRes (resolventNoise S t G₁ ι) (resolventNoise S t G₂ ι) + twoRes G₁ (F₂ ι))) =
      pairRootDrift S t G₁ G₂ b + twoRes G₁ G₂ * cplx (rootMatrix S b) * twoRes G₁ G₂ := by
  have hl : ∀ (a : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), twoRes (a • A) B = a • twoRes A B := by
    intro a A B
    rw [← QD.Lib.ContinuationMap.twoResLin_apply, ← QD.Lib.ContinuationMap.twoResLin_apply, map_smul,
      LinearMap.smul_apply]
  have hr : ∀ (a : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), twoRes A (a • B) = a • twoRes A B := by
    intro a A B
    rw [← QD.Lib.ContinuationMap.twoResLin_apply, ← QD.Lib.ContinuationMap.twoResLin_apply, map_smul]
  have al : ∀ A A' B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, twoRes (A + A') B = twoRes A B + twoRes A' B := by
    intro A A' B
    simp only [← QD.Lib.ContinuationMap.twoResLin_apply, map_add, LinearMap.add_apply]
  have ar : ∀ A B B' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, twoRes A (B + B') = twoRes A B + twoRes A B' := by
    intro A B B'
    simp only [← QD.Lib.ContinuationMap.twoResLin_apply, map_add]
  have hN : ∀ ι : CubeDirection Λ M, twoRes (resolventNoise S t G₁ ι) (resolventNoise S t G₂ ι) =
      twoRes (G₁ * modDirection S t G₁ (direction S ι) * G₁)
        (G₂ * modDirection S t G₂ (direction S ι) * G₂) := fun ι => by
    rw [resolventNoise, resolventNoise, twoRes_neg_neg]
  rw [pairRootDrift, ← h₁, ← h₂, al, ar, hl, hr, twoRes_sum_left, twoRes_sum_right,
    ← sum_twoRes_direction S hS hsymm b G₁ G₂]
  simp only [hN, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add]
  have h2 : ∀ A : Matrix Λ Λ ℂ, (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A = A := fun A => by
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  conv_rhs => rw [← h2 (∑ ι : CubeDirection Λ M with ι.root = b,
    twoRes (G₁ * modDirection S t G₁ (direction S ι) * G₁) (G₂ * modDirection S t G₂ (direction S ι) * G₂))]
  conv_rhs => rw [h2]
  have h3 := h2 (∑ ι : CubeDirection Λ M with ι.root = b,
    twoRes (G₁ * modDirection S t G₁ (direction S ι) * G₁) (G₂ * modDirection S t G₂ (direction S ι) * G₂))
  conv_rhs => rw [← h3]
  abel

/-- The drift of the continuation `𝒴 = 𝓡X` at the root `b` (the summand of `b` in (6.9)). -/
lemma contDrift_generator {κ : Type*} (s : Finset κ) (R R' X Y P Sc Xr Ψ : Matrix Λ Λ ℂ) (δ : ℝ)
    (N X'' : κ → Matrix Λ Λ ℂ) (hRX : R * X = Y) (hXR : X * R' = Y)
    (hX : Xr + (1 / 2 : ℝ) • ∑ i ∈ s, X'' i = Ψ + X * P * X) :
    R * Xr * R' - Y * P * Y +
        (1 / 2 : ℝ) • ∑ i ∈ s, (R * X'' i * R' + (2 : ℝ) • (R * N i * ((δ : ℂ) • Sc) * R * N i * R')) =
      R * (Ψ + (δ : ℂ) • ∑ i ∈ s, N i * Sc * R * N i) * R' := by
  have h1 : (∑ i ∈ s, R * X'' i * R') = R * (∑ i ∈ s, X'' i) * R' := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
  have h2 : (∑ i ∈ s, R * N i * ((δ : ℂ) • Sc) * R * N i * R') =
      (δ : ℂ) • (R * (∑ i ∈ s, N i * Sc * R * N i) * R') := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h3 : Y * P * Y = R * (X * P * X) * R' := by
    rw [← hRX]
    nth_rewrite 2 [hRX]
    rw [← hXR]
    simp only [Matrix.mul_assoc]
  have h4 : Xr = Ψ + X * P * X - (1 / 2 : ℝ) • ∑ i ∈ s, X'' i := eq_sub_of_add_eq hX
  rw [Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, half_smul_two_smul, h1, h2, h3, h4]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  abel

end QD.M2Cancellation
