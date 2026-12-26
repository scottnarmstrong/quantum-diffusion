module

public import QD.Lib.M9FullCore.StepF2
public import QD.Lib.RefInverse
public import QD.Lib.BranchRegularity.Limit

/-!
# Lemma 14.20: the inverse bound and the band data at the common parameter (Step 3)

proof of Lemma 14.20 with §14.15 ("the inverse bounds follow by perturbing (14.35)"):
a two-resolvent matrix `X` with `τ‖X - K⁺(E)‖ ≤ 1/12` (`K⁺(E)` the walk kernel at the real energy `E`) makes
`1 + τX(1 - S)` invertible with inverse of norm at most `6` (`isUnit_and_norm_inv_le_six`, from `QD.Lib.RefInverse`). With
that bound and `‖τX‖ ≤ a`, the conclusion of `PolyinverseClaim` at `C₁ = 1 + 2a + b` gives the band data `CubeBand` of a
cube
(`exists_cubeBand`), for one `β₀, c', C` common to all cubes.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

/-- **The inverse bound near the reference**: within `1/12` of the walk kernel at a real energy in `τ`-norm,
`1 + τX(1 - S)` is invertible with inverse of norm at most `6`. -/
lemma isUnit_and_norm_inv_le_six {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {E : ℝ} (hE : E ^ 2 ≤ 4) {X : Matrix n n ℂ} {e : ℝ}
    (hX : ‖((1 - s : ℝ) : ℂ) • (X - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e)
    (he : e ≤ 1 / 12) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S))) ∧
      ‖(1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ 6 := by
  obtain ⟨Bi, hBi, hBn⟩ := QD.Lib.RefInverse.ref_inverse hS hs0 hs1
  set K := walkKernel S s (mscBoundary E) (conj (mscBoundary E)) with hKdef
  have hK : K = ((1 : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ := by
    rw [hKdef, walkKernel, QD.Lib.RefInverse.walkLambda_opp hE]
  rw [← hK] at hBi
  have h1S : ‖1 - cplx S‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [norm_one_le (n := n)])
  have hd : ‖(1 + ((1 - s : ℝ) : ℂ) • (K * (1 - cplx S))) - (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S)))‖ ≤
      2 * e := by
    have e1 : (1 + ((1 - s : ℝ) : ℂ) • (K * (1 - cplx S))) - (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S))) =
        -((((1 - s : ℝ) : ℂ) • (X - K)) * (1 - cplx S)) := by
      rw [Matrix.smul_mul, Matrix.sub_mul, smul_sub]
      abel
    rw [e1, norm_neg]
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (((1 - s : ℝ) : ℂ) • (X - K)), norm_nonneg (1 - cplx S)]
  obtain ⟨hU, hn⟩ := QD.Lib.RefInverse.isUnit_and_norm_inv_le_of_near hBi hBn hd (by linarith)
  exact ⟨hU, by linarith⟩

/-- **The band data from `PolyinverseClaim`**: one `β₀, c', C, ε₀` for every cube whose two-resolvent matrix
has
`‖τX‖ ≤ a`, `‖(1 + τX(1 - S))⁻¹‖ ≤ b` with `1 + 2a + b ≤ C₁`, and truncation error `2τG_b t_l ≤ ε₀`. -/
theorem exists_cubeBand (hP : QD.PolyinverseClaim.Stmt) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ β₀ c' C ε₀ : ℝ, 0 < β₀ ∧ 0 < c' ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (τ : ℝ) (m : ℕ) (r a b tl Gb : ℝ)
        (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 1 ≤ m → 0 ≤ tl → ‖G‖ ≤ Gb → BlockTailsAtMost r tl G →
        ‖(τ : ℂ) • twoRes G Gᴴ‖ ≤ a → IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx (walkMatrix c Λ)))) →
        ‖(1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx (walkMatrix c Λ))))⁻¹‖ ≤ b →
        ‖1 - cplx (walkMatrix c Λ)‖ ≤ 2 → 1 + 2 * a + b ≤ C₁ → 2 * (‖(τ : ℂ)‖ * (Gb * tl)) ≤ ε₀ →
        CubeBand c Λ τ (β₀ : ℂ) m r a b C c' tl Gb G := by
  obtain ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, h⟩ := hP C₁ hC₁
  refine ⟨β₀, c', C, ε₀, hβ, hc', hC, hε, fun {M} hM c Λ τ m r a b tl Gb G hm htl hG htlG ha hU hb hS hC1 hε' =>
    ⟨hG, htlG, ha, hb, ?_⟩⟩
  have hYn : ‖1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx (walkMatrix c Λ)))‖ ≤ 1 + 2 * a := by
    rw [← Matrix.smul_mul]
    refine (norm_add_le _ _).trans (add_le_add norm_one_le ((norm_mul_le _ _).trans ?_))
    nlinarith [norm_nonneg ((τ : ℂ) • twoRes G Gᴴ), norm_nonneg (1 - cplx (walkMatrix c Λ))]
  have hsub : ‖(1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx (walkMatrix c Λ)))) -
      matY (cplx (walkMatrix c Λ)) τ (trunc r (twoRes G Gᴴ))‖ ≤ ε₀ := by
    refine (norm_matY_sub_le _ τ _ _).trans ?_
    have ht := norm_tau_trunc_sub_le hM τ G htlG htl hG
    nlinarith [norm_nonneg ((τ : ℂ) • (twoRes G Gᴴ - trunc r (twoRes G Gᴴ))),
      norm_nonneg (1 - cplx (walkMatrix c Λ))]
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have h2 := (h Λ _ (matY (cplx (walkMatrix c Λ)) τ (trunc r (twoRes G Gᴴ))) m hm hU
    (by rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, QD.Lib.BranchRegularity.matOpNorm_eq_norm]; linarith)).2
    (by rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]; exact hsub)
  simpa only [QD.Lib.BranchRegularity.matOpNorm_eq_norm] using h2

end QD.Lib.M9FullCore
