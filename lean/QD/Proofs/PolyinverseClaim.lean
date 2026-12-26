module

public import QD.Statements.M8.PolyinverseClaim
public import QD.Lib.PolyInverse
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Proof of the claim `PolyinverseClaim`

proof of Lemma 13.8, proof of Lemma 14.10. The bound is `QD.Lib.PolyInverse.exists_polyInverse_approx`, stated there
for orbital matrices on a finite set of sites. A matrix on any finite index type is one of these after a change of indices: take as
many sites as indices and one orbital. The change of indices is a `⋆`-isomorphism of matrix algebras, hence preserves the operator
norm.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.PolyinverseClaim

/-- **Claim `PolyinverseClaim`** (proof of Lemma 13.8). -/
theorem proof : QD.PolyinverseClaim.Stmt := by
  intro C₁ hC₁
  obtain ⟨β₀, c, C, ε₀, hβ, hc, hC, hε, h⟩ := QD.Lib.PolyInverse.exists_polyInverse_approx C₁ hC₁
  refine ⟨β₀, c, C, ε₀, hβ, hc, hC, hε, ?_⟩
  intro σ _ _ Y₀ Yb m' hm hu hb
  obtain ⟨Λ, hΛ⟩ := Infinite.exists_subset_card_eq (Fin 3 → ℤ) (Fintype.card σ)
  let e : σ ≃ Λ × Fin 1 := Fintype.equivOfCardEq (by simp [hΛ])
  let φ : StarAlgEquiv ℂ (Matrix σ σ ℂ) (Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ) :=
    StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) fun A => (Matrix.conjTranspose_reindex e e A).symm
  have hn : ∀ A : Matrix σ σ ℂ, matOpNorm (φ A) = matOpNorm A := fun A => StarAlgEquiv.norm_map φ A
  have hinv : (φ Y₀)⁻¹ = φ Y₀⁻¹ := Matrix.inv_reindex e e Y₀
  have hpoly : ∀ A : Matrix σ σ ℂ, polyInverse (β₀ : ℂ) m' (φ A) = φ (polyInverse (β₀ : ℂ) m' A) := by
    intro A
    simp only [polyInverse, ← Matrix.star_eq_conjTranspose, map_smul, map_sum, map_mul, map_pow, map_sub, map_one,
      map_star]
  set b : ℝ := ∑ x : Λ, ∑ y : Λ, (supDist x.1 y.1 : ℝ) with hbdef
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Nat.cast_nonneg _
  have hrange : ∀ Z : Matrix (Λ × Fin 1) (Λ × Fin 1) ℂ, OrbHasRange b Z := by
    intro Z x y hxy
    refine absurd hxy (not_lt.2 ?_)
    exact (Finset.single_le_sum (f := fun y : Λ => (supDist x.1 y.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ y)).trans (Finset.single_le_sum
      (f := fun x : Λ => ∑ y : Λ, (supDist x.1 y.1 : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ x))
  have key : ∀ (A : Matrix σ σ ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → matOpNorm (Y₀ - A) ≤ ε →
      matOpNorm (Y₀⁻¹ - polyInverse (β₀ : ℂ) m' A) ≤ C * (ε + Real.exp (-(c * m'))) := by
    intro A ε h0 h1 hA
    have h2 := (h ε h0 h1 m' hm b hb0 Λ 1 (φ Y₀) (φ A) (hu.map φ) (by rwa [hinv, hn, hn]) (hrange _)
      (by rwa [← map_sub, hn])).1
    rwa [hinv, hpoly, ← map_sub, hn] at h2
  have hzero : matOpNorm (Y₀ - Y₀) ≤ 0 := by
    rw [sub_self]
    exact (norm_zero (E := Matrix σ σ ℂ)).le
  refine ⟨?_, fun hd => key Yb _ ?_ hd le_rfl⟩
  · have h0 := key Y₀ 0 le_rfl hε.le hzero
    rwa [zero_add] at h0
  · exact norm_nonneg (Y₀ - Yb)

end QD.PolyinverseClaim
