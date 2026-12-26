module

public import QD.Lib.BandApprox
public import QD.Proofs.M8Distances.Band

/-!
# Lemma 13.8: the band bound gives the band approximation of Lemma 7.10 (proof of Lemma 13.8)

"The error in absolute block row and column sums in (13.19) is at most `n³ℓ_in^{-10⁻⁸q_*}`." A coordinate bound on the far
blocks (`|xᵢ - yᵢ| > w` for some `i` ⟹ `‖G_{xy}‖ ≤ K`) is a bound beyond the `ℓ^∞` distance `w`, so the truncation within `w` is a
block-sum band approximation to accuracy `|Λ|·K` (`QD.Lib.BandApprox.hasBlockSumBandApprox_of_uniform`). At a side where the
clauses of the stopping rule hold this applies to `G` and `G^*` with `w = h̃ℓ_in^{3·10⁻⁸}` and `K = ℓ_in^{-10⁻⁸q_*}`
(`bandApprox_of_stopClauses`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `w < |x - y|_∞` gives a coordinate with `w < |xᵢ - yᵢ|`. -/
lemma exists_coord_of_lt_supDist {w : ℝ} {x y : Fin 3 → ℤ} (h : w < (supDist x y : ℝ)) :
    ∃ i, w < |((x i - y i : ℤ) : ℝ)| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
    fun i => (x i - y i).natAbs
  refine ⟨i, ?_⟩
  rw [supDist, hi, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

/-- **Band approximation from coordinate bounds on the far blocks.** -/
lemma hasBlockSumBandApprox_of_coord {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {w K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ (i : Fin 3) (x y : Λ), w < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G x y‖ ≤ K) :
    M3.HasBlockSumBandApprox w (Fintype.card Λ * K) G :=
  QD.Lib.BandApprox.hasBlockSumBandApprox_of_uniform hK fun x y hxy => by
    obtain ⟨i, hi⟩ := exists_coord_of_lt_supDist hxy
    exact hb i x y hi

end QD.M8Distances
