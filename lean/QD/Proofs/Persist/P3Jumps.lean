module

public import QD.Proofs.Persist.SchattenCont
public import QD.Proofs.Persist.TestsParts

/-!
# Persistence: the jumps of the chained tests are those of (P3)

Proposition 8.11, §8.2 ((P3): the absolute jumps of the normalized fourth-power, column and Schatten tests,
and the norms of the jumps of `G^{(k)}_{xy}/𝖻`, sum to at most `1/8`). The normalized quantities `Y` chained by
`QD.Persist.Setup.fourth_good`, `column_good`, `block_good` and `schatten_good` are the normalized tests of the statement:
`normFourth_eq` (with jumps, `c_n = 1`, `ξ = 𝗐`), `normColumn_eq` (`c_n ξ = U(ψ) γ² h²` and `G^{(k)} = γ⁻¹ G^{[k]}`),
`normSchatten_eq` (the maximum of the two sides, `ξ = γ² (𝖿h²)²`), and the scalar block tests at unit vectors jump by at most
the norm of the jump of `normBlock` (`blockJump_le`).
-/

public section

open scoped Matrix

namespace QD.Persist

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized fourth-power test with jumps. -/
lemma normFourth_eq (adj : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (U L hd h : ℝ) :
    (∑ y, M3.columnWeight (Matrix.of (oriL adj G)) x₀ ψ y ^ 2) / (fourthCn false U * fourthXi false L hd h) =
      M4.normFourth (M4.wJump L h) (if adj then Gᴴ else G) x₀ ψ := by
  simp only [columnWeight_oriL, fourthCn_false, fourthXi_false, one_mul, M4.normFourth]

/-- The normalized column test. -/
lemma normColumn_eq (adj : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ)
    (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (h : ℝ)
    (hU : 0 < M4.testU G₀ x₀ ψ) :
    (∑ y, M4.weightField S g₀ y * M3.columnWeight (orbDisplace k (Matrix.of (oriL adj G))) x₀ ψ y) /
        (posFactor (M4.testU G₀ x₀ ψ) * (γ (multiIndexAbs k) ^ 2 * h ^ 2)) =
      M4.normColumn h S g₀ G₀ (orbDisplaceNorm γ k (if adj then Gᴴ else G)) x₀ ψ := by
  rw [M4.normColumn, columnSum_norm, posFactor_of_pos hU, oriL_apply, Equiv.apply_symm_apply]
  by_cases hγ : γ (multiIndexAbs k) = 0
  · simp [hγ]
  · field_simp

/-- The normalized Schatten test is the maximum of the two sides of `QD.Persist.schatten_max_window`. -/
lemma normSchatten_eq {qpol : ℕ} (hq : 1 ≤ qpol) (adj : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {γ : ℕ → ℝ} {k : Fin 3 → ℕ} (hγ : γ (multiIndexAbs k) ≠ 0) {f h ξ : ℝ}
    (hth : 0 < f * h ^ 2) (hξ : ξ = γ (multiIndexAbs k) ^ 2 * (f * h ^ 2) ^ 2) (Λ' : Finset (Fin 3 → ℤ)) :
    max (schattenNorm (2 * qpol) (sideL M Λ' false * M4.weightedDisplaced S g₀ (fun _ => 1) k
          (Matrix.of (Matrix.of.symm (if adj then Gᴴ else G))) * sideR M Λ' false) ^ 2 / ξ)
        (schattenNorm (2 * qpol) (sideL M Λ' true * M4.weightedDisplaced S g₀ (fun _ => 1) k
          (Matrix.of (Matrix.of.symm (if adj then Gᴴ else G))) * sideR M Λ' true) ^ 2 / ξ) =
      M4.normSchatten f h qpol (M4.weightedDisplaced S g₀ γ k (if adj then Gᴴ else G)) Λ' := by
  rw [Equiv.apply_symm_apply, ← schatten_sq_ratio hq S g₀ hγ hth hξ, M4.normSchatten, div_pow]

/-- The scalar block tests at unit vectors jump by at most the norm of the jump of `G^{(k)}_{xy}/𝖻`. -/
lemma blockJump_le (adj : Bool) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) (x y : Λ) {u u' : Fin M → ℂ}
    (hu : M3.IsUnitVec u) (hu' : M3.IsUnitVec u') {γ : ℕ → ℝ} {b ξ : ℝ} (hγ : 0 < γ (multiIndexAbs k)) (hb : 0 < b)
    (hξ : ξ = γ (multiIndexAbs k) * b) :
    |blockTest (M := M) k x y (oriL adj G, (u, u')) / (posFactor 1 * ξ) -
        blockTest (M := M) k x y (oriL adj G', (u, u')) / (posFactor 1 * ξ)| ≤
      matOpNorm (M4.normBlock b (orbDisplaceNorm γ k (if adj then Gᴴ else G)) x y -
        M4.normBlock b (orbDisplaceNorm γ k (if adj then G'ᴴ else G')) x y) := by
  have hξ0 : 0 < ξ := by rw [hξ]; positivity
  set D := block (orbDisplace k (if adj then Gᴴ else G)) x y - block (orbDisplace k (if adj then G'ᴴ else G')) x y
  have hdiff : M4.normBlock b (orbDisplaceNorm γ k (if adj then Gᴴ else G)) x y -
      M4.normBlock b (orbDisplaceNorm γ k (if adj then G'ᴴ else G')) x y = ((ξ⁻¹ : ℝ) : ℂ) • D := by
    simp only [M4.normBlock, block_orbDisplaceNorm, D, smul_sub, smul_smul, hξ, mul_inv, Complex.ofReal_mul,
      Complex.ofReal_inv]
    ring_nf
  rw [hdiff, posFactor_of_pos one_pos, one_mul, ← sub_div, abs_div, abs_of_pos hξ0, div_le_iff₀ hξ0]
  unfold matOpNorm
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hξ0.le), mul_comm, ← mul_assoc,
    mul_inv_cancel₀ hξ0.ne', one_mul]
  have h1 := norm_star_dotProduct_mulVec_le hu hu' D
  unfold matOpNorm at h1
  refine le_trans ?_ h1
  simp only [blockTest, oriL_apply, Equiv.apply_symm_apply, D, Matrix.sub_mulVec, dotProduct_sub, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

end QD.Persist
