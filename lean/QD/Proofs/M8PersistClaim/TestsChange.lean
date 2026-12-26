module

public import QD.Proofs.M8PersistClaim.TestsJump
public import QD.Lib.PersistShared2

/-!
# The change of each normalized test under a small change of the resolvent (§13.3)

"Each absolute jump of a normalized test in (P3) and each norm of a jump of a normalized block is at most `ℓ_in^{-900}`." Here
the four estimates, for a general change `G → G'` whose restrictions to sites are small, under the condition that the ratio
before the change is at most one: the fourth-power test (`normFourth_sub_le`, Minkowski in `ℓ⁴`), the column test
(`normColumn_sub_le`, Minkowski in a weighted `ℓ²`), the Schatten test (`normSchatten_sub_le`, with the dimension factor of
(8.6); the box is `Λ`, so `P_Λ = 1`) and the normalized blocks (`normBlock_sub_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Roots of sums of powers -/

lemma root_pow {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : n ≠ 0) : (s ^ (1 / (n : ℝ))) ^ n = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs, one_div_mul_cancel (by exact_mod_cast hn), Real.rpow_one]

lemma sum_rpow_natCast {ι : Type*} (s : Finset ι) (F : ι → ℝ) (n : ℕ) :
    ∑ i ∈ s, F i ^ (n : ℝ) = ∑ i ∈ s, F i ^ n :=
  Finset.sum_congr rfl fun _ _ => Real.rpow_natCast _ _

lemma columnWeight_nonneg (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (x : Λ) :
    0 ≤ M3.columnWeight G x₀ ψ x := by
  unfold M3.columnWeight M3.euclidNormSq
  positivity

lemma sqrt_columnWeight_sub (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (x : Λ) :
    |√(M3.columnWeight G' x₀ ψ x) - √(M3.columnWeight G x₀ ψ x)| ≤ √(M3.columnWeight (G' - G) x₀ ψ x) := by
  have e : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      √(M3.columnWeight Z x₀ ψ x) = ‖(EuclideanSpace.equiv (Fin M) ℂ).symm (block Z x x₀ *ᵥ ψ)‖ := fun Z => by
    rw [EuclideanSpace.norm_eq]; rfl
  have hb : block (G' - G) x x₀ = block G' x x₀ - block G x x₀ := rfl
  rw [e, e, e, hb, Matrix.sub_mulVec, map_sub]
  exact abs_norm_sub_norm_le _ _

/-! ### The fourth-power test -/

/-- The fourth-power sum is the fourth power of an `ℓ⁴` norm. -/
lemma fourth_root_pow (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) :
    ((∑ x, √(M3.columnWeight G x₀ ψ x) ^ ((4 : ℕ) : ℝ)) ^ (1 / ((4 : ℕ) : ℝ))) ^ 4 =
      ∑ x, M3.columnWeight G x₀ ψ x ^ 2 := by
  rw [root_pow (Finset.sum_nonneg fun x _ => by positivity) (by norm_num), sum_rpow_natCast]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (columnWeight_nonneg G x₀ ψ x)]

/-- The normalized fourth-power test moves by at most `32 ε` when the blocks of the change in the column of `x₀` are at most `a`,
the column at most `b`, `a² b² ≤ ε⁴ 𝗐`, and the ratio before is at most one. -/
lemma normFourth_sub_le {w ε a b : ℝ} (hw : 0 < w) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x₀ : Λ} {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ)
    (hpre : M4.normFourth w G x₀ ψ ≤ 1) (hblk : ∀ x, ‖block (G' - G) x x₀‖ ≤ a)
    (hcol : ‖(G' - G) * siteProj M x₀‖ ≤ b) (hab : a ^ 2 * b ^ 2 ≤ ε ^ 4 * w) :
    |M4.normFourth w G' x₀ ψ - M4.normFourth w G x₀ ψ| ≤ 32 * ε := by
  set u : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Λ → ℝ := fun Z x => √(M3.columnWeight Z x₀ ψ x) with hu
  set A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ := fun Z =>
    (∑ x, u Z x ^ ((4 : ℕ) : ℝ)) ^ (1 / ((4 : ℕ) : ℝ)) with hA
  have hdiff := lp_sub_le Finset.univ (p := ((4 : ℕ) : ℝ)) (by norm_num) (fun x => Real.sqrt_nonneg _)
    (fun x => Real.sqrt_nonneg _) (sqrt_columnWeight_sub G G' x₀ ψ)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hblk x₀)
  have hD : ((∑ x, √(M3.columnWeight (G' - G) x₀ ψ x) ^ ((4 : ℕ) : ℝ)) ^ (1 / ((4 : ℕ) : ℝ))) ^ 4 ≤ ε ^ 4 * w := by
    rw [fourth_root_pow]
    have hcw : ∀ x, M3.columnWeight (G' - G) x₀ ψ x ≤ a ^ 2 := fun x =>
      (columnWeight_le _ x₀ x hψ).trans (pow_le_pow_left₀ (norm_nonneg _) (hblk x) 2)
    calc ∑ x, M3.columnWeight (G' - G) x₀ ψ x ^ 2 ≤ ∑ x, a ^ 2 * M3.columnWeight (G' - G) x₀ ψ x :=
          Finset.sum_le_sum fun x _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hcw x) (columnWeight_nonneg _ _ _ _)
      _ = a ^ 2 * ∑ x, M3.columnWeight (G' - G) x₀ ψ x := by rw [Finset.mul_sum]
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left ((sum_columnWeight_le _ x₀ hψ).trans
          (pow_le_pow_left₀ (norm_nonneg _) hcol 2)) (by positivity)
      _ ≤ ε ^ 4 * w := hab
  have hpre' : A G ^ 4 ≤ w := by
    rw [hA, hu]
    simp only
    rw [fourth_root_pow]
    unfold M4.normFourth at hpre
    rwa [div_le_one hw] at hpre
  have key := fourth_sub_le (by positivity) (by positivity) hdiff hpre' hD hε0 hε1
  simp only [fourth_root_pow] at key
  unfold M4.normFourth
  rw [← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  linarith

/-! ### The column test -/

lemma column_root_sq (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (hw0 : ∀ x, 0 ≤ M4.weightField S g₀ x)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) :
    ((∑ x, (√(M4.weightField S g₀ x) * √(M3.columnWeight G x₀ ψ x)) ^ ((2 : ℕ) : ℝ)) ^ (1 / ((2 : ℕ) : ℝ))) ^ 2 =
      ∑ x, M4.weightField S g₀ x * M3.columnWeight G x₀ ψ x := by
  rw [root_pow (Finset.sum_nonneg fun x _ => by positivity) (by norm_num), sum_rpow_natCast]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_pow, Real.sq_sqrt (hw0 x), Real.sq_sqrt (columnWeight_nonneg G x₀ ψ x)]

/-- The normalized column test moves by at most `3 ε` when the weight is in `[0, K]`, the column of the change at `x₀` is at
most `b`, `K b² ≤ ε² h² U(ψ)`, and the ratio before is at most one. -/
lemma normColumn_sub_le {h K ε b : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ Gk Gk' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {x₀ : Λ} {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) (hc : 0 < h ^ 2 * M4.testU G₀ x₀ ψ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hK : 0 ≤ K) (hw0 : ∀ x, 0 ≤ M4.weightField S g₀ x) (hwK : ∀ x, M4.weightField S g₀ x ≤ K)
    (hpre : M4.normColumn h S g₀ G₀ Gk x₀ ψ ≤ 1) (hcol : ‖(Gk' - Gk) * siteProj M x₀‖ ≤ b)
    (hKb : K * b ^ 2 ≤ ε ^ 2 * (h ^ 2 * M4.testU G₀ x₀ ψ)) :
    |M4.normColumn h S g₀ G₀ Gk' x₀ ψ - M4.normColumn h S g₀ G₀ Gk x₀ ψ| ≤ 3 * ε := by
  have hdiff := lp_sub_le Finset.univ (p := ((2 : ℕ) : ℝ)) (by norm_num)
    (f := fun x => √(M4.weightField S g₀ x) * √(M3.columnWeight Gk x₀ ψ x))
    (f' := fun x => √(M4.weightField S g₀ x) * √(M3.columnWeight Gk' x₀ ψ x))
    (d := fun x => √(M4.weightField S g₀ x) * √(M3.columnWeight (Gk' - Gk) x₀ ψ x))
    (fun x => by positivity) (fun x => by positivity) fun x => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (sqrt_columnWeight_sub Gk Gk' x₀ ψ x) (Real.sqrt_nonneg _)
  have hD : ((∑ x, (√(M4.weightField S g₀ x) * √(M3.columnWeight (Gk' - Gk) x₀ ψ x)) ^ ((2 : ℕ) : ℝ)) ^
      (1 / ((2 : ℕ) : ℝ))) ^ 2 ≤ ε ^ 2 * (h ^ 2 * M4.testU G₀ x₀ ψ) := by
    rw [column_root_sq S g₀ hw0]
    calc ∑ x, M4.weightField S g₀ x * M3.columnWeight (Gk' - Gk) x₀ ψ x
        ≤ ∑ x, K * M3.columnWeight (Gk' - Gk) x₀ ψ x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hwK x) (columnWeight_nonneg _ _ _ _)
      _ = K * ∑ x, M3.columnWeight (Gk' - Gk) x₀ ψ x := by rw [Finset.mul_sum]
      _ ≤ K * b ^ 2 := mul_le_mul_of_nonneg_left ((sum_columnWeight_le _ x₀ hψ).trans
          (pow_le_pow_left₀ (norm_nonneg _) hcol 2)) hK
      _ ≤ _ := hKb
  have hpre' : ((∑ x, (√(M4.weightField S g₀ x) * √(M3.columnWeight Gk x₀ ψ x)) ^ ((2 : ℕ) : ℝ)) ^
      (1 / ((2 : ℕ) : ℝ))) ^ 2 ≤ h ^ 2 * M4.testU G₀ x₀ ψ := by
    rw [column_root_sq S g₀ hw0]
    unfold M4.normColumn at hpre
    rwa [div_le_one hc] at hpre
  have key := sq_sub_le (by positivity) (by positivity) hdiff hpre' hD hε0 hε1
  rw [column_root_sq S g₀ hw0, column_root_sq S g₀ hw0] at key
  unfold M4.normColumn
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  linarith

/-! ### The Schatten test and the blocks -/

lemma orbProjSet_self : (orbProjSet M Λ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 1 := by
  ext p q
  simp [orbProjSet, Matrix.one_apply, Matrix.diagonal_apply]

lemma normSchatten_self (f h : ℝ) (qpol : ℕ) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M4.normSchatten f h qpol Φ Λ = schattenNorm (2 * qpol) Φ ^ 2 / (f * h ^ 2) ^ 2 := by
  rw [M4.normSchatten, orbProjSet_self, Matrix.one_mul, Matrix.mul_one, max_self]

/-- The normalized Schatten test on the box `Λ` moves by at most `3 ε` when `(dim)^{1/(2q_pol)} ‖Φ' - Φ‖ ≤ ε 𝖿 h²` and the
ratio before is at most one. -/
lemma normSchatten_sub_le {f h ε : ℝ} {qpol : ℕ} (hq : 1 ≤ qpol) {Φ Φ' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hfh : 0 < f * h ^ 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hpre : M4.normSchatten f h qpol Φ Λ ≤ 1)
    (hd : (Fintype.card (Λ × Fin M) : ℝ) ^ (1 / (2 * (qpol : ℝ))) * ‖Φ' - Φ‖ ≤ ε * (f * h ^ 2)) :
    |M4.normSchatten f h qpol Φ' Λ - M4.normSchatten f h qpol Φ Λ| ≤ 3 * ε := by
  have hq' : (1 : ℝ) ≤ 2 * (qpol : ℝ) := by
    have : (1 : ℝ) ≤ qpol := by exact_mod_cast hq
    linarith
  have hc : 0 < (f * h ^ 2) ^ 2 := by positivity
  rw [normSchatten_self] at hpre ⊢
  rw [normSchatten_self]
  rw [div_le_one hc] at hpre
  have hd0 : 0 ≤ (Fintype.card (Λ × Fin M) : ℝ) ^ (1 / (2 * (qpol : ℝ))) * ‖Φ' - Φ‖ := by positivity
  have key := sq_sub_le (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _) (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _)
    (schattenNorm_sub_le hq' Φ' Φ) hpre
    (by rw [← mul_pow]; exact pow_le_pow_left₀ hd0 hd 2) hε0 hε1
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  linarith

/-- The normalized blocks move by `𝖻⁻¹` times the compression of the change. -/
lemma normBlock_sub_le {b : ℝ} (hb : 0 < b) (Gk Gk' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    matOpNorm (M4.normBlock b Gk' x y - M4.normBlock b Gk x y) ≤ b⁻¹ * ‖siteProj M x * (Gk' - Gk) * siteProj M y‖ := by
  have e : M4.normBlock b Gk' x y - M4.normBlock b Gk x y = ((b⁻¹ : ℝ) : ℂ) • block (Gk' - Gk) x y := by
    rw [M4.normBlock, M4.normBlock, ← smul_sub]
    rfl
  rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm, e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (QD.Lib.PersistShared2.norm_block_le_compress _ x y) (by positivity)

/-- The weighted displaced resolvent moves by at most `K` times the displaced change, for a weight in `[0, K]`. -/
lemma norm_weightedDisplaced_sub_le {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hwK : ∀ x, M4.weightField S g₀ x ≤ K) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖M4.weightedDisplaced S g₀ γ k G' - M4.weightedDisplaced S g₀ γ k G‖ ≤
      K * ‖orbDisplaceNorm γ k G' - orbDisplaceNorm γ k G‖ := by
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag fun x => ((√(M4.weightField S g₀ x) : ℝ) : ℂ) with hDdef
  have hD : ‖D‖ ≤ √K := by
    rw [hDdef, orbDiag, Matrix.l2_opNorm_diagonal]
    refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.2 fun p => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hwK p.1)
  have e : M4.weightedDisplaced S g₀ γ k G' - M4.weightedDisplaced S g₀ γ k G =
      D * (orbDisplaceNorm γ k G' - orbDisplaceNorm γ k G) * D := by
    rw [M4.weightedDisplaced, M4.weightedDisplaced, Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul (Matrix.l2_opNorm_mul _ _) hD (norm_nonneg _) (by positivity)).trans ?_
  have hX := norm_nonneg (orbDisplaceNorm γ k G' - orbDisplaceNorm γ k G)
  calc ‖D‖ * ‖orbDisplaceNorm γ k G' - orbDisplaceNorm γ k G‖ * √K
      ≤ √K * ‖orbDisplaceNorm γ k G' - orbDisplaceNorm γ k G‖ * √K := by gcongr
    _ = K * ‖orbDisplaceNorm γ k G' - orbDisplaceNorm γ k G‖ := by
      rw [mul_comm (√K), mul_assoc, Real.mul_self_sqrt hK, mul_comm]

end QD.M8PersistClaim
