module

public import QD.Proofs.M8PersistClaim.TestsStep
public import QD.Lib.PersistShared2
public import QD.Lib.OrbDisplaceZero

/-!
# The jumps of the four normalized tests at one correction (§13.3)

`jump_step`: with the strict tests before the correction and the bounds of Lemma 13.7 on the displaced change at every
retained order, each absolute jump of a normalized test of (P3) at a tested order `q_* ≤ |k| ≤ q_max - 3`, in either
orientation, and each norm of a jump of a normalized block is at most `32 ℓ_in^{-999}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The data of one correction: strict tests before it, the bounds of Lemma 13.7 on the change, the size of the weight,
`U(ψ) ≥ ℓ_in⁻¹`, and the dimension factor of (8.6). -/
structure JumpData (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (L η t K : ℝ)
    (qpol qstar qm : ℕ) : Prop where
  one_le : 1 ≤ L
  qpol_pos : 1 ≤ qpol
  h_pos : 0 < heightLength (1 - t) η
  pre : M8.JumpTestsStrict S g₀ G₀ G L η t qpol qstar qm
  site : ∀ k ∈ M8.ordersUpTo (qm - 3), SiteBounds (L ^ (-1000 : ℝ)) (L ^ (-1000 : ℝ) * heightLength (1 - t) η)
    (L ^ (-1000 : ℝ) * heightLength (1 - t) η ^ 2)
    (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (G' - G))
  K_nonneg : 0 ≤ K
  K_le : K ≤ L
  weight_nonneg : ∀ x, 0 ≤ M4.weightField S g₀ x
  weight_le : ∀ x, M4.weightField S g₀ x ≤ K
  testU_ge : ∀ x₀ ψ, M3.IsUnitVec ψ → L⁻¹ ≤ M4.testU G₀ x₀ ψ
  rank : (Fintype.card (Λ × Fin M) : ℝ) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ)

variable {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η t K : ℝ}
  {qpol qstar qm : ℕ}

lemma ori_mem (adj : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (if adj then Gᴴ else G) ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
  cases adj <;> simp

lemma mem_jumpTested {L ht : ℝ} {qstar qm : ℕ} {k : Fin 3 → ℕ} (hk1 : qstar ≤ multiIndexAbs k)
    (hk2 : multiIndexAbs k ≤ qm - 3) : (M3.jumpDenominators L ht qstar, k) ∈ M4.jumpTested L ht qstar qm :=
  ⟨rfl, hk1, hk2.trans (Nat.sub_le _ _)⟩

lemma mem_ordersUpTo {k : Fin 3 → ℕ} {q : ℕ} (hk : multiIndexAbs k ≤ q) : k ∈ M8.ordersUpTo q := by
  rw [M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (k j))
    (Finset.mem_univ i)).trans hk)), hk⟩

lemma JumpData.testU_pos (D : JumpData S g₀ G₀ G G' L η t K qpol qstar qm) {x₀ : Λ} {ψ : Fin M → ℂ}
    (hψ : M3.IsUnitVec ψ) : 0 < heightLength (1 - t) η ^ 2 * M4.testU G₀ x₀ ψ := by
  have h1 : 0 < L⁻¹ := inv_pos.2 (by linarith [D.one_le])
  exact mul_pos (pow_pos D.h_pos 2) (h1.trans_le (D.testU_ge x₀ ψ hψ))

/-- The fourth-power test. -/
lemma JumpData.fourth (D : JumpData S g₀ G₀ G G' L η t K qpol qstar qm) (adj : Bool) (x₀ : Λ) {ψ : Fin M → ℂ}
    (hψ : M3.IsUnitVec ψ) :
    |M4.normFourth (M4.wJump L (heightLength (1 - t) η)) (if adj then G'ᴴ else G') x₀ ψ -
      M4.normFourth (M4.wJump L (heightLength (1 - t) η)) (if adj then Gᴴ else G) x₀ ψ| ≤ 32 * L ^ (-999 : ℝ) := by
  have hL0 : 0 < L := by linarith [D.one_le]
  have hw : 0 < M4.wJump L (heightLength (1 - t) η) := by
    have := D.h_pos; unfold M4.wJump; positivity
  have hB := siteBounds_ori _ 0 (D.site 0 (zero_mem_ordersUpTo _)) adj
  rw [QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (jumpDenominators_zero _ _ _),
    QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (jumpDenominators_zero _ _ _)] at hB
  obtain ⟨-, hB2, hB3⟩ := hB
  have hpre := ((D.pre _ (ori_mem adj G)).1 x₀ ψ hψ).1
  refine normFourth_sub_le hw (by positivity) (eps_le_one D.one_le) hψ ?_
    (fun x => (QD.Lib.PersistShared2.norm_block_le_compress _ x x₀).trans (hB2 x x₀))
    (b := L ^ (-1000 : ℝ) * heightLength (1 - t) η) ?_ (num_fourth D.one_le _)
  · unfold M4.normFourth
    rw [div_le_one hw]
    exact hpre.le
  · linarith [hB3 x₀, norm_nonneg (siteProj M x₀ * ((if adj then G'ᴴ else G') - (if adj then Gᴴ else G)))]

/-- The column test. -/
lemma JumpData.column (D : JumpData S g₀ G₀ G G' L η t K qpol qstar qm) (adj : Bool) (x₀ : Λ) {ψ : Fin M → ℂ}
    (hψ : M3.IsUnitVec ψ) {k : Fin 3 → ℕ} (hk1 : qstar ≤ multiIndexAbs k) (hk2 : multiIndexAbs k ≤ qm - 3) :
    |M4.normColumn (heightLength (1 - t) η) S g₀ G₀
        (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (if adj then G'ᴴ else G')) x₀ ψ -
      M4.normColumn (heightLength (1 - t) η) S g₀ G₀
        (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (if adj then Gᴴ else G)) x₀ ψ| ≤
      32 * L ^ (-999 : ℝ) := by
  have hL0 : 0 < L := by linarith [D.one_le]
  have hk := mem_ordersUpTo hk2
  obtain ⟨-, -, hB3⟩ := siteBounds_ori _ k (D.site k hk) adj
  have hpre := ((D.pre _ (ori_mem adj G)).1 x₀ ψ hψ).2 _ (mem_jumpTested hk1 hk2)
  have hc := D.testU_pos (x₀ := x₀) hψ
  set γ := M3.jumpDenominators L (heightLength (1 - t) 0) qstar
  have hpre' : M4.normColumn (heightLength (1 - t) η) S g₀ G₀ (orbDisplaceNorm γ k (if adj then Gᴴ else G)) x₀ ψ ≤ 1 := by
    unfold M4.normColumn
    rw [div_le_one hc]
    exact hpre.le
  have hcol : ‖(orbDisplaceNorm γ k (if adj then G'ᴴ else G') - orbDisplaceNorm γ k (if adj then Gᴴ else G)) *
      siteProj M x₀‖ ≤ L ^ (-1000 : ℝ) * heightLength (1 - t) η := by
    linarith [hB3 x₀, norm_nonneg (siteProj M x₀ *
      (orbDisplaceNorm γ k (if adj then G'ᴴ else G') - orbDisplaceNorm γ k (if adj then Gᴴ else G)))]
  have key := normColumn_sub_le hψ hc (by positivity) (eps_le_one D.one_le) D.K_nonneg D.weight_nonneg D.weight_le
    hpre' hcol (num_column D.one_le D.K_le (D.testU_ge x₀ ψ hψ))
  have : 0 ≤ L ^ (-999 : ℝ) := by positivity
  linarith

/-- The Schatten test on the box `Λ`. -/
lemma JumpData.schatten (D : JumpData S g₀ G₀ G G' L η t K qpol qstar qm) (adj : Bool) {k : Fin 3 → ℕ}
    (hk1 : qstar ≤ multiIndexAbs k) (hk2 : multiIndexAbs k ≤ qm - 3) :
    |M4.normSchatten (M4.fJump L) (heightLength (1 - t) η) qpol
        (M4.weightedDisplaced S g₀ (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (if adj then G'ᴴ else G')) Λ -
      M4.normSchatten (M4.fJump L) (heightLength (1 - t) η) qpol
        (M4.weightedDisplaced S g₀ (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (if adj then Gᴴ else G)) Λ| ≤
      32 * L ^ (-999 : ℝ) := by
  have hL0 : 0 < L := by linarith [D.one_le]
  set γ := M3.jumpDenominators L (heightLength (1 - t) 0) qstar
  obtain ⟨hB1, -, -⟩ := siteBounds_ori γ k (D.site k (mem_ordersUpTo hk2)) adj
  have hfh : 0 < M4.fJump L * heightLength (1 - t) η ^ 2 := by
    have := D.h_pos; unfold M4.fJump; positivity
  have hpre := ((D.pre _ (ori_mem adj G)).2 _ (mem_jumpTested hk1 hk2)).2 Λ rfl
  have hpre' : M4.normSchatten (M4.fJump L) (heightLength (1 - t) η) qpol
      (M4.weightedDisplaced S g₀ γ k (if adj then Gᴴ else G)) Λ ≤ 1 := by
    rw [normSchatten_self, div_le_one (by positivity)]
    rw [orbProjSet_self, Matrix.one_mul, Matrix.mul_one, max_self] at hpre
    exact pow_le_pow_left₀ (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _) hpre.le 2
  have hΦ := norm_weightedDisplaced_sub_le D.K_nonneg D.weight_le γ k (if adj then Gᴴ else G) (if adj then G'ᴴ else G')
  have hd := num_schatten D.one_le D.rank D.K_nonneg D.K_le (norm_nonneg _) hB1
  have key := normSchatten_sub_le D.qpol_pos hfh (by positivity) (eps_le_one D.one_le) hpre'
    ((mul_le_mul_of_nonneg_left hΦ (by positivity)).trans hd)
  have : 0 ≤ L ^ (-999 : ℝ) := by positivity
  linarith

/-- The normalized blocks. -/
lemma JumpData.block (D : JumpData S g₀ G₀ G G' L η t K qpol qstar qm) (adj : Bool) {k : Fin 3 → ℕ}
    (hk2 : multiIndexAbs k ≤ qm - 3) (x y : Λ) :
    matOpNorm (M4.normBlock (M4.bJump L)
        (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (if adj then G'ᴴ else G')) x y -
      M4.normBlock (M4.bJump L)
        (orbDisplaceNorm (M3.jumpDenominators L (heightLength (1 - t) 0) qstar) k (if adj then Gᴴ else G)) x y) ≤
      32 * L ^ (-999 : ℝ) := by
  have hL0 : 0 < L := by linarith [D.one_le]
  obtain ⟨-, hB2, -⟩ := siteBounds_ori _ k (D.site k (mem_ordersUpTo hk2)) adj
  have hb : 0 < M4.bJump L := by unfold M4.bJump; positivity
  refine (normBlock_sub_le hb _ _ x y).trans ((mul_le_mul_of_nonneg_left (hB2 x y) (by positivity)).trans ?_)
  exact num_block D.one_le

end QD.M8PersistClaim
