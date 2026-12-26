module

public import QD.Lib.M8GoodSet.Bulk
public import QD.Lib.DistWalkNorm
public import QD.Lib.ModDirection
public import QD.Lib.TransposeBasics

/-!
# The gap bound `‖𝓘‖ + τ‖X⁺‖ ≤ 6` ((6.17), §6.4)

On the bulk, from the distances of Proposition 11.1: `‖𝓘‖ ≤ 2` by the Neumann series once
`distSame ≤ 1/4`
(`QD.Lib.M8GoodSet.norm_traceSolve_le_two_bulk`), and `τ‖X⁺‖ ≤ 4τh² ≤ 4` once `distFromWalk < 3`
(`QD.Lib.DistWalkNorm.opNorm_twoRes_le`). The adjoint `G^*` has the same bound: `𝓘(G^*) = conj 𝓘(G)` and
`X⁺(G^*) = X⁺(G)ᵀ`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `X⁺(G^*) = X⁺(G)ᵀ`. -/
lemma twoRes_conjTranspose_self (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes Gᴴ Gᴴᴴ = (twoRes G Gᴴ)ᵀ := by
  ext x y
  change (M : ℂ)⁻¹ * ∑ a, ∑ b, Gᴴ (x, a) (y, b) * Gᴴᴴ (y, b) (x, a) =
    (M : ℂ)⁻¹ * ∑ a, ∑ b, G (y, a) (x, b) * Gᴴ (x, b) (y, a)
  rw [Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, star_star, mul_comm]

/-- `‖A.map star‖ = ‖A‖`. -/
lemma norm_map_star (A : Matrix Λ Λ ℂ) : ‖A.map star‖ = ‖A‖ := by
  have e : A.map star = (Aᴴ)ᵀ := by
    ext x y
    simp [Matrix.conjTranspose_apply]
  rw [e, QD.Lib.TransposeBasics.norm_transpose_eq, Matrix.l2_opNorm_conjTranspose]

/-- `‖X - K‖ ≤ εh²` from `(τ + η)‖X - K‖ ≤ ε` (the bound `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²` of (8.9)). -/
lemma matOpNorm_sub_le_of_distSame {σ : Type*} [Fintype σ] [DecidableEq σ] {τ η ε : ℝ} (hpos : 0 < τ + η)
    {X K : Matrix σ σ ℂ} (hd : distSame τ η X K ≤ ε) : matOpNorm (X - K) ≤ ε * heightLength τ η ^ 2 := by
  rw [QD.Lib.HeightLength.heightLength_sq hpos, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hd

/-- **The gap bound** for `G` and `G^*`, from the two distances of Proposition 11.1 at one upper parameter.
-/
theorem gap_bound {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1) {c : Cond}
    (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J s : ℝ} (hL : 1024 / (4 - A ^ 2) ≤ J)
    (hs : timeOf J ≤ s) (hs1 : s ≤ 1) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒬 : Matrix Λ Λ ℂ} {g g' : Λ → ℂ}
    (hd₁ : distSame (1 - s) z.im (twoRes G G)
      (walkKernel (walkMatrix c Λ) s (scStieltjes z) (scStieltjes z)) ≤ 1 / 4)
    (hd₂ : distFromWalk (walkMatrix c Λ) 𝒬 s z (conj z) (scStieltjes z) (scStieltjes (conj z)) g g'
      (twoRes G Gᴴ) < ENNReal.ofReal 3) :
    matOpNorm (traceSolve (walkMatrix c Λ) s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ 6 ∧
      matOpNorm (traceSolve (walkMatrix c Λ) s Gᴴ) + (1 - s) * matOpNorm (twoRes Gᴴ Gᴴᴴ) ≤ 6 := by
  have h₁ : ‖traceSolve (walkMatrix c Λ) s G‖ ≤ 2 :=
    QD.Lib.M8GoodSet.norm_traceSolve_le_two_bulk hA hre him him1 hc hdeg hL (by rwa [M8.startTime, ← timeOf])
      hs1 (by norm_num) hd₁
  have hS := (QD.Lib.M8GoodSet.walk_facts c hc hdeg (Λ := Λ)).2.2
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have hL0 : 0 < 1024 / (4 - A ^ 2) := div_pos (by norm_num) (by nlinarith)
  have hJ0 : (0 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hs0 : 0 ≤ s := by
    have : timeOf J = 1 - J ^ (-2 : ℝ) := rfl
    have hJ1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by
      have : (256 : ℝ) ≤ 1024 / (4 - A ^ 2) := by
        rw [le_div_iff₀ (by nlinarith)]
        nlinarith
      linarith) (by norm_num)
    linarith
  have h₂ := QD.Lib.DistWalkNorm.opNorm_twoRes_le hS hA hre him him1 hs0 hs1 (by norm_num) hd₂
  have hτ : 0 ≤ 1 - s := by linarith
  have h₃ : (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ 4 := by
    have hpos : 0 < 1 - s + z.im := by linarith
    have hh := QD.Lib.HeightLength.heightLength_sq hpos
    rw [hh] at h₂
    have : (1 - s) * (1 - s + z.im)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h₂ hτ]
  simp only [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h₃ ⊢
  rw [QD.Lib.traceSolve_conjTranspose, norm_map_star, twoRes_conjTranspose_self,
    QD.Lib.TransposeBasics.norm_transpose_eq]
  exact ⟨by linarith, by linarith⟩

end QD.RowsEvolution
