module

public import QD.Proofs.M8PersistClaim.TestsChange
public import QD.Defs.M8.Stopping
public import QD.Defs.M8.Weight
public import QD.Lib.BlockTools
public import QD.Lib.M8Shared
public import QD.Lib.PersistShared2

/-!
# One correction moves each normalized test by at most `32 ℓ_in^{-999}` (§13.3)

`SiteBounds a b c Z`: `‖Z‖ ≤ c`, `‖P_x Z P_y‖ ≤ a` and `‖P_x Z‖ + ‖Z P_x‖ ≤ b`, the form of the bounds of Lemma 13.7 on the
displaced change `∂G^{(k)}` (`a = ℓ_in^{-1000}`, `b = ℓ_in^{-1000} h`, `c = ℓ_in^{-1000} h²`). They pass to the adjoint
orientation (`SiteBounds.adj`). `jump_step`: if the strict tests hold before the correction ("the initial ratios at each step are
at most one"), the weight is at most `ℓ_in`, `U(ψ) ≥ ℓ_in⁻¹` and the dimension factor is at most `ℓ_in^{5·10⁻⁶}` ((8.6)), then
every absolute jump of a normalized test of (P3) at an order `q_* ≤ |k| ≤ q_max - 3` is at most `32 ℓ_in^{-999}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds of Lemma 13.7 on a displaced change, with the operator norm and the compressions to sites. -/
def SiteBounds (a b c : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ‖Z‖ ≤ c ∧ (∀ x y, ‖siteProj M x * Z * siteProj M y‖ ≤ a) ∧
    ∀ x, ‖siteProj M x * Z‖ + ‖Z * siteProj M x‖ ≤ b

lemma norm_smul_unit {μ : ℂ} (hμ : ‖μ‖ = 1) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ‖μ • Z‖ = ‖Z‖ := by
  rw [norm_smul, hμ, one_mul]

/-- The bounds pass to `μ Z^*` with `|μ| = 1`. -/
lemma SiteBounds.adj {a b c : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : SiteBounds a b c Z) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    SiteBounds a b c (μ • Zᴴ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hP := fun x : Λ => QD.Lib.M8Shared.conjTranspose_siteProj (M := M) x
  refine ⟨?_, fun x y => ?_, fun x => ?_⟩
  · rw [norm_smul_unit hμ, Matrix.l2_opNorm_conjTranspose]; exact h1
  · have e : siteProj M x * (μ • Zᴴ) * siteProj M y = μ • (siteProj M y * Z * siteProj M x)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, hP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e, norm_smul_unit hμ, Matrix.l2_opNorm_conjTranspose]
    exact h2 y x
  · have e1 : siteProj M x * (μ • Zᴴ) = μ • (Z * siteProj M x)ᴴ := by
      rw [Matrix.conjTranspose_mul, hP, Matrix.mul_smul]
    have e2 : (μ • Zᴴ) * siteProj M x = μ • (siteProj M x * Z)ᴴ := by
      rw [Matrix.conjTranspose_mul, hP, Matrix.smul_mul]
    rw [e1, e2, norm_smul_unit hμ, norm_smul_unit hμ, Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    linarith [h3 x]

/-- The displaced change in either orientation. -/
lemma siteBounds_ori {a b c : ℝ} (γ : ℕ → ℝ) (k : Fin 3 → ℕ) {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : SiteBounds a b c (orbDisplaceNorm γ k (G' - G))) (adj : Bool) :
    SiteBounds a b c (orbDisplaceNorm γ k (if adj then G'ᴴ else G') - orbDisplaceNorm γ k (if adj then Gᴴ else G)) := by
  cases adj
  · simpa [QD.Lib.PersistShared2.orbDisplaceNorm_sub] using h
  · have e : orbDisplaceNorm γ k G'ᴴ - orbDisplaceNorm γ k Gᴴ =
        ((-1 : ℂ) ^ multiIndexAbs k) • (orbDisplaceNorm γ k (G' - G))ᴴ := by
      rw [QD.Lib.orbDisplaceNorm_conjTranspose, QD.Lib.orbDisplaceNorm_conjTranspose, QD.Lib.PersistShared2.orbDisplaceNorm_sub,
        Matrix.conjTranspose_sub, smul_sub]
    simp only [↓reduceIte]
    rw [e]
    exact h.adj (by simp)

lemma zero_mem_ordersUpTo (q : ℕ) : (0 : Fin 3 → ℕ) ∈ M8.ordersUpTo q := by
  rw [M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset]
  simp [multiIndexAbs]

lemma jumpDenominators_zero (L ht : ℝ) (qstar : ℕ) : M3.jumpDenominators L ht qstar 0 = 1 := by
  simp [M3.jumpDenominators]

/-! ### Numerics with `ε = ℓ_in^{-999}` -/

section Numerics

variable {L : ℝ}

lemma rpow_sq' (hL : 0 < L) (a : ℝ) : (L ^ a) ^ 2 = L ^ (2 * a) := by
  rw [← Real.rpow_mul_natCast hL.le]
  congr 1
  push_cast
  ring

lemma num_fourth (hL : 1 ≤ L) (h : ℝ) :
    (L ^ (-1000 : ℝ)) ^ 2 * (L ^ (-1000 : ℝ) * h) ^ 2 ≤ (L ^ (-999 : ℝ)) ^ 4 * M4.wJump L h := by
  have hL0 : 0 < L := by linarith
  have e1 : (L ^ (-1000 : ℝ)) ^ 2 * (L ^ (-1000 : ℝ) * h) ^ 2 = L ^ (-4000 : ℝ) * h ^ 2 := by
    rw [mul_pow, ← mul_assoc, ← pow_add, ← Real.rpow_mul_natCast hL0.le]
    norm_num
  have e2 : (L ^ (-999 : ℝ)) ^ 4 * M4.wJump L h = L ^ (-3996 + -(8 / 100) : ℝ) * h ^ 2 := by
    rw [M4.wJump, ← Real.rpow_mul_natCast hL0.le, ← mul_assoc, ← Real.rpow_add hL0]
    norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (sq_nonneg h)

lemma num_column (hL : 1 ≤ L) {K U h : ℝ} (hK : K ≤ L) (hU : L⁻¹ ≤ U) :
    K * (L ^ (-1000 : ℝ) * h) ^ 2 ≤ (L ^ (-999 : ℝ)) ^ 2 * (h ^ 2 * U) := by
  have hL0 : 0 < L := by linarith
  have e1 : (L ^ (-1000 : ℝ) * h) ^ 2 = L ^ (-2000 : ℝ) * h ^ 2 := by
    rw [mul_pow, rpow_sq' hL0]; norm_num
  have e2 : (L ^ (-999 : ℝ)) ^ 2 = L * L ^ (-2000 : ℝ) * L := by
    rw [rpow_sq' hL0, show L * L ^ (-2000 : ℝ) * L = L ^ (1 : ℝ) * L ^ (-2000 : ℝ) * L ^ (1 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  rw [e1, e2]
  have hp : 0 ≤ L ^ (-2000 : ℝ) * h ^ 2 := by positivity
  have hU' : 1 ≤ L * U := by rwa [inv_le_iff_one_le_mul₀' hL0] at hU
  calc K * (L ^ (-2000 : ℝ) * h ^ 2) ≤ L * (L ^ (-2000 : ℝ) * h ^ 2) := mul_le_mul_of_nonneg_right hK hp
    _ ≤ L * (L ^ (-2000 : ℝ) * h ^ 2) * (L * U) := le_mul_of_one_le_right (by positivity) hU'
    _ = L * L ^ (-2000 : ℝ) * L * (h ^ 2 * U) := by ring

lemma num_schatten (hL : 1 ≤ L) {N K X h : ℝ} (hN : N ≤ L ^ (5 / 10 ^ 6 : ℝ)) (hK0 : 0 ≤ K) (hK : K ≤ L)
    (hX0 : 0 ≤ X) (hX : X ≤ L ^ (-1000 : ℝ) * h ^ 2) : N * (K * X) ≤ L ^ (-999 : ℝ) * (M4.fJump L * h ^ 2) := by
  have hL0 : 0 < L := by linarith
  have h1 : K * X ≤ L ^ (-999 : ℝ) * h ^ 2 := by
    calc K * X ≤ L * (L ^ (-1000 : ℝ) * h ^ 2) := mul_le_mul hK hX hX0 hL0.le
      _ = L ^ (-999 : ℝ) * h ^ 2 := by
        rw [← mul_assoc, mul_comm L, ← Real.rpow_add_one hL0.ne']; norm_num
  calc N * (K * X) ≤ L ^ (5 / 10 ^ 6 : ℝ) * (L ^ (-999 : ℝ) * h ^ 2) :=
        mul_le_mul hN h1 (by positivity) (by positivity)
    _ ≤ M4.fJump L * (L ^ (-999 : ℝ) * h ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)
    _ = _ := by ring

lemma num_block (hL : 1 ≤ L) : (M4.bJump L)⁻¹ * L ^ (-1000 : ℝ) ≤ 32 * L ^ (-999 : ℝ) := by
  have hL0 : 0 < L := by linarith
  rw [M4.bJump, ← Real.rpow_neg hL0.le, neg_neg, ← Real.rpow_add hL0]
  have : L ^ (1 / 100 + -1000 : ℝ) ≤ L ^ (-999 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have : 0 ≤ L ^ (-999 : ℝ) := by positivity
  linarith

lemma eps_le_one (hL : 1 ≤ L) : L ^ (-999 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)

end Numerics

end QD.M8PersistClaim
