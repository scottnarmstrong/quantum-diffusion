module

public import QD.Proofs.M9Tails.GSpread
public import QD.Proofs.M9Tails.Trial
public import QD.Lib.ProfileBounds
public import QD.Lib.MatrixNorms
public import QD.Defs.M1.Shifted

/-!
# Lemma 14.18: the inputs of the tails in the setting of Lemma 14.17 (proof of Lemma 14.18)

* `G⁻¹ + diag(d) = G'⁻¹ = G̃⁻¹ + V` with `d = τ S(g - g̃)` (`shiftedArg_split`);
* `∑_u p_J(x,u) ‖d_u‖ ≤ √54 C_pr q J τ ω` when `∑_u |g_u - g̃_u|² ≤ ω²` (Cauchy-Schwarz against a row of the profile);
* `‖Ψ‖ ≤ ‖V‖ + ‖V‖² |𝒜|² K'` for blocks of `G'` at most `K'`, and `‖Υ'‖ ≤ |𝒜|² c` for blocks of `G̃` beyond `ρ` at most `c`;
* the profile beyond a distance `R` is at most `(1 + R/(C_pr q J))^{-q/2}`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `G⁻¹ + diag(τ S(g - g̃)) = G̃⁻¹ + V`. -/
lemma shiftedArg_split (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g gt : Λ → ℂ) :
    shiftedArg H S s z g + orbDiag (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ (g - gt))) = shiftedArg (H - V) S s z gt + V := by
  have e : ((1 - s : ℝ) : ℂ) • orbDiag (M := M) (cplx S *ᵥ g) =
      ((1 - s : ℝ) : ℂ) • orbDiag (M := M) (cplx S *ᵥ gt) + orbDiag (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ (g - gt))) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, orbDiag, Matrix.diagonal_apply]
    split_ifs
    · simp only [Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · simp
  simp only [shiftedArg]
  rw [e]
  abel

/-- The difference of the trace fields: `‖gₓ - g̃ₓ‖ ≤ ‖Gₓₓ - G̃ₓₓ‖`. -/
lemma norm_sub_le_block {G Gt : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gt : Λ → ℂ} (hg : ∀ x, g x = siteTrace G x)
    (hgt : ∀ x, gt x = siteTrace Gt x) (x : Λ) : ‖g x - gt x‖ ≤ ‖block G x x - block Gt x x‖ := by
  rw [hg, hgt, ← QD.Lib.M9RemovalBlocks.block_sub]
  refine le_trans (le_of_eq ?_) (QD.Lib.M9RemovalBlocks.norm_siteTrace_le (G - Gt) x)
  congr 1
  simp [siteTrace, mul_sub, Finset.sum_sub_distrib]

/-- **The insertion sums** `∑_u p_J(x,u)‖d_u‖ ≤ √54 C_pr q J τ ω`. -/
lemma sum_profile_insert_le {Cpr q J τ ω : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J)
    (hτ : 0 ≤ τ) (hω : 0 ≤ ω) {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {w : Λ → ℂ} (hw : ∑ u, ‖w u‖ ^ 2 ≤ ω ^ 2)
    (x : Fin 3 → ℤ) :
    ∑ u : Λ, profile Cpr q J x u.1 * ‖((τ : ℂ) • (cplx S *ᵥ w)) u‖ ≤ √54 * (Cpr * q * J) * τ * ω := by
  have h1 := QD.Lib.M9RemovalProfile.sum_profile_mul_sq_le (Λ := Λ) hC hq hJ hL x
    (fun u => ‖((τ : ℂ) • (cplx S *ᵥ w)) u‖)
  have h2 : ∑ u : Λ, ‖((τ : ℂ) • (cplx S *ᵥ w)) u‖ ^ 2 ≤ τ ^ 2 * ω ^ 2 := by
    have h3 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (cplx S) w
    have e : ∀ u, ‖((τ : ℂ) • (cplx S *ᵥ w)) u‖ ^ 2 = τ ^ 2 * ‖(cplx S *ᵥ w) u‖ ^ 2 := fun u => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ, mul_pow]
    simp_rw [e, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (sq_nonneg _)
    calc ‖cplx S‖ ^ 2 * ∑ j, ‖w j‖ ^ 2 ≤ 1 * ω ^ 2 := by
          refine mul_le_mul ?_ hw (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          exact pow_le_one₀ (norm_nonneg _) hS
      _ = ω ^ 2 := one_mul _
  have hS0 : 0 ≤ ∑ u : Λ, profile Cpr q J x u.1 * ‖((τ : ℂ) • (cplx S *ᵥ w)) u‖ :=
    sum_nonneg fun u _ => mul_nonneg (QD.Lib.M9RemovalProfile.profile_pos (by linarith) _ _).le (norm_nonneg _)
  have h4 : (∑ u : Λ, profile Cpr q J x u.1 * ‖((τ : ℂ) • (cplx S *ᵥ w)) u‖) ^ 2 ≤
      (√54 * (Cpr * q * J) * τ * ω) ^ 2 := by
    refine h1.trans ?_
    have e : (√54 * (Cpr * q * J) * τ * ω) ^ 2 = 54 * (Cpr * q * J) ^ 2 * (τ ^ 2 * ω ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).1 h4

/-- The norm of `P_𝒜 Z P_𝒜` is at most `|𝒜|² K` for blocks of `Z` at most `K`. -/
lemma norm_proj_mul_proj_le {A : Finset (Fin 3 → ℤ)} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hZ : ∀ x y, ‖block Z x y‖ ≤ K) : ‖orbProjSet M A * Z * orbProjSet M A‖ ≤ (A.card : ℝ) ^ 2 * K := by
  refine (QD.Lib.M9RemovalBlocks.norm_le_sum_blocks _).trans
    (QD.Lib.M9RemovalSupport.sum_sum_le_card_sq hK _ fun u v => ?_)
  rw [QD.Lib.M9RemovalSupport.block_mul_proj, QD.Lib.M9RemovalSupport.block_proj_mul]
  by_cases hu : u.1 ∈ A <;> by_cases hv : v.1 ∈ A <;> simp [hu, hv, hZ u v]

/-- **The size of `Ψ`**: `‖Ψ‖ ≤ ‖V‖ + ‖V‖² |𝒜|² K'`. -/
lemma norm_psiOf_le {At V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {v K' : ℝ}
    (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A) (hv : ‖V‖ ≤ v) (hK' : 0 ≤ K')
    (hG' : ∀ x y, ‖block (At + V)⁻¹ x y‖ ≤ K') : ‖psiOf At V‖ ≤ v + v ^ 2 * ((A.card : ℝ) ^ 2 * K') := by
  obtain ⟨h1, h2⟩ := QD.Lib.M9RemovalSupport.proj_mul_of_support (M := M) hVA
  have e : V * (orbProjSet M A * (At + V)⁻¹ * orbProjSet M A) * V = V * (At + V)⁻¹ * V := by
    calc V * (orbProjSet M A * (At + V)⁻¹ * orbProjSet M A) * V
        = (V * orbProjSet M A) * (At + V)⁻¹ * (orbProjSet M A * V) := by simp only [Matrix.mul_assoc]
      _ = V * (At + V)⁻¹ * V := by rw [h1, h2]
  have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
  rw [psiOf, ← e]
  refine (norm_sub_le _ _).trans (add_le_add hv ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h3 := norm_proj_mul_proj_le (A := A) hK' hG'
  calc ‖V * (orbProjSet M A * (At + V)⁻¹ * orbProjSet M A)‖ * ‖V‖ ≤ (v * ((A.card : ℝ) ^ 2 * K')) * v := by
        refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hv h3 (norm_nonneg _) hv0)) hv
          (norm_nonneg _) (by positivity)
    _ = v ^ 2 * ((A.card : ℝ) ^ 2 * K') := by ring

/-- **The size of `Υ'`**: `‖Υ'‖ ≤ |𝒜|² c` for blocks of `G̃` beyond `ρ` at most `c`. -/
lemma norm_gBetween_le {At : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {A : Finset (Fin 3 → ℤ)} {ρ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hfar : ∀ x y : Λ, (ρ : ℝ) < supDist x.1 y.1 → ‖block At⁻¹ x y‖ ≤ c) :
    ‖gBetween ρ A At‖ ≤ (A.card : ℝ) ^ 2 * c := by
  refine (QD.Lib.M9RemovalBlocks.norm_le_sum_blocks _).trans
    (QD.Lib.M9RemovalSupport.sum_sum_le_card_sq hc _ fun u v => ?_)
  by_cases h : block (gBetween ρ A At) u v = 0
  · rw [h, norm_zero]
    split_ifs <;> simp [hc]
  · obtain ⟨hu, hv, hd⟩ := gBetween_far h
    simp only [hu, hv, and_self, ↓reduceIte]
    exact (norm_block_gBetween_le u v).trans (hfar u v hd)

/-- The profile beyond the distance `R`. -/
lemma profile_le_far {Cpr q J R : ℝ} (hC : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) {x y : Fin 3 → ℤ}
    (h : R < (supDist x y : ℝ)) (hR : 0 ≤ R) :
    profile Cpr q J x y ≤ (1 + R / (Cpr * q * J)) ^ (-(q / 2)) := by
  refine (QD.Lib.ProfileBounds.profile_le hC hq hJ x y).trans ?_
  have hL : 0 ≤ Cpr * q * J := by positivity
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)

/-- The profile at distance above `ρ` is at most `(1 + ρ)^{-1/2}`. -/
lemma profile_le_near {Cpr q J ρ : ℝ} (hC : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) {x y : Fin 3 → ℤ}
    (h : ρ < (supDist x y : ℝ)) (hρ : 0 ≤ ρ) : profile Cpr q J x y ≤ (1 + ρ) ^ (-(1 / 2 : ℝ)) := by
  have hL : 0 ≤ Cpr * q * J := by positivity
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  unfold profile
  have h1 : (1 + (supDist x y : ℝ) / (Cpr * q * J)) ^ (-(q / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)
  have h2 : (1 + (supDist x y : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (1 + ρ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  calc (1 + (supDist x y : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 + (supDist x y : ℝ) / (Cpr * q * J)) ^ (-(q / 2))
      ≤ (1 + ρ) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul h2 h1 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    _ = (1 + ρ) ^ (-(1 / 2 : ℝ)) := mul_one _

end QD.M9Tails
