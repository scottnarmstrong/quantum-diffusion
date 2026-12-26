module

public import QD.Proofs.Inputchange.Setup
public import QD.Defs.Setting.Inputs

/-!
# Proposition 12.3: polynomial weights against exponential decay (Step 2)

"Beyond `J⁵` use the exponential estimate at both endpoints of the segment, with `N > 2q₀ + 1000` to absorb the weights and the
sums." Here the exponential estimate is the block decay at an old solution (`Old.block_le`: `‖G_{xy}‖ ≤ 4J³e^{-κ|x-y|_∞}`,
`κ = J^{-9}`), and the weights are absorbed by `(1+t)^k e^{-κt} ≤ k! e^κ κ^{-k}` (`pow_mul_exp_le`): every loss is a fixed power of
`J`, never a power of `|Λ|`. Also the lower bound `p_J(x,y) ≥ (1 + |x-y|_∞)^{-(q+1)}` of the profile (`profile_ge`), and the
absolute row sums of a matrix with polynomially weighted exponential decay (`weighted_row_le`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `(1+t)^k e^{-κt} ≤ k! e^κ κ^{-k}`. -/
lemma pow_mul_exp_le {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (k : ℕ) :
    (1 + t) ^ k * Real.exp (-(κ * t)) ≤ k.factorial * Real.exp κ / κ ^ k := by
  have h := Real.pow_div_factorial_le_exp (x := κ * (1 + t)) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  have e : Real.exp (κ * (1 + t)) * Real.exp (-(κ * t)) = Real.exp κ := by
    rw [← Real.exp_add]
    ring_nf
  calc (1 + t) ^ k * Real.exp (-(κ * t)) * κ ^ k = (κ * (1 + t)) ^ k * Real.exp (-(κ * t)) := by
        rw [mul_pow]
        ring
    _ ≤ Real.exp (κ * (1 + t)) * k.factorial * Real.exp (-(κ * t)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = k.factorial * Real.exp κ := by rw [mul_right_comm, e, mul_comm]

/-- **The profile from below**: `p_J(x,y) ≥ (1 + |x-y|_∞)^{-(q+1)}` when `C_pr q J ≥ 1`. -/
lemma profile_ge {Cpr J : ℝ} {q : ℕ} (hq : 1 ≤ Cpr * q * J) (x y : Fin 3 → ℤ) :
    ((1 + (supDist x y : ℝ)) ^ (q + 1))⁻¹ ≤ profile Cpr q J x y := by
  set d : ℝ := (supDist x y : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : 1 ≤ 1 + d := by linarith
  have hc : 0 < Cpr * q * J := by linarith
  have hle : 1 + d / (Cpr * q * J) ≤ 1 + d := by
    have : d / (Cpr * q * J) ≤ d := div_le_self hd hq
    linarith
  have a1 : (1 + d) ^ (-(1 : ℝ)) ≤ (1 + d) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have a2 : (1 + d) ^ (-(q : ℝ)) ≤ (1 + d / (Cpr * q * J)) ^ (-((q : ℝ) / 2)) := by
    calc (1 + d) ^ (-(q : ℝ)) ≤ (1 + d) ^ (-((q : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith)
      _ ≤ (1 + d / (Cpr * q * J)) ^ (-((q : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith)
  have e : ((1 + d) ^ (q + 1))⁻¹ = (1 + d) ^ (-(1 : ℝ)) * (1 + d) ^ (-(q : ℝ)) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    push_cast
    ring_nf
  rw [e, profile]
  exact mul_le_mul a1 a2 (by positivity) (by positivity)

/-- The absolute row sums of a matrix with polynomially weighted exponential decay. -/
lemma weighted_row_le {A : Matrix Λ Λ ℂ} {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ) (k : ℕ)
    (hA : ∀ x y, ‖A x y‖ ≤ c * ((1 + (supDist x.1 y.1 : ℝ)) ^ k * Real.exp (-(κ * supDist x.1 y.1)))) (r : ℕ)
    (x : Λ) :
    ∑ y, ‖A x y‖ ≤ c * (k.factorial * Real.exp (κ / 2) / (κ / 2) ^ k) *
      (((2 * r + 1) ^ 3 : ℕ) + Fintype.card Λ * Real.exp (-(κ / 2 * r))) := by
  have hent : ∀ y : Λ, ‖A x y‖ ≤ c * (k.factorial * Real.exp (κ / 2) / (κ / 2) ^ k) *
      Real.exp (-(κ / 2 * supDist x.1 y.1)) := by
    intro y
    refine (hA x y).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have h := pow_mul_exp_le (κ := κ / 2) (by positivity) (Nat.cast_nonneg (supDist x.1 y.1)) k
    have e : Real.exp (-(κ * supDist x.1 y.1)) =
        Real.exp (-(κ / 2 * supDist x.1 y.1)) * Real.exp (-(κ / 2 * supDist x.1 y.1)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun y _ => hent y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_exp_le x.1 (by positivity) r) (by positivity)

/-- The conjugation data at an old solution. -/
lemma Old.conjData {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) (hS : WalkFacts S) (hJ : 4000 ≤ J) :
    ConjData (shiftedArg H S (timeOf J) z g) ((J ^ 9)⁻¹) (2 * J) (2 * J ^ 3) := by
  obtain ⟨n1, n2, -, -⟩ := conj_numbers hJ
  have hJ0 : 0 < J := by linarith
  exact ⟨isRangeOne_shiftedArg h.range S _ z g, h.sol.1, by positivity, n1, by positivity,
    by rw [offPart_shiftedArg]; exact (norm_offPart_le H).trans (by linarith [h.normH]),
    h.norm_res_le hS (by linarith), n2⟩

/-- **The blocks of the resolvent at an old solution decay**: `‖G_{xy}‖ ≤ 4J³ e^{-|x-y|_∞/J⁹}`. -/
lemma Old.block_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) (hS : WalkFacts S) (hJ : 4000 ≤ J) (x y : Λ) :
    ‖block (shiftedResolvent H S (timeOf J) z g) x y‖ ≤ 4 * J ^ 3 * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 y.1)) := by
  have hc := h.conjData hS hJ
  have := norm_block_inv_le hc.range hc.unit hc.κ0 hc.κ1 hc.b₂0 hc.off hc.inv hc.small x y
  rw [shiftedResolvent]
  linarith

/-- The block of an adjoint. -/
lemma norm_block_conjTranspose (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : ‖block Zᴴ y x‖ = ‖block Z x y‖ := by
  have e : block Zᴴ y x = (block Z x y)ᴴ := by
    ext a b
    simp [block, Matrix.conjTranspose_apply]
  rw [e, Matrix.l2_opNorm_conjTranspose]

end QD.Inputchange
