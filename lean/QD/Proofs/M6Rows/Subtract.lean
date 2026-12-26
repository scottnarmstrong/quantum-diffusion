module

public import QD.Proofs.M6Rows.Rows

/-!
# Lemma 10.11, Step 2: the subtracted continuation identities

`subtract`: (10.42) (proof of Lemma 10.11), `X̄ - K' = Z + δ X S (X̄ - K') + δ Z S K'` for `X̄ = X + δ X S X̄`,
`K' = K + δ K S K'` and `Z = X - K`. `rowNorm_mul_centred_le`: the last term with the row at `x` subtracted from every row of `K'`
. `sum_mul_eq`, `sum_mul_weight_le`: the signed sum and the weighted absolute sum of the coefficients
`w_y = (Z S)_{xy}` ((10.44)). `mass_identity`: the reference Ward equation subtracted from (5.3).
-/

@[expose] public section

open scoped Matrix

namespace QD.M6Rows

variable {n : Type*} [Fintype n]

/-- (10.42). -/
lemma subtract {X K X' K' Sc : Matrix n n ℂ} {δ : ℂ} (hX : X' = X + δ • (X * Sc * X'))
    (hK : K' = K + δ • (K * Sc * K')) :
    X' - K' = (X - K) + δ • (X * Sc * (X' - K')) + δ • ((X - K) * Sc * K') := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, smul_sub, smul_sub]
  calc X' - K' = (X + δ • (X * Sc * X')) - (K + δ • (K * Sc * K')) := by rw [← hX, ← hK]
    _ = _ := by abel

/-- The row of `A K'` with the row of `K'` at `x` subtracted from every row (proof of Lemma 10.11).
-/
lemma rowNorm_mul_centred_le (A K' : Matrix n n ℂ) (x : n) :
    rowNorm (A * K') x ≤ ‖∑ y, A x y‖ * rowNorm K' x + ∑ y, ‖A x y‖ * √(∑ w, ‖K' y w - K' x w‖ ^ 2) := by
  have e : (WithLp.toLp 2 ((A * K') x) : EuclideanSpace ℂ n) =
      (∑ y, A x y) • (WithLp.toLp 2 (K' x) : EuclideanSpace ℂ n) +
        ∑ y, A x y • (WithLp.toLp 2 (K' y - K' x) : EuclideanSpace ℂ n) := by
    ext w
    simp only [Matrix.mul_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.sub_apply,
      smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [rowNorm_eq_norm, e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, ← rowNorm_eq_norm]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_smul, EuclideanSpace.norm_eq]
    rfl

/-- The signed sum of the coefficients `w_y = (Z S)_{xy}` for row sums of `S` equal to one. -/
lemma sum_mul_eq (Z Sc : Matrix n n ℂ) (hS : ∀ u, ∑ y, Sc u y = 1) (x : n) : ∑ y, (Z * Sc) x y = ∑ u, Z x u := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, hS u, mul_one]

/-- The weighted absolute sum of the coefficients `w_y = (Z S)_{xy}`, for a weight that changes by at most a factor along the
steps of `S`. -/
lemma sum_mul_weight_le (Z Sc : Matrix n n ℂ) (ω ν : n → ℝ) (hω : ∀ y, 0 ≤ ω y) (hν : ∀ u, 0 ≤ ν u)
    (hS : ∀ u y, Sc u y ≠ 0 → ω y ≤ ν u) (hrow : ∀ u, ∑ y, ‖Sc u y‖ ≤ 1) (x : n) :
    ∑ y, ‖(Z * Sc) x y‖ * ω y ≤ ∑ u, ‖Z x u‖ * ν u := by
  calc ∑ y, ‖(Z * Sc) x y‖ * ω y ≤ ∑ y, ∑ u, ‖Z x u‖ * (‖Sc u y‖ * ω y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h1 : ‖(Z * Sc) x y‖ ≤ ∑ u, ‖Z x u‖ * ‖Sc u y‖ := by
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun u _ => norm_mul _ _)
        calc ‖(Z * Sc) x y‖ * ω y ≤ (∑ u, ‖Z x u‖ * ‖Sc u y‖) * ω y := mul_le_mul_of_nonneg_right h1 (hω y)
          _ = _ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ u, ‖Z x u‖ * ∑ y, ‖Sc u y‖ * ω y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ u, ‖Z x u‖ * ν u := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ∑ y, ‖Sc u y‖ * ω y ≤ ∑ y, ‖Sc u y‖ * ν u := by
              refine Finset.sum_le_sum fun y _ => ?_
              by_cases h : Sc u y = 0
              · simp [h]
              · exact mul_le_mul_of_nonneg_left (hS u y h) (norm_nonneg _)
          _ = (∑ y, ‖Sc u y‖) * ν u := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ν u := mul_le_mul_of_nonneg_right (hrow u) (hν u)
          _ = ν u := one_mul _

/-- The reference Ward equation subtracted from (5.3) (proof of Lemma 10.11): with `κ = Δ + τ v_*`,
`κ ((X - K) 𝟙)_x = (v - v_*)_x - τ (X S (v - v_*))_x`. -/
lemma mass_identity {X K Sc : Matrix n n ℂ} {v : n → ℂ} {Δ τ vs : ℂ}
    (hX : X *ᵥ (fun y => Δ + τ * (Sc *ᵥ v) y) = v) (hK : K *ᵥ (fun _ => Δ + τ * vs) = fun _ => vs)
    (hS : Sc *ᵥ (fun _ => vs) = fun _ => vs) (x : n) :
    (Δ + τ * vs) * ∑ u, (X - K) x u = (v x - vs) - τ * ((X * Sc) *ᵥ fun y => v y - vs) x := by
  have e1 : (fun _ : n => Δ + τ * vs) = (fun y => Δ + τ * (Sc *ᵥ v) y) - τ • (Sc *ᵥ fun y => v y - vs) := by
    have e2 : (Sc *ᵥ fun y => v y - vs) = Sc *ᵥ v - fun _ => vs := by
      rw [show (fun y => v y - vs) = v - fun _ => vs from rfl, Matrix.mulVec_sub, hS]
    rw [e2]
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e3 : X *ᵥ (fun _ : n => Δ + τ * vs) = v - τ • ((X * Sc) *ᵥ fun y => v y - vs) := by
    rw [e1, Matrix.mulVec_sub, Matrix.mulVec_smul, hX, Matrix.mulVec_mulVec]
  have e4 : (Δ + τ * vs) * ∑ u, (X - K) x u = (X *ᵥ fun _ => Δ + τ * vs) x - (K *ᵥ fun _ => Δ + τ * vs) x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [e4, e3, hK]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end QD.M6Rows
