module

public import QD.Proofs.Schatten.Cover
public import QD.Lib.BlockSum
public import QD.Lib.Walk
public import QD.Lib.BlockNorm

/-!
# The far part of the noise (Step 2)

Step 2 of the proof of Lemma 8.18: the entries of the weighted noise between two sets of sites at distance
more than `d` are exponentially small when the blocks of the resolvent decay exponentially ((8.23)) and the noise directions
have range one; hence both concatenations of the far part are small in Hilbert–Schmidt norm.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma matOpNorm_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : matOpNorm A = ‖A‖ := by
  rw [matOpNorm, Matrix.cstar_norm_def]

lemma norm_entry_le_block (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p r : Λ × Fin M) :
    ‖Z p r‖ ≤ ‖block Z p.1 r.1‖ :=
  QD.Lib.Walk.norm_entry_le_norm (block Z p.1 r.1) p.2 r.2

lemma norm_block_triple_le (A U B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖block (A * U * B) x y‖ ≤ ∑ x', ∑ y', ‖block A x x'‖ * ‖block U x' y'‖ * ‖block B y' y‖ := by
  rw [QD.Lib.BlockSum.block_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y', ‖block (A * U) x y' * block B y' y‖ ≤ ∑ y', (∑ x', ‖block A x x'‖ * ‖block U x' y'‖) * ‖block B y' y‖ := by
        refine Finset.sum_le_sum fun y' _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [QD.Lib.BlockSum.block_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => norm_mul_le _ _)
    _ = _ := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm

/-- A block of `A U A` between two sites at distance more than `d`. -/
lemma norm_block_far_le (A U : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {α μ c κ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hc : 0 ≤ c) (hκ : 0 < κ)
    (hA : ∀ x y, ‖block A x y‖ ≤ α * Real.exp (-(c * supDist x.1 y.1 / κ)))
    (hU : ∀ x y, block U x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hUn : ‖U‖ ≤ μ) (d : ℕ) (x y : Λ)
    (hxy : d < supDist x.1 y.1) :
    ‖block (A * U * A) x y‖ ≤ (Fintype.card Λ : ℝ) ^ 2 * (α ^ 2 * μ * Real.exp (-(c * d / κ))) := by
  refine (norm_block_triple_le A U A x y).trans ?_
  have hterm : ∀ x' y' : Λ, ‖block A x x'‖ * ‖block U x' y'‖ * ‖block A y' y‖ ≤
      α ^ 2 * μ * Real.exp (-(c * d / κ)) := by
    intro x' y'
    by_cases h0 : block U x' y' = 0
    · rw [h0, norm_zero, mul_zero, zero_mul]
      positivity
    have h1 := hU x' y' h0
    have hUb : ‖block U x' y'‖ ≤ μ := (QD.Lib.norm_block_le U x' y').trans hUn
    have htri : (d : ℝ) ≤ supDist x.1 x'.1 + supDist y'.1 y.1 := by
      have t1 := QD.Lib.Walk.supDist_triangle x.1 x'.1 y.1
      have t2 := QD.Lib.Walk.supDist_triangle x'.1 y'.1 y.1
      have : d + 1 ≤ supDist x.1 x'.1 + supDist y'.1 y.1 + 1 := by omega
      exact_mod_cast (by omega : d ≤ supDist x.1 x'.1 + supDist y'.1 y.1)
    have hexp : Real.exp (-(c * supDist x.1 x'.1 / κ)) * Real.exp (-(c * supDist y'.1 y.1 / κ)) ≤
        Real.exp (-(c * d / κ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [← neg_add, neg_le_neg_iff, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hκ.le
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left htri hc
    have hA1 := hA x x'
    have hA2 := hA y' y
    calc ‖block A x x'‖ * ‖block U x' y'‖ * ‖block A y' y‖
        ≤ (α * Real.exp (-(c * supDist x.1 x'.1 / κ))) * μ * (α * Real.exp (-(c * supDist y'.1 y.1 / κ))) := by
          gcongr
      _ = α ^ 2 * μ * (Real.exp (-(c * supDist x.1 x'.1 / κ)) * Real.exp (-(c * supDist y'.1 y.1 / κ))) := by ring
      _ ≤ α ^ 2 * μ * Real.exp (-(c * d / κ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
  calc ∑ x', ∑ y', ‖block A x x'‖ * ‖block U x' y'‖ * ‖block A y' y‖
      ≤ ∑ _x' : Λ, ∑ _y' : Λ, α ^ 2 * μ * Real.exp (-(c * d / κ)) :=
        Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => hterm x' y'
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- An entry of the far part of the weighted noise. -/
lemma norm_far_entry_le {Wf : Λ → ℝ} {R : ℝ} (hW0 : ∀ x, 0 ≤ Wf x) (hW : ∀ x, Wf x ≤ R) {γ : ℕ → ℝ}
    (hγ : ∀ n, 1 ≤ γ n) (k : Fin 3 → ℕ) {ν : ℝ}
    (hν : ∀ x y : Λ, |(displacementMonomial k (x.1 - y.1) : ℝ)| ≤ ν)
    (A U : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {α μ c κ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (hc : 0 ≤ c) (hκ : 0 < κ)
    (hA : ∀ x y, ‖block A x y‖ ≤ α * Real.exp (-(c * supDist x.1 y.1 / κ)))
    (hU : ∀ x y, block U x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hUn : ‖U‖ ≤ μ) (d : ℕ)
    (Ql Qr : Finset (Fin 3 → ℤ)) (hsep : ∀ x y : Λ, x.1 ∈ Ql → y.1 ∈ Qr → d < supDist x.1 y.1)
    (p r : Λ × Fin M) :
    ‖(orbProjSet M Ql * wdisp Wf γ k (-(A * U * A)) * orbProjSet M Qr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p r‖ ≤
      R * ν * ((Fintype.card Λ : ℝ) ^ 2 * (α ^ 2 * μ * Real.exp (-(c * d / κ)))) := by
  have hR : 0 ≤ R := (hW0 p.1).trans (hW p.1)
  have hν0 : 0 ≤ ν := (abs_nonneg _).trans (hν p.1 p.1)
  have hrhs : 0 ≤ R * ν * ((Fintype.card Λ : ℝ) ^ 2 * (α ^ 2 * μ * Real.exp (-(c * d / κ)))) := by positivity
  set Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Ql * wdisp Wf γ k (-(A * U * A)) * orbProjSet M Qr with hZ
  have e : Z p r =
      (if p.1.1 ∈ Ql then 1 else 0) * (((√(Wf p.1) : ℝ) : ℂ) * (orbDisplaceNorm γ k (-(A * U * A)) p r *
        ((√(Wf r.1) : ℝ) : ℂ))) * (if r.1.1 ∈ Qr then 1 else 0) := by
    simp only [hZ, wdisp, whalf, orbDiag, orbProjSet, mul_diagonal, diagonal_mul]
    ring
  rw [e]
  by_cases hp : p.1.1 ∈ Ql
  swap
  · simp only [hp, ite_false, zero_mul, norm_zero]
    exact hrhs
  by_cases hr : r.1.1 ∈ Qr
  swap
  · simp only [hr, ite_false, mul_zero, norm_zero]
    exact hrhs
  simp only [hp, hr, ite_true, one_mul, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [QD.Lib.orbDisplaceNorm_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_intCast,
    Real.norm_eq_abs, abs_of_pos (one_pos.trans_le (hγ _))]
  have hent : ‖(-(A * U * A)) p r‖ ≤ (Fintype.card Λ : ℝ) ^ 2 * (α ^ 2 * μ * Real.exp (-(c * d / κ))) := by
    refine (norm_entry_le_block _ p r).trans ?_
    have : block (-(A * U * A)) p.1 r.1 = -block (A * U * A) p.1 r.1 := rfl
    rw [this, norm_neg]
    exact norm_block_far_le A U hα hμ hc hκ hA hU hUn d p.1 r.1 (hsep p.1 r.1 hp hr)
  have hsq : √(Wf p.1) * √(Wf r.1) ≤ R := by
    rw [← Real.sqrt_mul (hW0 _)]
    calc √(Wf p.1 * Wf r.1) ≤ √(R * R) := Real.sqrt_le_sqrt (mul_le_mul (hW _) (hW _) (hW0 _) hR)
      _ = R := Real.sqrt_mul_self hR
  have hγi : (γ (multiIndexAbs k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hγ _)
  have hγi0 : 0 ≤ (γ (multiIndexAbs k))⁻¹ := inv_nonneg.2 (zero_le_one.trans (hγ _))
  have hm := hν p.1 r.1
  calc √(Wf p.1) * ((γ (multiIndexAbs k))⁻¹ * (|(displacementMonomial k (p.1.1 - r.1.1) : ℝ)| *
        ‖(-(A * U * A)) p r‖) * √(Wf r.1))
      = (√(Wf p.1) * √(Wf r.1)) * (γ (multiIndexAbs k))⁻¹ * (|(displacementMonomial k (p.1.1 - r.1.1) : ℝ)| *
        ‖(-(A * U * A)) p r‖) := by ring
    _ ≤ R * 1 * (ν * ((Fintype.card Λ : ℝ) ^ 2 * (α ^ 2 * μ * Real.exp (-(c * d / κ))))) := by
        gcongr
    _ = _ := by ring

/-- **The far part is small**: both concatenation norms are at most the Hilbert–Schmidt bound. -/
lemma far_hs_le {ι : Type} [Fintype ι] (B : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {β : ℝ}
    (hB : ∀ i p r, ‖B i p r‖ ≤ β) :
    ∑ i, hsNorm (B i) ^ 2 ≤ Fintype.card ι * ((Fintype.card Λ * M : ℕ) : ℝ) ^ 2 * β ^ 2 := by
  have hβ : ∀ i p r, ‖B i p r‖ ^ 2 ≤ β ^ 2 := fun i p r =>
    pow_le_pow_left₀ (norm_nonneg _) (hB i p r) 2
  have h1 : ∀ i, hsNorm (B i) ^ 2 ≤ ((Fintype.card Λ * M : ℕ) : ℝ) ^ 2 * β ^ 2 := by
    intro i
    rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ p, ∑ r, ‖B i p r‖ ^ 2 ≤ ∑ _p : Λ × Fin M, ∑ _r : Λ × Fin M, β ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => hβ i p r
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  calc ∑ i, hsNorm (B i) ^ 2 ≤ ∑ _i : ι, ((Fintype.card Λ * M : ℕ) : ℝ) ^ 2 * β ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end QD.Schatten
