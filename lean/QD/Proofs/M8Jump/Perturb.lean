module

public import QD.Statements.M2.M2SplitClaim
public import QD.Defs.M1.Shifted
public import QD.Lib.SplitSums
public import QD.Lib.OrbitalNorms
public import QD.Lib.OrbDisplace
public import QD.Lib.OrbDisplaceZero
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 13.7: a perturbed resolvent between weights

Source: (Step 1). With `G' = G - G Y G'` and weights `P Q = 1`, the displaced blocks of `G'` between
`Q` and any matrix are at most twice those of `G` when `‖P Y^{(k)} P‖ ‖Q G^{(k)} Q‖` is small. The paper sums the Neumann series;
the same bound follows here from the maximum over the orders below `k` in one application of the identity, with the product rule
(6.13) for two factors used twice.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Jump

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDisplaceNorm_sub (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (X - Y) = orbDisplaceNorm γ k X - orbDisplaceNorm γ k Y := by
  rw [sub_eq_add_neg, QD.Lib.orbDisplaceNorm_add, QD.Lib.OrbDisplace.orbDisplaceNorm_neg, ← sub_eq_add_neg]

/-- A matrix which is diagonal in the sites has no displacement. -/
lemma orbDisplaceNorm_orbDiag (γ : ℕ → ℝ) {k : Fin 3 → ℕ} (hk : k ≠ 0) (f : Λ → ℂ) :
    orbDisplaceNorm γ k (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.1 hk
  ext p q
  rcases eq_or_ne p q with rfl | h
  · have h0 : displacementMonomial k (p.1.1 - p.1.1) = 0 := by
      rw [sub_self]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [orbDisplaceNorm, Matrix.smul_apply, orbDisplace, h0, Int.cast_zero, zero_mul, smul_zero, Matrix.zero_apply]
  · simp [orbDisplaceNorm, orbDisplace, orbDiag, h]

/-- The product rule (6.13) for two factors, as a sum over the order of the first. -/
lemma orbDisplaceNorm_mul_eq (split : QD.M2SplitClaim.Stmt) {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) (k : Fin 3 → ℕ)
    (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (A * B) =
      ∑ a ∈ Finset.Iic k, (splitCoeff γ a (k - a) 0 : ℂ) • (orbDisplaceNorm γ a A * orbDisplaceNorm γ (k - a) B) := by
  rw [((split γ hγ k).2.1 Λ M A B 1).2]
  exact QD.Lib.SplitSums.sum_splits_two k
    fun a b => (splitCoeff γ a b 0 : ℂ) • (orbDisplaceNorm γ a A * orbDisplaceNorm γ b B)

/-- The coefficient sums of the two-part splits below the order `k` (Lemma 8.16). -/
def SplitBound (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (C : ℝ) : Prop :=
  ∀ c ≤ k, ∑ a ∈ Finset.Iic c, splitCoeff γ a (c - a) 0 ≤ C

lemma SplitBound.of_le {γ : ℕ → ℝ} {k : Fin 3 → ℕ} {C : ℝ}
    (h : ∀ c ≤ k, ∑ a ∈ Finset.Iic c, splitCoeff γ a (c - a) 0 ≤ C) : SplitBound γ k C :=
  h

lemma splitCoeff_nonneg' {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) (a b c : Fin 3 → ℕ) : 0 ≤ splitCoeff γ a b c :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (div_nonneg (mul_nonneg (mul_nonneg (hγ.1 _).le (hγ.1 _).le) (hγ.1 _).le) (hγ.1 _).le)

/-- A displaced product between two matrices, from the bounds of the displaced factors. -/
lemma norm_mul_displace_le (split : QD.M2SplitClaim.Stmt) {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) {k : Fin 3 → ℕ} {C : ℝ}
    (hco : SplitBound γ k C) {A B P Q X Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hQP : Q * P = 1) {α β : ℝ} (hα : 0 ≤ α)
    (hX : ∀ a ≤ k, ‖A * orbDisplaceNorm γ a X * Q‖ ≤ α) (hZ : ∀ a ≤ k, ‖P * orbDisplaceNorm γ a Z * B‖ ≤ β)
    {c : Fin 3 → ℕ} (hc : c ≤ k) : ‖A * orbDisplaceNorm γ c (X * Z) * B‖ ≤ C * (α * β) := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hZ c hc)
  rw [orbDisplaceNorm_mul_eq split hγ, Matrix.mul_sum, Matrix.sum_mul]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hco c hc) (mul_nonneg hα hβ)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have hac : a ≤ c := Finset.mem_Iic.1 ha
  have e : A * ((splitCoeff γ a (c - a) 0 : ℂ) • (orbDisplaceNorm γ a X * orbDisplaceNorm γ (c - a) Z)) * B =
      (splitCoeff γ a (c - a) 0 : ℂ) •
        ((A * orbDisplaceNorm γ a X * Q) * (P * orbDisplaceNorm γ (c - a) Z * B)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have h : ∀ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Q * (P * Y) = Y := fun Y => by
      rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
    simp only [Matrix.mul_assoc, h]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (splitCoeff_nonneg' hγ _ _ _)]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (hX a (hac.trans hc))
    (hZ _ (tsub_le_self.trans hc)) (norm_nonneg _) hα)) (splitCoeff_nonneg' hγ _ _ _)

/-- The same for three factors, the middle one between the weights `P`. -/
lemma norm_mul_mul_displace_le (split : QD.M2SplitClaim.Stmt) {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) {k : Fin 3 → ℕ} {C : ℝ}
    (hco : SplitBound γ k C) {A B P Q X Y Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hQP : Q * P = 1)
    (hPQ : P * Q = 1) {α e β : ℝ} (hα : 0 ≤ α) (he : 0 ≤ e)
    (hX : ∀ a ≤ k, ‖A * orbDisplaceNorm γ a X * Q‖ ≤ α) (hY : ∀ a ≤ k, ‖P * orbDisplaceNorm γ a Y * P‖ ≤ e)
    (hZ : ∀ a ≤ k, ‖Q * orbDisplaceNorm γ a Z * B‖ ≤ β) {c : Fin 3 → ℕ} (hc : c ≤ k) :
    ‖A * orbDisplaceNorm γ c (X * Y * Z) * B‖ ≤ C ^ 2 * (α * e * β) := by
  have hYZ : ∀ a ≤ k, ‖P * orbDisplaceNorm γ a (Y * Z) * B‖ ≤ C * (e * β) := fun a ha =>
    norm_mul_displace_le split hγ hco hPQ he hY hZ ha
  rw [Matrix.mul_assoc X Y Z]
  refine (norm_mul_displace_le split hγ hco hQP hα hX hYZ hc).trans_eq ?_
  ring

/-- If each `f c` is at most `r` plus half of any bound of all `f c`, `c ≤ k`, then `f c ≤ 2r`. -/
lemma le_two_mul_of_self_bound {k : Fin 3 → ℕ} {f : (Fin 3 → ℕ) → ℝ} {r : ℝ} (h0 : ∀ c, 0 ≤ f c)
    (h : ∀ x, 0 ≤ x → (∀ c ≤ k, f c ≤ x) → ∀ c ≤ k, f c ≤ r + x / 2) : ∀ c ≤ k, f c ≤ 2 * r := by
  have hne : (Finset.Iic k).Nonempty := ⟨k, Finset.mem_Iic.2 le_rfl⟩
  set x := (Finset.Iic k).sup' hne f with hx
  have hle : ∀ c ≤ k, f c ≤ x := fun c hc => Finset.le_sup' f (Finset.mem_Iic.2 hc)
  have hx0 : 0 ≤ x := (h0 k).trans (hle k le_rfl)
  have h1 : x ≤ r + x / 2 := Finset.sup'_le hne f fun c hc => h x hx0 hle c (Finset.mem_Iic.1 hc)
  intro c hc
  linarith [hle c hc]

section Perturbed

variable {γ : ℕ → ℝ} {k : Fin 3 → ℕ} {C m e : ℝ} {P Q G G' Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- `Q G'^{(c)} B` is at most twice the bound of `Q G^{(c)} B`. -/
lemma norm_right_le (split : QD.M2SplitClaim.Stmt) (hγ : IsDenominatorSeq γ) (hco : SplitBound γ k C)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (hres : G' = G - G * Y * G')
    (hm : ∀ a ≤ k, ‖Q * orbDisplaceNorm γ a G * Q‖ ≤ m) (he : ∀ a ≤ k, ‖P * orbDisplaceNorm γ a Y * P‖ ≤ e)
    (hsmall : C ^ 2 * m * e ≤ 1 / 2) {B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {β : ℝ}
    (hB : ∀ a ≤ k, ‖Q * orbDisplaceNorm γ a G * B‖ ≤ β) : ∀ a ≤ k, ‖Q * orbDisplaceNorm γ a G' * B‖ ≤ 2 * β := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm k le_rfl)
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he k le_rfl)
  refine le_two_mul_of_self_bound (fun _ => norm_nonneg _) fun x hx0 hx c hc => ?_
  have e1 : Q * orbDisplaceNorm γ c G' * B =
      Q * orbDisplaceNorm γ c G * B - Q * orbDisplaceNorm γ c (G * Y * G') * B := by
    conv_lhs => rw [hres]
    rw [orbDisplaceNorm_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [e1]
  refine (norm_sub_le _ _).trans (add_le_add (hB c hc) ?_)
  refine (norm_mul_mul_displace_le split hγ hco hQP hPQ hm0 he0 hm he hx hc).trans ?_
  have := mul_le_mul_of_nonneg_right hsmall hx0
  linear_combination this

/-- `B G'^{(c)} Q` is at most twice the bound of `B G^{(c)} Q`. -/
lemma norm_left_le (split : QD.M2SplitClaim.Stmt) (hγ : IsDenominatorSeq γ) (hco : SplitBound γ k C)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (hres : G' = G - G' * Y * G)
    (hm : ∀ a ≤ k, ‖Q * orbDisplaceNorm γ a G * Q‖ ≤ m) (he : ∀ a ≤ k, ‖P * orbDisplaceNorm γ a Y * P‖ ≤ e)
    (hsmall : C ^ 2 * m * e ≤ 1 / 2) {B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {β : ℝ}
    (hB : ∀ a ≤ k, ‖B * orbDisplaceNorm γ a G * Q‖ ≤ β) : ∀ a ≤ k, ‖B * orbDisplaceNorm γ a G' * Q‖ ≤ 2 * β := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm k le_rfl)
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he k le_rfl)
  refine le_two_mul_of_self_bound (fun _ => norm_nonneg _) fun x hx0 hx c hc => ?_
  have e1 : B * orbDisplaceNorm γ c G' * Q =
      B * orbDisplaceNorm γ c G * Q - B * orbDisplaceNorm γ c (G' * Y * G) * Q := by
    conv_lhs => rw [hres]
    rw [orbDisplaceNorm_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [e1]
  refine (norm_sub_le _ _).trans (add_le_add (hB c hc) ?_)
  refine (norm_mul_mul_displace_le split hγ hco hQP hPQ hx0 he0 hx he hm hc).trans ?_
  have := mul_le_mul_of_nonneg_right hsmall hx0
  linear_combination this

/-- The displaced change `(G' - G)^{(k)}` between two matrices. -/
lemma norm_change_le (split : QD.M2SplitClaim.Stmt) (hγ : IsDenominatorSeq γ) (hco : SplitBound γ k C)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (hres : G' = G - G * Y * G')
    (hm : ∀ a ≤ k, ‖Q * orbDisplaceNorm γ a G * Q‖ ≤ m) (he : ∀ a ≤ k, ‖P * orbDisplaceNorm γ a Y * P‖ ≤ e)
    (hsmall : C ^ 2 * m * e ≤ 1 / 2) {A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {α β : ℝ}
    (hA : ∀ a ≤ k, ‖A * orbDisplaceNorm γ a G * Q‖ ≤ α) (hB : ∀ a ≤ k, ‖Q * orbDisplaceNorm γ a G * B‖ ≤ β) :
    ‖A * orbDisplaceNorm γ k (G' - G) * B‖ ≤ C ^ 2 * (α * e * (2 * β)) := by
  have hα : 0 ≤ α := (norm_nonneg _).trans (hA k le_rfl)
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hB k le_rfl)
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he k le_rfl)
  have e1 : G' - G = -(G * Y * G') := by
    conv_lhs => arg 1; rw [hres]
    abel
  rw [e1, QD.Lib.OrbDisplace.orbDisplaceNorm_neg, Matrix.mul_neg, Matrix.neg_mul, norm_neg]
  exact norm_mul_mul_displace_le split hγ hco hQP hPQ hα he0 hA he
    (norm_right_le split hγ hco hQP hPQ hres hm he hsmall hB) le_rfl

end Perturbed

end QD.M8Jump
