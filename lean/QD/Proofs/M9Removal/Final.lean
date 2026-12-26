module

public import QD.Proofs.M9Removal.Step3
public import QD.Lib.SiteFacts
public import QD.Lib.ContinuationInverses
public import QD.Lib.SqProfileSum
public import QD.Lib.Profile
public import QD.Lib.ImaginaryTools

/-!
# Removing a correction: the deterministic core (proof of Lemma 14.17)

Steps 1-3 with all the losses bounded by powers of one large number `W` (later `J^{γ₁/1000}`): the positive branch at the fixed
point and the bounds (14.28), and the reverse Ward comparison with `G` in place of `G'`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Removal

open QD.Lib.M9RemovalBlocks QD.Lib.M9RemovalWeighted QD.Lib.M9RemovalShift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `c Wⁿ ≤ W^{n+1}` for `c ≤ W`. -/
lemma const_mul_pow_le {W c : ℝ} (hc : c ≤ W) (hW : 0 ≤ W) (n : ℕ) : c * W ^ n ≤ W ^ (n + 1) := by
  rw [pow_succ, mul_comm (W ^ n)]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hW n)

/-- The Step 1 block constant is at most `25 W⁵`. -/
lemma K1_le {κ c υ δ τ W : ℝ} (hτ : 0 < τ) (hW : 1 ≤ W) (hκ0 : 0 ≤ κ) (hκ : κ ≤ W) (hc : τ / W ≤ c)
    (hυ0 : 0 ≤ υ) (hυ : υ ≤ 3 * W * τ) (hδ : τ / (2 * W) ≤ δ) :
    κ + √(κ / c) * υ * (√(2 * (κ / δ)) + √(κ / c) * υ / δ) ≤ 25 * W ^ 5 := by
  have hW0 : 0 < W := one_pos.trans_le hW
  have hc0 : 0 < c := (div_pos hτ hW0).trans_le hc
  have hδ0 : 0 < δ := (div_pos hτ (by positivity)).trans_le hδ
  have hX : κ / c ≤ W ^ 2 / τ := by
    rw [div_le_div_iff₀ hc0 hτ]
    have : τ ≤ W * c := by rwa [div_le_iff₀ hW0, mul_comm] at hc
    nlinarith
  have hY : 2 * (κ / δ) ≤ 4 * W ^ 2 / τ := by
    have : κ / δ ≤ 2 * W ^ 2 / τ := by
      rw [div_le_div_iff₀ hδ0 hτ]
      have h2 : τ ≤ 2 * W * δ := by rwa [div_le_iff₀ (by positivity), mul_comm] at hδ
      have := mul_le_mul hκ h2 hτ.le hW0.le
      nlinarith [this]
    calc 2 * (κ / δ) ≤ 2 * (2 * W ^ 2 / τ) := by linarith
      _ = 4 * W ^ 2 / τ := by ring
  set a := √(κ / c) * υ with ha
  set b := √(2 * (κ / δ)) with hb
  have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hυ0
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 ≤ 9 * W ^ 4 * τ := by
    rw [ha, mul_pow, Real.sq_sqrt (div_nonneg hκ0 hc0.le)]
    calc κ / c * υ ^ 2 ≤ W ^ 2 / τ * (3 * W * τ) ^ 2 :=
          mul_le_mul hX (pow_le_pow_left₀ hυ0 hυ 2) (sq_nonneg _) (by positivity)
      _ = 9 * W ^ 4 * τ := by field_simp; ring
  have hb2 : b ^ 2 ≤ 4 * W ^ 2 / τ := by
    rw [hb, Real.sq_sqrt (by positivity)]
    exact hY
  have hab : a * b ≤ 6 * W ^ 3 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ ≤ 9 * W ^ 4 * τ * (4 * W ^ 2 / τ) := mul_le_mul ha2 hb2 (sq_nonneg _) (by positivity)
      _ = (6 * W ^ 3) ^ 2 := by field_simp; ring
  have haa : a * (a / δ) ≤ 18 * W ^ 5 := by
    rw [← mul_div_assoc, div_le_iff₀ hδ0]
    have : 9 * W ^ 4 * τ ≤ 18 * W ^ 5 * δ := by
      have h1 : τ ≤ 2 * W * δ := by rwa [div_le_iff₀ (by positivity), mul_comm] at hδ
      nlinarith [pow_pos hW0 4]
    nlinarith
  have e : κ + a * (b + a / δ) = κ + a * b + a * (a / δ) := by ring
  rw [e]
  have h1 : W ≤ W ^ 5 := le_self_pow₀ hW (by norm_num)
  have h3 : W ^ 3 ≤ W ^ 5 := pow_le_pow_right₀ hW (by norm_num)
  linarith

/-- The distance of the shifted argument to `H - z₀`. -/
lemma sub_arg_eq (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s E : ℝ) (z0 : ℂ) (g : Λ → ℂ) :
    (H - z0 • 1) - shiftedArg H S s E g = orbDiag (fun x => ((E : ℂ) - z0) + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x) := by
  ext p q
  simp only [shiftedArg, orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> ring

lemma norm_sub_arg_le {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hSrow : ∀ x, ∑ y, S x y = 1) {s E : ℝ}
    (hs : 0 ≤ 1 - s) {z0 : ℂ} (hz0E : ‖(E : ℂ) - z0‖ ≤ 2 * (1 - s)) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    {g : Λ → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ‖g x‖ ≤ B) :
    ‖(H - z0 • 1) - shiftedArg H S s E g‖ ≤ (1 - s) * (2 + B) := by
  rw [sub_arg_eq]
  refine QD.Lib.OrbSiteFacts.norm_orbDiag_le (by positivity) fun x => ?_
  have hSg : ‖(cplx S *ᵥ g) x‖ ≤ B := by
    rw [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y, ‖cplx S x y * g y‖ ≤ ∑ y, S x y * B := sum_le_sum fun y _ => by
          rw [norm_mul]
          have : ‖cplx S x y‖ = S x y := by simp [cplx, hS0 x y]
          rw [this]
          exact mul_le_mul_of_nonneg_left (hB y) (hS0 x y)
      _ = B := by rw [← sum_mul, hSrow, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  nlinarith

/-- A weighted bound passes to the adjoint (the profile is symmetric). -/
lemma ProfBound.conjTranspose' {Cpr q J K : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K Z) :
    ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) K Zᴴ := fun x y => by
  rw [norm_block_conjTranspose]
  change ‖block Z y x‖ ≤ K * profile Cpr q J x.1 y.1
  rw [QD.Lib.M9RemovalProfile.profile_symm]
  exact h y x

/-- **Closeness of two-resolvent matrices**, for two pairs: `‖𝒳(G₁,G₂) - 𝒳(Y₁,Y₂)‖ ≤ (a k₂ + k a) · 54 (C_pr q J)²`. -/
lemma twoRes_pair_close {Cpr q J : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J)
    {G₁ G₂ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a k k₂ : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hk₂ : 0 ≤ k₂)
    (h₁ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) a (G₁ - Y₁))
    (h₂ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) a (G₂ - Y₂))
    (h₃ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) k Y₁)
    (h₄ : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) k₂ G₂) :
    ‖twoRes G₁ G₂ - twoRes Y₁ Y₂‖ ≤ (a * k₂ + k * a) * (54 * (Cpr * q * J) ^ 2) := by
  have hpos : ∀ x y : Fin 3 → ℤ, 0 ≤ profile Cpr q J x y := fun x y =>
    (QD.Lib.M9RemovalProfile.profile_pos (one_pos.trans_le hL) _ _).le
  refine QD.Lib.SqProfileSum.matOpNorm_le_of_sqProfile hL (by linarith)
    (add_nonneg (mul_nonneg ha hk₂) (mul_nonneg hk ha)) _ fun x y => ?_
  rw [twoRes_sub_twoRes, Matrix.add_apply]
  have b₁ := (norm_twoRes_apply_le (G₁ - Y₁) G₂ x y).trans
    (mul_le_mul (h₁ x y) (h₄ y x) (norm_nonneg _) (mul_nonneg ha (hpos _ _)))
  have b₂ := (norm_twoRes_apply_le Y₁ (G₂ - Y₂) x y).trans
    (mul_le_mul (h₃ x y) (h₂ y x) (norm_nonneg _) (mul_nonneg hk (hpos _ _)))
  have hsq : profile Cpr q J x.1 y.1 * profile Cpr q J y.1 x.1 = M6.sqProfile Cpr q J x.1 y.1 := by
    rw [QD.Lib.M9RemovalProfile.profile_symm y.1 x.1, QD.Lib.Profile.profile_mul_self hC hq hJ]
  calc ‖twoRes (G₁ - Y₁) G₂ x y + twoRes Y₁ (G₂ - Y₂) x y‖
      ≤ a * profile Cpr q J x.1 y.1 * (k₂ * profile Cpr q J y.1 x.1) +
        k * profile Cpr q J x.1 y.1 * (a * profile Cpr q J y.1 x.1) := (norm_add_le _ _).trans (add_le_add b₁ b₂)
    _ = (a * k₂ + k * a) * M6.sqProfile Cpr q J x.1 y.1 := by rw [← hsq]; ring

/-- Minkowski for site sums: `c ≤ a + b` gives `‖c‖₂ ≤ ‖a‖₂ + ‖b‖₂`. -/
lemma sqrt_sum_le_add {ι : Type*} [Fintype ι] {a b c : ι → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hc0 : ∀ x, 0 ≤ c x) (hc : ∀ x, c x ≤ a x + b x) :
    √(∑ x, c x ^ 2) ≤ √(∑ x, a x ^ 2) + √(∑ x, b x ^ 2) := by
  have h := nrm2_add_le (fun x => (a x : ℂ)) (fun x => (b x : ℂ))
  have e : ∀ f : ι → ℝ, (∀ x, 0 ≤ f x) → nrm2 (fun x => (f x : ℂ)) = √(∑ x, f x ^ 2) := fun f hf => by
    simp only [nrm2, Complex.norm_real, Real.norm_of_nonneg (hf _)]
  rw [e a ha, e b hb] at h
  refine le_trans ?_ h
  refine Real.sqrt_le_sqrt (sum_le_sum fun x _ => ?_)
  simp only [Pi.add_apply, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (ha x) (hb x))]
  exact pow_le_pow_left₀ (hc0 x) (hc x) 2

/-- `τ X ≤ a/√J` from `X² ≤ (a J √J)²` and `τ J² = 1`. -/
lemma tau_mul_le {τ J X a : ℝ} (hτ : τ * J ^ 2 = 1) (hJ : 0 < J) (ha : 0 ≤ a)
    (hX : X ^ 2 ≤ (a * (J * √J)) ^ 2) : τ * X ≤ a / √J := by
  have hsJ : 0 < √J := Real.sqrt_pos.2 hJ
  have h1 : X ≤ a * (J * √J) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hX
  have hτ0 : 0 ≤ τ := by
    have : 0 < τ * J ^ 2 := by rw [hτ]; exact one_pos
    exact ((mul_pos_iff_of_pos_right (pow_pos hJ 2)).1 this).le
  calc τ * X ≤ τ * (a * (J * √J)) := mul_le_mul_of_nonneg_left h1 hτ0
    _ = a / √J := by
      rw [eq_div_iff hsJ.ne']
      have e : √J * √J = J := Real.mul_self_sqrt hJ.le
      calc τ * (a * (J * √J)) * √J = a * (τ * (J * (√J * √J))) := by ring
        _ = a * (τ * J ^ 2) := by rw [e]; ring
        _ = a := by rw [hτ, mul_one]

end QD.M9Removal
