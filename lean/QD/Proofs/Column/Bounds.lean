module

public import QD.Lib.FourthTools
public import QD.Proofs.Column.Sums
public import QD.Lib.Resolvent
public import QD.Lib.Eigenbasis
public import QD.Lib.Displacement
public import QD.Lib.Walk
public import QD.Lib.Box
public import QD.Defs.M4.Setting
public import QD.Defs.M4.Bounds
public import QD.Defs.M2.Ito
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 8.19: fibre norms of the noise, the bracket, the walk and the empirical weights

Source: proof of Lemma 8.19 (forcing) (the middle box) (martingale).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open QD.Lib

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The fibre norms of the image of a unit vector at `x₀` are bounded by the norm of the column of the matrix at `x₀`. -/
lemma sum_norm_sq_mulVec_embed_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ)
    (hψ : M3.IsUnitVec ψ) {a : ℝ} (ha : ‖A * siteProj M x₀‖ ≤ a) :
    ∑ j, ‖(A *ᵥ embed x₀ ψ) j‖ ^ 2 ≤ a ^ 2 := by
  have hP : siteProj M x₀ *ᵥ embed x₀ ψ = embed x₀ ψ := by
    funext j
    rw [siteProj, Matrix.mulVec_diagonal]
    by_cases h : j.1 = x₀ <;> simp [embed, h]
  have h1 := Matrix.l2_opNorm_mulVec (A * siteProj M x₀) (WithLp.toLp 2 (embed x₀ ψ))
  have h2 : ‖WithLp.toLp 2 (embed x₀ ψ)‖ = 1 := by
    have h3 : ‖WithLp.toLp 2 (embed x₀ ψ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (sum_norm_sq_embed x₀ ψ).trans hψ
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h3, one_pow])
  rw [h2, mul_one] at h1
  change ‖WithLp.toLp 2 ((A * siteProj M x₀) *ᵥ embed x₀ ψ)‖ ≤ _ at h1
  rw [← Matrix.mulVec_mulVec, hP] at h1
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans ha) 2
  rwa [EuclideanSpace.norm_sq_eq] at h4

/-- `‖P_y A^* v‖² ≤ a² ‖v‖²` when the column of `A` at `y` has norm at most `a`. -/
lemma nsq_adjoint_mulVec_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) {a : ℝ} (ha : ‖A * siteProj M y‖ ≤ a)
    (v : Λ × Fin M → ℂ) : nsq y (Aᴴ *ᵥ v) ≤ a ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  refine nsq_mulVec_le Aᴴ y _ (fun φ hφ => ?_) v
  rw [Matrix.conjTranspose_conjTranspose, sum_nsq]
  exact sum_norm_sq_mulVec_embed_le A y φ hφ ha

/-- The bracket (6.18) applied to the rows of `A`: the site norm of `A W u₃`, summed over the directions. -/
lemma sum_nsq_bracket_le {κ : Type*} [Fintype κ] (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (W : κ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u₃ : Λ × Fin M → ℂ) (q : Λ → ℝ) {CB : ℝ}
    (hbrk : ∀ f : Λ × Fin M → ℂ, ∑ ι, ‖f ⬝ᵥ (W ι *ᵥ u₃)‖ ^ 2 ≤ CB / M * ∑ j, q j.1 * ‖f j‖ ^ 2) (x : Λ) :
    ∑ ι, nsq x (A *ᵥ (W ι *ᵥ u₃)) ≤
      CB * ∑ y, ((M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖A (x, a) (y, b)‖ ^ 2) * q y := by
  unfold nsq
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => hbrk (fun j => A (x, a) j)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
  congr 1
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `‖S p‖₂ ≤ ‖p‖₂` for a symmetric stochastic `S`. -/
lemma sum_mulVec_sq_le (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y)
    (hrow : ∀ x, ∑ y, S x y = 1) (p : Λ → ℝ) : ∑ x, (S *ᵥ p) x ^ 2 ≤ ∑ x, p x ^ 2 := by
  have h1 : ∀ x, (S *ᵥ p) x ^ 2 ≤ ∑ y, S x y * p y ^ 2 := by
    intro x
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => √(S x y)) (fun y => √(S x y) * p y)
    have e1 : ∑ y, √(S x y) * (√(S x y) * p y) = (S *ᵥ p) x :=
      Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (hnn _ _)]
    have e2 : ∑ y, √(S x y) ^ 2 = 1 := by
      rw [← hrow x]
      exact Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hnn _ _)
    have e3 : ∑ y, (√(S x y) * p y) ^ 2 = ∑ y, S x y * p y ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hnn _ _)]
    rwa [e1, e2, e3, one_mul] at h
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  simp only [hsymm _ y, hrow, one_mul]

/-- A bilinear form restricted to two boxes, from the norm of the restricted matrix. -/
lemma box_bilinear_le (X : Matrix Λ Λ ℂ) (Y : Λ → Λ → ℝ) (hY : ∀ x y, X x y = (Y x y : ℂ)) (Q Q' : Finset (Fin 3 → ℤ))
    {Mb : ℝ} (h : ‖Matrix.diagonal (indicator Q : Λ → ℂ) * X * Matrix.diagonal (indicator Q' : Λ → ℂ)‖ ≤ Mb)
    (a b : Λ → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q'),
        a x * Y x y * b y ≤
      √(∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), a x ^ 2) * Mb *
        √(∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q'), b y ^ 2) := by
  set f : Λ → ℂ := fun x => if x.1 ∈ Q then (a x : ℂ) else 0 with hf
  set w : Λ → ℂ := fun x => if x.1 ∈ Q' then (b x : ℂ) else 0 with hw
  have hnv : ∀ (T : Finset (Fin 3 → ℤ)) (c : Λ → ℝ), nv (fun x : Λ => if x.1 ∈ T then (c x : ℂ) else 0) =
      √(∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ T), c x ^ 2) := by
    intro T c
    rw [nv, EuclideanSpace.norm_eq, Finset.sum_filter]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    change ‖(if x.1 ∈ T then (c x : ℂ) else 0)‖ ^ 2 = _
    split_ifs <;> simp
  have e : star f ⬝ᵥ ((Matrix.diagonal (indicator Q : Λ → ℂ) * X * Matrix.diagonal (indicator Q' : Λ → ℂ)) *ᵥ w) =
      ((∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q'),
        a x * Y x y * b y : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_filter]
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.mul_diagonal, Finset.mul_sum]
    split_ifs with hx
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y.1 ∈ Q'
      · simp [hf, hw, indicator, hx, hy, hY, mul_assoc]
      · simp [hw, indicator, hy]
    · refine Finset.sum_eq_zero fun y _ => ?_
      simp [hf, hx]
  have h1 := dot_le (Matrix.diagonal (indicator Q : Λ → ℂ) * X * Matrix.diagonal (indicator Q' : Λ → ℂ)) f w
  rw [e, Complex.norm_real] at h1
  refine (Real.le_norm_self _).trans (h1.trans ?_)
  rw [hnv Q a, hnv Q' b]
  exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- The square norm of the weights over a box, from the empirical bounds. -/
lemma sum_sq_le_of_rms {β : Type*} (s : Finset β) (W : β → ℝ) (hW : ∀ x ∈ s, 0 ≤ W x) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (h : ∑ x ∈ s, max (W x - Cw) 0 ^ 2 ≤ s.card) : ∑ x ∈ s, W x ^ 2 ≤ (Cw + 1) ^ 2 * s.card := by
  set m : β → ℝ := fun x => max (W x - Cw) 0 with hm
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_max_right _ _
  have h1 : ∑ x ∈ s, m x ≤ s.card := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) m
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have h3 : (∑ x ∈ s, m x) ^ 2 ≤ (s.card : ℝ) ^ 2 := by
      rw [sq (s.card : ℝ)]
      exact h2.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    exact (sq_le_sq₀ (Finset.sum_nonneg fun x _ => hm0 x) (Nat.cast_nonneg _)).1 h3
  have h4 : ∀ x ∈ s, W x ^ 2 ≤ Cw ^ 2 + 2 * Cw * m x + m x ^ 2 := by
    intro x hx
    have h5 : W x ≤ Cw + m x := by
      have := le_max_left (W x - Cw) 0
      simp only [hm]
      linarith
    exact (pow_le_pow_left₀ (hW x hx) h5 2).trans_eq (by ring)
  refine (Finset.sum_le_sum h4).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hCw)
  have h7 : (Cw + 1) ^ 2 * (s.card : ℝ) = s.card * Cw ^ 2 + 2 * Cw * s.card + s.card := by ring
  rw [h7]
  linarith [h]

end QD.Column
