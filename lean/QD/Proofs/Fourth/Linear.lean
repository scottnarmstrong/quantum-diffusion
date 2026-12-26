module

public import QD.Lib.FourthTools
public import QD.Defs.M2.Ito
public import QD.Defs.M3.Columns
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Fibre estimates for the fourth-power test

The bracket inequality applied to the rows of a resolvent, the pairing of two weight vectors with the two-resolvent matrix, and the
bounds on `G^* u₁`, where `u₁ = ∑ₓ pₓ Pₓ u₀` (proof of Lemma 8.17, §8.5).
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Fourth

open QD.Lib

variable {σ ξ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ξ] {M : ℕ}

/-- The weighted vector `u₁ = ∑ₓ pₓ Pₓ u₀`, `pₓ = ‖Pₓ u₀‖²`. -/
noncomputable def uOne (u₀ : σ × Fin M → ℂ) : σ × Fin M → ℂ :=
  fun j => ((nsq j.1 u₀ : ℝ) : ℂ) * u₀ j

omit [DecidableEq σ] in
/-- Hölder `(4, 4/3)` for `⟨t, G^* u₁⟩`, as two Cauchy–Schwarz inequalities. -/
lemma pairing_sq_le (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (u₀ t : σ × Fin M → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hP : ∑ x, nsq x u₀ ^ 2 ≤ r ^ 2) :
    ‖star t ⬝ᵥ (Gᴴ *ᵥ uOne u₀)‖ ^ 2 ≤ √(∑ x, nsq x (G *ᵥ t) ^ 2) * r ^ 3 := by
  set p : σ → ℝ := fun x => nsq x u₀ with hp
  set a : σ → ℝ := fun x => nsq x (G *ᵥ t) with ha
  have hp0 : ∀ x, 0 ≤ p x := fun x => nsq_nonneg _ _
  have ha0 : ∀ x, 0 ≤ a x := fun x => nsq_nonneg _ _
  have h1 : star t ⬝ᵥ (Gᴴ *ᵥ uOne u₀) = star (G *ᵥ t) ⬝ᵥ uOne u₀ := by
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have h2 : ‖star t ⬝ᵥ (Gᴴ *ᵥ uOne u₀)‖ ≤ ∑ x, p x * (√(a x) * √(p x)) := by
    rw [h1, dotProduct, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ b, ‖star (G *ᵥ t) (x, b) * uOne u₀ (x, b)‖ = p x * (‖(G *ᵥ t) (x, b)‖ * ‖u₀ (x, b)‖) := by
      intro b
      rw [norm_mul, Pi.star_apply, norm_star, uOne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (nsq_nonneg _ _)]
      ring
    simp only [h3, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (hp0 x)
  have h4 : (∑ x, p x * (√(a x) * √(p x))) ^ 2 ≤ (∑ x, a x * p x) * ∑ x, p x ^ 2 := by
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(a x) * √(p x)) p
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · exact congrArg (· ^ 2) (Finset.sum_congr rfl fun x _ => mul_comm _ _)
    · refine congrArg (· * _) (Finset.sum_congr rfl fun x _ => ?_)
      rw [mul_pow, Real.sq_sqrt (ha0 x), Real.sq_sqrt (hp0 x)]
  have h6 : ∑ x, a x * p x ≤ √(∑ x, a x ^ 2) * r := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_sqrt hP).trans_eq (Real.sqrt_sq hr)
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h4.trans ?_)
  refine (mul_le_mul h6 hP (Finset.sum_nonneg fun x _ => sq_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hr)).trans_eq ?_
  ring

/-- `‖Py G^* u₁‖² ≤ b r³` from the fourth-power bound `b` at the site `y`. -/
lemma nsq_adjoint_le (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (u₀ : σ × Fin M → ℂ) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hP : ∑ x, nsq x u₀ ^ 2 ≤ r ^ 2) (y : σ)
    (h4 : ∀ φ : Fin M → ℂ, M3.IsUnitVec φ → √(∑ x, nsq x (G *ᵥ embed y φ) ^ 2) ≤ b) :
    nsq y (Gᴴ *ᵥ uOne u₀) ≤ b * r ^ 3 := by
  set v := Gᴴ *ᵥ uOne u₀ with hv
  set w : Fin M → ℂ := fun a => v (y, a) with hw
  have hn : nsq y v = M3.euclidNormSq w := rfl
  have h0 : 0 ≤ M3.euclidNormSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : star (embed y w) ⬝ᵥ v = ((M3.euclidNormSq w : ℝ) : ℂ) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [M3.euclidNormSq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : (star (embed y w)) (y, a) = star (w a) := by simp [embed]
      rw [h2, Complex.ofReal_pow]
      exact Complex.conj_mul' (w a)
    · intro z _ hz
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [embed, hz]
    · simp
  have hA : √(∑ x, nsq x (G *ᵥ embed y w) ^ 2) ≤ M3.euclidNormSq w * b := by
    refine nsq_mulVec_embed G y (fun z => √(∑ x, nsq x z ^ 2)) (fun c z => ?_) b h4 w
    have h1 : ∀ x, nsq x ((c : ℂ) • z) = c ^ 2 * nsq x z := by
      intro x
      unfold nsq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [h1, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]
  have h := pairing_sq_le G u₀ (embed y w) hr hP
  rw [← hv, hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hA (pow_nonneg hr 3))
  rw [hn]
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1]
    exact mul_nonneg hb (pow_nonneg hr 3)
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact h'.trans_eq (by ring)) h1

omit [DecidableEq σ] in
/-- `‖G^* u₁‖² ≤ √(m N) r³` from `‖Pₓ G t‖² ≤ m ‖t‖²` and `‖G t‖² ≤ N ‖t‖²`. -/
lemma sum_adjoint_le (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (u₀ : σ × Fin M → ℂ) {r m N : ℝ} (hr : 0 ≤ r)
    (hm : 0 ≤ m) (hN : 0 ≤ N) (hP : ∑ x, nsq x u₀ ^ 2 ≤ r ^ 2)
    (hfib : ∀ x t, nsq x (G *ᵥ t) ≤ m * ∑ j, ‖t j‖ ^ 2)
    (hall : ∀ t : σ × Fin M → ℂ, ∑ x, nsq x (G *ᵥ t) ≤ N * ∑ j, ‖t j‖ ^ 2) :
    ∑ j, ‖(Gᴴ *ᵥ uOne u₀) j‖ ^ 2 ≤ √(m * N) * r ^ 3 := by
  set v := Gᴴ *ᵥ uOne u₀ with hv
  set n := ∑ j, ‖v j‖ ^ 2 with hn
  have h0 : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : star v ⬝ᵥ v = ((n : ℝ) : ℂ) := by
    rw [dotProduct, hn, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow]
    exact Complex.conj_mul' (v j)
  have hA : ∑ x, nsq x (G *ᵥ v) ^ 2 ≤ m * N * n ^ 2 := by
    have h1 : ∑ x, nsq x (G *ᵥ v) ^ 2 ≤ ∑ x, (m * n) * nsq x (G *ᵥ v) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hfib x v) (nsq_nonneg _ _)
    rw [← Finset.mul_sum] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (hall v) (mul_nonneg hm h0)).trans_eq (by ring))
  have hA' : √(∑ x, nsq x (G *ᵥ v) ^ 2) ≤ √(m * N) * n := by
    refine (Real.sqrt_le_sqrt hA).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg hm hN), Real.sqrt_sq h0]
  have h := pairing_sq_le G u₀ v hr hP
  rw [← hv, hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hA' (pow_nonneg hr 3))
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1]
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hr 3)
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact h'.trans_eq (by ring)) h1

omit [DecidableEq σ] in
/-- The rows of `G` in the bracket inequality: `∑_ι ‖Pₓ G W_ι u₀‖² ≤ C ∑_y (S p)_y X_{xy}`. -/
lemma sum_nsq_bracket (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (W : ξ → Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (u₀ : σ × Fin M → ℂ) (C : ℝ) (q : σ → ℝ)
    (h : ∀ f : σ × Fin M → ℂ, ∑ i, ‖f ⬝ᵥ (W i *ᵥ u₀)‖ ^ 2 ≤ C / M * ∑ j, q j.1 * ‖f j‖ ^ 2) (x : σ) :
    ∑ i, nsq x (G *ᵥ (W i *ᵥ u₀)) ≤
      C * ∑ y, q y * ((M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2) := by
  have h1 : ∑ i, nsq x (G *ᵥ (W i *ᵥ u₀)) = ∑ a, ∑ i, ‖(fun j => G (x, a) j) ⬝ᵥ (W i *ᵥ u₀)‖ ^ 2 := by
    unfold nsq
    rw [Finset.sum_comm]
    rfl
  rw [h1]
  refine (Finset.sum_le_sum fun a _ => h _).trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The pairing of two real vectors with `K + E`, from a column bound for `K` and a norm bound for `E`. -/
lemma pairing_walk_le (X K : Matrix σ σ ℂ) (a b : σ → ℝ) {B e : ℝ}
    (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ B) (hE : ‖X - K‖ ≤ e) :
    (star (fun x => (a x : ℂ)) ⬝ᵥ (X *ᵥ fun x => (b x : ℂ))).re ≤
      √(∑ x, a x ^ 2) * (B * ∑ y, |b y|) + e * √(∑ x, a x ^ 2) * √(∑ x, b x ^ 2) := by
  set f : σ → ℂ := fun x => (a x : ℂ) with hf
  set g : σ → ℂ := fun x => (b x : ℂ) with hg
  have hnorm : ∀ c : σ → ℝ, ‖WithLp.toLp 2 (fun x => (c x : ℂ))‖ = √(∑ x, c x ^ 2) := by
    intro c
    rw [EuclideanSpace.norm_eq]
    simp [Complex.norm_real]
  have hK : ‖WithLp.toLp 2 (K *ᵥ g)‖ ≤ B * ∑ y, |b y| := by
    have h1 : WithLp.toLp 2 (K *ᵥ g) = ∑ y, (b y : ℂ) • WithLp.toLp 2 (fun x => K x y) := by
      apply PiLp.ext
      intro x
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [h1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [EuclideanSpace.norm_eq]
    exact hcol y
  have hsplit : star f ⬝ᵥ (X *ᵥ g) = star f ⬝ᵥ (K *ᵥ g) + star f ⬝ᵥ ((X - K) *ᵥ g) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
  have hip : ∀ z : σ → ℂ, ‖star f ⬝ᵥ z‖ ≤ ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 z‖ := by
    intro z
    have h1 : star f ⬝ᵥ z = inner ℂ (WithLp.toLp 2 f) (WithLp.toLp 2 z) := by
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rw [h1]
    exact norm_inner_le_norm _ _
  have hEg : ‖WithLp.toLp 2 ((X - K) *ᵥ g)‖ ≤ e * ‖WithLp.toLp 2 g‖ :=
    (Matrix.l2_opNorm_mulVec (X - K) (WithLp.toLp 2 g)).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  rw [hsplit, Complex.add_re]
  refine add_le_add ((Complex.re_le_norm _).trans ((hip _).trans ?_))
    ((Complex.re_le_norm _).trans ((hip _).trans ?_))
  · rw [hf, hnorm]
    exact mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg _)
  · refine (mul_le_mul_of_nonneg_left hEg (norm_nonneg _)).trans (le_of_eq ?_)
    rw [hf, hg, hnorm, hnorm]
    ring

end QD.Fourth
