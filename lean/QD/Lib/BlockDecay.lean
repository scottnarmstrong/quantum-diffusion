module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Lib.BlockNorm
public import QD.Lib.BlockSchur

/-!
# Library: resolvent norms and the exponential decay of the blocks of a shifted resolvent

The resolvent norm under a definite imaginary part, the norm of the diagonal blocks, and `M7aExpConjClaim` applied to the
shifted
resolvent of a range-one input (proof of Lemma 11.2, proof of Lemma 11.3).
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.BlockDecay

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The inverse with a definite imaginary part -/

lemma norm_inv_le_of_neg_im {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsUnit A) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ v : n → ℂ, δ * ∑ i, ‖v i‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) : ‖A⁻¹‖ ≤ δ⁻¹ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hδ.le) fun u => ?_
  set w := Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹ u with hw
  have hAw : Matrix.toEuclideanCLM (𝕜 := ℂ) A w = u := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) A * Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA), map_one]
    have h2 := congrArg (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n => T u) h1
    exact h2
  clear_value w
  have hin : star w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = inner ℂ w u := by
    rw [← hAw, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  have h1 : δ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖u‖ := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (h w.ofLp).trans ?_
    rw [hin]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0]
    positivity
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  refine le_of_mul_le_mul_left ?_ h0
  linarith [show ‖w‖ * (‖w‖ * δ) = δ * ‖w‖ ^ 2 by ring]

/-- The resolvent norm: `‖G‖ ≤ δ⁻¹` when `Im z + τ S Im g ≥ δ > 0`. -/
lemma norm_shifted_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) (hu : IsUnit (shiftedArg H S s z g)) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ x, δ ≤ z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) : ‖shiftedResolvent H S s z g‖ ≤ δ⁻¹ := by
  refine norm_inv_le_of_neg_im _ hu hδ fun v => ?_
  set d : Λ → ℂ := fun x => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x with hd
  have hA : shiftedArg H S s z g = H - Matrix.diagonal fun p => d p.1 := by
    have : (Matrix.diagonal fun p : Λ × Fin M => d p.1) =
        z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) + ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ g) := by
      ext p q
      rcases eq_or_ne p q with rfl | h
      · simp [hd, orbDiag]
      · simp [orbDiag, h]
    rw [this, shiftedArg, sub_sub]
  have hdim : ∀ x, (d x).im = z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
    intro x
    have : ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
      simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
    simp only [hd, Complex.add_im, Complex.im_ofReal_mul, this]
  have hH0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hD : (star v ⬝ᵥ ((Matrix.diagonal fun p : Λ × Fin M => d p.1) *ᵥ v)).im = ∑ p, (d p.1).im * ‖v p‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Pi.star_apply, Complex.star_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hA, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, hH0, hD, zero_sub, neg_neg, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ((hw p.1).trans (hdim p.1).ge) (sq_nonneg _)

/-! ### The off-diagonal part and the exponential decay of the blocks -/

/-- The part of `H` in the diagonal blocks is no larger than `H`. -/
lemma norm_blockDiagonal_le (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {R : ℝ} (hR : 0 ≤ R) (hH : ‖H‖ ≤ R) :
    ‖(Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0)‖ ≤ R := by
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun x y => if x = y then R else 0) R hR (fun x y => ?_)
    (fun x y => ?_) (fun x => ?_) (fun x y => ?_)
  · split_ifs
    exacts [hR, le_rfl]
  · simp only [eq_comm]
  · simp
  · split_ifs with h
    · subst h
      have : block (Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0) x x = block H x x := by
        ext a b
        simp [block]
      rw [this]
      exact (QD.Lib.norm_block_le H x x).trans hH
    · have : block (Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0) x y = 0 := by
        ext a b
        simp [block, h]
      rw [this, norm_zero]

/-- `M7aExpConjClaim` for the shifted resolvent of a range-one input: the blocks decay exponentially.
-/
lemma exp_block_le {cE : ℝ}
    (hE : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b₁ b₂ : ℝ),
      IsUnit Z → IsRangeOne Z → 0 ≤ b₁ → 0 < b₂ →
      matOpNorm (Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0) ≤ b₁ →
      matOpNorm Z⁻¹ ≤ b₂ →
      ∀ y₀ : Λ,
        let ℓ := cE / (1 + b₁ * b₂)
        let D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
          Matrix.diagonal fun p => ((Real.exp (ℓ * supDist p.1.1 y₀.1) : ℝ) : ℂ)
        let D' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
          Matrix.diagonal fun p => ((Real.exp (-(ℓ * supDist p.1.1 y₀.1)) : ℝ) : ℂ)
        matOpNorm (D * Z * D' - Z) ≤ 1 / (2 * b₂) ∧
        ∀ x : Λ,
          matOpNorm (block Z⁻¹ x y₀) ≤ 2 * b₂ * Real.exp (-(cE * supDist x.1 y₀.1) / (1 + b₁ * b₂)) ∧
          matOpNorm (block Z⁻¹ y₀ x) ≤ 2 * b₂ * Real.exp (-(cE * supDist x.1 y₀.1) / (1 + b₁ * b₂)))
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : IsRangeOne H) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ)
    (hu : IsUnit (shiftedArg H S s z g)) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 < b₂)
    (hoff : ‖H - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0‖ ≤ b₁)
    (hres : ‖shiftedResolvent H S s z g‖ ≤ b₂) (x y : Λ) :
    ‖block (shiftedResolvent H S s z g) x y‖ ≤ 2 * b₂ * Real.exp (-(cE * supDist x.1 y.1) / (1 + b₁ * b₂)) := by
  set Z := shiftedArg H S s z g with hZ
  have hent : ∀ p q : Λ × Fin M, p.1 ≠ q.1 → Z p q = H p q := by
    intro p q h
    have hpq : p ≠ q := fun e => h (congrArg Prod.fst e)
    simp [hZ, shiftedArg, orbDiag, hpq]
  have hrange : IsRangeOne Z := by
    intro u v huv hnb
    ext a b
    have := congrFun (congrFun (hH1 u v huv hnb) a) b
    exact (hent (u, a) (v, b) huv).trans this
  have hoffZ : Z - (Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then Z p q else 0) =
      H - Matrix.of fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0 := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.of_apply]
    split_ifs with h
    · rw [sub_self, sub_self]
    · rw [hent p q h]
  exact ((hE Λ M Z b₁ b₂ hu hrange hb₁ hb₂ ((congrArg matOpNorm hoffZ).le.trans hoff) hres y).2 x).1

end QD.Lib.BlockDecay

