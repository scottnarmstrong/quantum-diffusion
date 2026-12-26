module

public import QD.Lib.CellAverage

/-!
# The transform of a real datum (§5.6)

For `Δ = 0` the transform `T_τ = 1 + v_*⁻¹ diag([v]) 𝒬` does not depend on `τ > 0`, has real entries, and is invertible for
`v > 0`: it is `1 - 𝒬 + diag(v / v_*) 𝒬` with `𝒬` a symmetric projection.
-/

@[expose] public section

open scoped Matrix

namespace QD.Continuation

open QD.Lib

section Generic

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `⟨A f, w⟩ = ⟨f, A^* w⟩`. -/
lemma star_mulVec_dot' (A : Matrix n n ℂ) (f w : n → ℂ) : star (A *ᵥ f) ⬝ᵥ w = star f ⬝ᵥ (Aᴴ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- `1 - Q + diag(r) Q` is invertible for a symmetric projection `Q` and `r > 0`. -/
lemma isUnit_one_sub_add_diag {Q : Matrix n n ℂ} (hQQ : Q * Q = Q) (hQh : Qᴴ = Q) {r : n → ℝ}
    (hr : ∀ x, 0 < r x) : IsUnit (1 - Q + Matrix.diagonal (fun x => (r x : ℂ)) * Q) := by
  set D := Matrix.diagonal (fun x => (r x : ℂ))
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ f, (1 - Q + D * Q) *ᵥ f = 0 → f = 0 := by
    intro f hf
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hf
    set g := Q *ᵥ f with hg
    have hQg : Q *ᵥ g = g := by rw [hg, Matrix.mulVec_mulVec, hQQ]
    have hQD : Q *ᵥ (D *ᵥ g) = 0 := by
      have := congrArg (Q *ᵥ ·) hf
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_zero] at this
      rw [← hg, hQg, sub_self, zero_add] at this
      exact this
    have hdot : star g ⬝ᵥ (D *ᵥ g) = 0 :=
      calc star g ⬝ᵥ (D *ᵥ g) = star (Q *ᵥ g) ⬝ᵥ (D *ᵥ g) := by rw [hQg]
        _ = star g ⬝ᵥ (Qᴴ *ᵥ (D *ᵥ g)) := star_mulVec_dot' _ _ _
        _ = 0 := by rw [hQh, hQD, dotProduct_zero]
    have hsum : ∑ x, r x * Complex.normSq (g x) = 0 := by
      have h2 := congrArg Complex.re hdot
      simp only [dotProduct, D, Matrix.mulVec_diagonal, Complex.re_sum, Complex.zero_re] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.normSq_apply]
      ring
    have hg0 : g = 0 := by
      funext x
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
        mul_nonneg (hr y).le (Complex.normSq_nonneg (g y)))).1 hsum x (Finset.mem_univ _)
      rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h (hr x).ne'
      · exact Complex.normSq_eq_zero.1 h
    rw [hg0, Matrix.mulVec_zero, sub_zero, add_zero] at hf
    exact hf
  intro f f' h
  have := key (f - f') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.1 this

end Generic

variable {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ)

/-- `𝒬² = 𝒬`. -/
lemma cellAverage_mul_self : cellAverage 𝒢 * cellAverage 𝒢 = cellAverage 𝒢 := by
  ext x y
  rw [Matrix.mul_apply]
  have hz : ∀ z, cellAverage 𝒢 x z * cellAverage 𝒢 z y = cellAverage 𝒢 x z * cellAverage 𝒢 x y := by
    intro z
    by_cases h : 𝒢.part x.1 = 𝒢.part z.1
    · have e : cellAverage 𝒢 z y = cellAverage 𝒢 x y := by
        simp only [cellAverage, h]
      rw [e]
    · have e : cellAverage 𝒢 x z = 0 := by simp only [cellAverage, h, ite_false]
      rw [e, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun z _ => hz z, ← Finset.sum_mul]
  have h1 := congrFun (cellAverage_mulVec_one 𝒢) x
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h1
  rw [h1, one_mul]

/-- `𝒬^* = 𝒬`. -/
lemma cellAverage_conjTranspose : (cellAverage 𝒢)ᴴ = cellAverage 𝒢 := by
  ext x y
  rw [Matrix.conjTranspose_apply, ← Matrix.transpose_apply (cellAverage 𝒢) x y, cellAverage_transpose,
    cellAverage_eq_cplx]
  simp only [cplx, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]

variable {vs : ℝ} (hvs : 0 < vs) {v : Λ → ℝ}
include hvs

/-- For `τ > 0`, `T_τ = 1 - 𝒬 + diag(v / v_*) 𝒬`. -/
lemma transformT_zero_eq {τ : ℝ} (hτ : 0 < τ) :
    transformT (cellAverage 𝒢) τ 0 (vs : ℂ) (fun x => (v x : ℂ)) =
      1 - cellAverage 𝒢 + Matrix.diagonal (fun x => ((v x / vs : ℝ) : ℂ)) * cellAverage 𝒢 := by
  have hvs' : (vs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hvs.ne'
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hk : (τ : ℂ) / (0 + τ * vs) = (vs : ℂ)⁻¹ := by
    rw [zero_add, div_mul_cancel_left₀ hτ']
  rw [transformT, hk, ← Matrix.smul_mul]
  have hd : (vs : ℂ)⁻¹ • Matrix.diagonal (fun x => (v x : ℂ) - vs) =
      Matrix.diagonal (fun x => ((v x / vs : ℝ) : ℂ)) - 1 := by
    ext x y
    by_cases h : x = y
    · subst h
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul,
        Complex.ofReal_div]
      field_simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [hd, Matrix.sub_mul, Matrix.one_mul]
  abel

/-- The transform of a positive real datum is invertible. -/
lemma isUnit_transformT_zero (hv : ∀ x, 0 < v x) {τ : ℝ} (hτ : 0 < τ) :
    IsUnit (transformT (cellAverage 𝒢) τ 0 (vs : ℂ) (fun x => (v x : ℂ))) := by
  rw [transformT_zero_eq 𝒢 hvs hτ]
  exact isUnit_one_sub_add_diag (cellAverage_mul_self 𝒢) (cellAverage_conjTranspose 𝒢)
    fun x => div_pos (hv x) hvs

/-- The transform of a real datum has real entries. -/
lemma transformT_zero_real {τ : ℝ} (hτ : 0 < τ) (x y : Λ) :
    star (transformT (cellAverage 𝒢) τ 0 (vs : ℂ) (fun x => (v x : ℂ)) x y) =
      transformT (cellAverage 𝒢) τ 0 (vs : ℂ) (fun x => (v x : ℂ)) x y := by
  rw [transformT_zero_eq 𝒢 hvs hτ, cellAverage_eq_cplx]
  have e : (1 : Matrix Λ Λ ℂ) - cplx (realAverage 𝒢) +
      Matrix.diagonal (fun x => ((v x / vs : ℝ) : ℂ)) * cplx (realAverage 𝒢) =
      cplx (1 - realAverage 𝒢 + Matrix.diagonal (fun x => v x / vs) * realAverage 𝒢) := by
    ext a b
    simp only [cplx, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.one_apply]
    push_cast
    split_ifs <;> simp
  rw [e]
  simp only [cplx, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]

end QD.Continuation
