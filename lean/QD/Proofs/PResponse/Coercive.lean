module

public import QD.Lib.RelNormForms
public import QD.Lib.DetBounds

/-!
# Proposition 17.1: coercivity in the norm `|u|_*` (Step 2 of the proof)

With `|u|_*² = ‖u‖₂² + r²τ|u|_τ²` (`starNorm κ Φ u`, `κ = r²τ`, `|u|_τ² = u^*Φu`) and the
two-sided form norm `‖Y‖_*` (`FormBd κ Φ Y e`: `|f^*Yw| ≤ e|f|_*|w|_*`):

* `re_cube_ge`: `Re⟨u, ℒu⟩ ≥ ½a|u|_*²` for `ℒ = κ𝒞_s + ζ diag(ϖ)` when `‖𝒞_s - Φ‖_Φ ≤ ½`, `ϖ` real and `≥ ½`, `Re ζ ≥ a`,
  `a ≤ 1` ("It follows that `Re⟨u,ℒu⟩ ≥ ½J^{-ν}|u|_*²`").
* `re_ge_of_formBd`: a perturbation of form norm `e` lowers the coercivity constant by `e`.
* `starNorm_le_of_eq`: the solution bound `|v|_* ≤ (‖b‖₂ + e|w|_*)/a` for `𝒜v = b - Yw` (Step 3 ).
* `isUnit_of_coercive`: a coercive matrix is invertible.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.PResponse

open QD.Lib.RelNormForms

variable {n : Type*} [Fintype n]

/-- The norm `|u|_*² = ‖u‖₂² + κ u^*Φu` (proof of Proposition 17.1). -/
noncomputable def starNorm (κ : ℝ) (Φ : Matrix n n ℂ) (u : n → ℂ) : ℝ :=
  √(∑ x, ‖u x‖ ^ 2 + κ * (star u ⬝ᵥ (Φ *ᵥ u)).re)

/-- The two-sided form bound `‖Y‖_* ≤ e` (proof of Proposition 17.1). -/
def FormBd (κ : ℝ) (Φ Y : Matrix n n ℂ) (e : ℝ) : Prop :=
  ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ e * starNorm κ Φ f * starNorm κ Φ w

variable {κ : ℝ} {Φ : Matrix n n ℂ}

lemma neg_re_le_norm' (z : ℂ) : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)

lemma starNorm_nonneg (κ : ℝ) (Φ : Matrix n n ℂ) (u : n → ℂ) : 0 ≤ starNorm κ Φ u := Real.sqrt_nonneg _

lemma starNorm_sq (hκ : 0 ≤ κ) (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) (u : n → ℂ) :
    starNorm κ Φ u ^ 2 = ∑ x, ‖u x‖ ^ 2 + κ * (star u ⬝ᵥ (Φ *ᵥ u)).re :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hκ (hΦ u)))

lemma l2_le_starNorm (hκ : 0 ≤ κ) (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) (u : n → ℂ) :
    √(∑ x, ‖u x‖ ^ 2) ≤ starNorm κ Φ u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hκ (hΦ u)))

lemma sqrt_mul_formLen_le (hκ : 0 ≤ κ) (u : n → ℂ) : √κ * formLen Φ u ≤ starNorm κ Φ u := by
  unfold formLen starNorm
  rw [← Real.sqrt_mul hκ]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `|f^* w| ≤ ‖f‖₂ ‖w‖₂`. -/
lemma norm_dot_le_l2 (f w : n → ℂ) : ‖star f ⬝ᵥ w‖ ≤ √(∑ x, ‖f x‖ ^ 2) * √(∑ x, ‖w x‖ ^ 2) := by
  have h := QD.Lib.DetBounds.norm_dot_le_nv f w
  rwa [QD.Lib.nv, QD.Lib.nv, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h

lemma formBd_add {Y Y' : Matrix n n ℂ} {e e' : ℝ} (h : FormBd κ Φ Y e) (h' : FormBd κ Φ Y' e') :
    FormBd κ Φ (Y + Y') (e + e') := fun f w => by
  rw [Matrix.add_mulVec, dotProduct_add]
  refine (norm_add_le _ _).trans ?_
  have := h f w
  have := h' f w
  nlinarith

lemma formBd_mono {Y : Matrix n n ℂ} {e e' : ℝ} (h : FormBd κ Φ Y e) (hee : e ≤ e') : FormBd κ Φ Y e' := fun f w =>
  (h f w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hee (starNorm_nonneg _ _ _))
    (starNorm_nonneg _ _ _))

/-- `‖κY‖_* ≤ e` from `‖Y‖_Φ ≤ e`. -/
lemma formBd_smul_of_relNorm (hκ : 0 ≤ κ) {Y : Matrix n n ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : relNorm Φ Y ≤ ENNReal.ofReal e) : FormBd κ Φ (((κ : ℝ) : ℂ) • Y) e := fun f w => by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
  have h1 := norm_form_le_of_relNorm_le he h f w
  have h2 := sqrt_mul_formLen_le (Φ := Φ) hκ f
  have h3 := sqrt_mul_formLen_le (Φ := Φ) hκ w
  have hk : κ = √κ * √κ := (Real.mul_self_sqrt hκ).symm
  have hf0 := formLen_nonneg Φ f
  have hw0 := formLen_nonneg Φ w
  have hs0 := Real.sqrt_nonneg κ
  calc κ * ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ κ * (e * formLen Φ f * formLen Φ w) := mul_le_mul_of_nonneg_left h1 hκ
    _ = e * (√κ * formLen Φ f) * (√κ * formLen Φ w) := by
      linear_combination (e * formLen Φ f * formLen Φ w) * hk
    _ ≤ e * starNorm κ Φ f * starNorm κ Φ w :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 he) h3 (mul_nonneg hs0 hw0)
        (mul_nonneg he (starNorm_nonneg _ _ _))

/-- `‖diag(d)‖_* ≤ m` for `|d| ≤ m`. -/
lemma formBd_diagonal [DecidableEq n] (hκ : 0 ≤ κ) (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) {d : n → ℂ} {m : ℝ}
    (hm : 0 ≤ m) (hd : ∀ x, ‖d x‖ ≤ m) : FormBd κ Φ (Matrix.diagonal d) m := fun f w => by
  have h1 : ‖star f ⬝ᵥ (Matrix.diagonal d *ᵥ w)‖ ≤ m * √(∑ x, ‖f x‖ ^ 2) * √(∑ x, ‖w x‖ ^ 2) := by
    refine (norm_dot_le_l2 f _).trans ?_
    have h2 : √(∑ x, ‖(Matrix.diagonal d *ᵥ w) x‖ ^ 2) ≤ m * √(∑ x, ‖w x‖ ^ 2) := by
      rw [← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
      rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd x) 2) (sq_nonneg _)
    calc √(∑ x, ‖f x‖ ^ 2) * √(∑ x, ‖(Matrix.diagonal d *ᵥ w) x‖ ^ 2)
        ≤ √(∑ x, ‖f x‖ ^ 2) * (m * √(∑ x, ‖w x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = m * √(∑ x, ‖f x‖ ^ 2) * √(∑ x, ‖w x‖ ^ 2) := by ring
  refine h1.trans ?_
  gcongr
  · exact mul_nonneg hm (Real.sqrt_nonneg _)
  · exact l2_le_starNorm hκ hΦ f
  · exact l2_le_starNorm hκ hΦ w

/-- The conjugate vector has the same `|·|_*` when the form does not see conjugation. -/
lemma starNorm_star (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re)
    (hstar : ∀ f : n → ℂ, formLen Φ (star f) = formLen Φ f) (u : n → ℂ) :
    starNorm κ Φ (star u) = starNorm κ Φ u := by
  have h1 : ∑ x, ‖(star u) x‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := by simp
  have h2 : (star (star u) ⬝ᵥ (Φ *ᵥ star u)).re = (star u ⬝ᵥ (Φ *ᵥ u)).re := by
    have h := congrArg (fun t => t ^ 2) (hstar u)
    simp only [formLen] at h
    rwa [Real.sq_sqrt (hΦ _), Real.sq_sqrt (hΦ _)] at h
  rw [starNorm, starNorm, h1, h2]

/-- Transposition keeps the two-sided form bound when the form does not see conjugation. -/
lemma formBd_transpose (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re)
    (hstar : ∀ f : n → ℂ, formLen Φ (star f) = formLen Φ f) {Y : Matrix n n ℂ} {e : ℝ} (h : FormBd κ Φ Y e) :
    FormBd κ Φ Yᵀ e := fun f w => by
  have e1 : star f ⬝ᵥ (Yᵀ *ᵥ w) = star (star w) ⬝ᵥ (Y *ᵥ star f) := by
    rw [star_star, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [e1]
  refine (h (star w) (star f)).trans_eq ?_
  rw [starNorm_star hΦ hstar, starNorm_star hΦ hstar, mul_right_comm]

/-- `u^* diag(ϖ) u = ∑ ϖₓ|uₓ|²`. -/
lemma star_dot_diagonal [DecidableEq n] (ϖ u : n → ℂ) :
    star u ⬝ᵥ (Matrix.diagonal ϖ *ᵥ u) = ∑ x, ϖ x * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- **Coercivity of `ℒ = κ𝒞_s + ζ diag(ϖ)`** (proof of Proposition 17.1): from `‖𝒞_s - Φ‖_Φ ≤ δ ≤ ½`, `ϖ` real and
`≥ ½`, and
`0 < a ≤ Re ζ`, `a ≤ 1`: `Re⟨u, ℒu⟩ ≥ ½a|u|_*²`. -/
theorem re_cube_ge [DecidableEq n] (hκ : 0 ≤ κ) (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) {Cs : Matrix n n ℂ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : relNorm Φ (Cs - Φ) ≤ ENNReal.ofReal δ) {ϖ : n → ℂ}
    (hϖ : ∀ x, (ϖ x).im = 0 ∧ 1 / 2 ≤ (ϖ x).re) {ζ : ℂ} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hζ : a ≤ ζ.re) (u : n → ℂ) :
    a / 2 * starNorm κ Φ u ^ 2 ≤ (star u ⬝ᵥ ((((κ : ℝ) : ℂ) • Cs + ζ • Matrix.diagonal ϖ) *ᵥ u)).re := by
  have hR' := norm_form_le_of_relNorm_le hδ0 hR u u
  have hfl : formLen Φ u * formLen Φ u = (star u ⬝ᵥ (Φ *ᵥ u)).re := Real.mul_self_sqrt (hΦ u)
  have hCs : (star u ⬝ᵥ (Cs *ᵥ u)).re ≥ (1 - δ) * (star u ⬝ᵥ (Φ *ᵥ u)).re := by
    have e1 : star u ⬝ᵥ (Cs *ᵥ u) = star u ⬝ᵥ (Φ *ᵥ u) + star u ⬝ᵥ ((Cs - Φ) *ᵥ u) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      ring
    have e2 := neg_re_le_norm' (star u ⬝ᵥ ((Cs - Φ) *ᵥ u))
    rw [e1, Complex.add_re]
    nlinarith
  have hD : (ζ * (star u ⬝ᵥ (Matrix.diagonal ϖ *ᵥ u))).re ≥ a / 2 * ∑ x, ‖u x‖ ^ 2 := by
    rw [star_dot_diagonal, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc, Complex.re_mul_ofReal, Complex.mul_re, (hϖ x).1, mul_zero, sub_zero]
    have ha0 : 0 ≤ ‖u x‖ ^ 2 := sq_nonneg _
    have := (hϖ x).2
    have hz : a / 2 ≤ ζ.re * (ϖ x).re := by nlinarith
    exact mul_le_mul_of_nonneg_right hz ha0
  rw [starNorm_sq hκ hΦ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have hΦu := hΦ u
  have hs : 0 ≤ ∑ x, ‖u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk2 : κ * ((1 - δ) * (star u ⬝ᵥ (Φ *ᵥ u)).re) ≤ κ * (star u ⬝ᵥ (Cs *ᵥ u)).re :=
    mul_le_mul_of_nonneg_left hCs hκ
  have hk3 : a / 2 * (κ * (star u ⬝ᵥ (Φ *ᵥ u)).re) ≤ κ * ((1 - δ) * (star u ⬝ᵥ (Φ *ᵥ u)).re) := by
    have := mul_nonneg hκ hΦu
    nlinarith
  nlinarith

/-- A perturbation of form norm `e` lowers the coercivity constant by `e` (proof of Proposition
17.1). -/
theorem re_ge_of_formBd {L A : Matrix n n ℂ} {a e : ℝ} (hL : ∀ u, a * starNorm κ Φ u ^ 2 ≤ (star u ⬝ᵥ (L *ᵥ u)).re)
    (hY : FormBd κ Φ (A - L) e) (u : n → ℂ) : (a - e) * starNorm κ Φ u ^ 2 ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
  have e1 : star u ⬝ᵥ (A *ᵥ u) = star u ⬝ᵥ (L *ᵥ u) + star u ⬝ᵥ ((A - L) *ᵥ u) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY u u
  have h2 := neg_re_le_norm' (star u ⬝ᵥ ((A - L) *ᵥ u))
  have h3 := hL u
  rw [e1, Complex.add_re]
  nlinarith

/-- **The solution bound** (proof of Proposition 17.1): if `Re⟨v, 𝒜v⟩ ≥ a|v|_*²` and `𝒜v = b - Yw` with
`‖Y‖_* ≤ e`, then
`|v|_* ≤ (‖b‖₂ + e|w|_*)/a`. -/
theorem starNorm_le_of_eq (hκ : 0 ≤ κ) (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) {A Y : Matrix n n ℂ}
    {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hA : ∀ u, a * starNorm κ Φ u ^ 2 ≤ (star u ⬝ᵥ (A *ᵥ u)).re)
    (hY : FormBd κ Φ Y e) {v b w : n → ℂ} (hv : A *ᵥ v = b - Y *ᵥ w) :
    starNorm κ Φ v ≤ (√(∑ x, ‖b x‖ ^ 2) + e * starNorm κ Φ w) / a := by
  have h1 := hA v
  rw [hv, dotProduct_sub, Complex.sub_re] at h1
  have h2 := (Complex.re_le_norm (star v ⬝ᵥ b)).trans (norm_dot_le_l2 v b)
  have h3 := neg_re_le_norm' (star v ⬝ᵥ (Y *ᵥ w))
  have h4 := hY v w
  have h5 := l2_le_starNorm hκ hΦ v
  have hs := starNorm_nonneg κ Φ v
  have hw := starNorm_nonneg κ Φ w
  have hb := Real.sqrt_nonneg (∑ x, ‖b x‖ ^ 2)
  rw [le_div_iff₀ ha]
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    positivity
  · have key : starNorm κ Φ v * (starNorm κ Φ v * a) ≤
        starNorm κ Φ v * (√(∑ x, ‖b x‖ ^ 2) + e * starNorm κ Φ w) := by
      nlinarith [mul_le_mul_of_nonneg_left h5 hb]
    exact (mul_le_mul_iff_of_pos_left h0).1 key

/-- A coercive matrix is invertible. -/
theorem isUnit_of_coercive [DecidableEq n] (hκ : 0 ≤ κ) (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) {A : Matrix n n ℂ} {a : ℝ}
    (ha : 0 < a) (hA : ∀ u, a * starNorm κ Φ u ^ 2 ≤ (star u ⬝ᵥ (A *ᵥ u)).re) : IsUnit A := by
  refine (Matrix.mulVec_injective_iff_isUnit).1 fun u v huv => ?_
  have h0 : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have h1 := hA (u - v)
  rw [h0, dotProduct_zero, Complex.zero_re] at h1
  have h2 : starNorm κ Φ (u - v) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (starNorm κ Φ (u - v))]
  have h3 := l2_le_starNorm hκ hΦ (u - v)
  have h4 : starNorm κ Φ (u - v) = 0 := by nlinarith [starNorm_nonneg κ Φ (u - v)]
  rw [h4] at h3
  have h5 : ∑ x, ‖(u - v) x‖ ^ 2 = 0 := by
    have := Real.sqrt_nonneg (∑ x, ‖(u - v) x‖ ^ 2)
    have h6 : √(∑ x, ‖(u - v) x‖ ^ 2) = 0 := le_antisymm h3 this
    rwa [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h6
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h5
  funext x
  have := h5 x (Finset.mem_univ x)
  rw [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at this
  exact this

end QD.PResponse
