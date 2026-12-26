module

public import QD.Statements.M1.M1Walk
public import QD.Proofs.RowsRow.Columns
public import QD.Lib.SupDist

/-!
# Lemma 18.4: the row, the rows of `X_s` and `K_s`, and the summations

The row of `K_s` is summed with the moments of Lemma 5.5 on the cube.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.RowsRow

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The row and the rows of `X_s` -/

/-- `|Y_s(x)| ≤ √(p_{1,x} p_{2,x})` (proof of Lemma 18.4). -/
lemma norm_rowVector_le (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) (x : Λ) :
    ‖rowVector G₂ G₁ ψ₂ ψ₁ x‖ ≤ √(mass G₂ᴴ ψ₂ x) * √(mass G₁ ψ₁ x) := by
  set u := G₂ᴴ *ᵥ ψ₂ with hu
  set v := G₁ *ᵥ ψ₁ with hv
  have e : rowVector G₂ G₁ ψ₂ ψ₁ x = ∑ a : Fin M, star (u (x, a)) * v (x, a) := by
    have h1 : star ψ₂ ᵥ* G₂ = star u := by
      rw [hu, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [rowVector, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv, Matrix.dotProduct_mulVec, h1]
    change ∑ p : Λ × Fin M, star (u p) * (siteProj M x *ᵥ v) p = _
    simp only [siteProj, Matrix.mulVec_diagonal]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'
      simp [hx']
    · simp
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A row of `X_s = 𝒳(G₂, G₁)` from the columns of `G₂^*` and `G₁` through the basis vectors (proof of Lemma
18.4). -/
lemma sum_twoRes_row_le (hM : 1 ≤ M) (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (P : Λ → ℝ) (hP : ∀ x, 0 ≤ P x)
    {B : ℝ} (h₂ : ∀ o : Fin M, ∑ x, P x * (∑ a, ‖G₂ᴴ (x, a) (y, o)‖ ^ 2) ≤ B)
    (h₁ : ∀ o : Fin M, ∑ x, P x * (∑ a, ‖G₁ (x, a) (y, o)‖ ^ 2) ≤ B) :
    ∑ x, P x * ‖twoRes G₂ G₁ y x‖ ≤ B := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set c₂ : Fin M → Λ → ℝ := fun o x => ∑ a, ‖G₂ᴴ (x, a) (y, o)‖ ^ 2 with hc₂
  set c₁ : Fin M → Λ → ℝ := fun o x => ∑ a, ‖G₁ (x, a) (y, o)‖ ^ 2 with hc₁
  have hx : ∀ x, ‖twoRes G₂ G₁ y x‖ ≤ (M : ℝ)⁻¹ * ∑ o, (c₂ o x + c₁ o x) / 2 := by
    intro x
    unfold twoRes
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_))
      (inv_nonneg.2 hM0.le)
    refine (norm_sum_le _ _).trans ?_
    simp only [hc₂, hc₁, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
    nlinarith only [sq_nonneg (‖G₂ (y, o) (x, a)‖ - ‖G₁ (x, a) (y, o)‖)]
  have e : ∑ x, P x * ((M : ℝ)⁻¹ * ∑ o, (c₂ o x + c₁ o x) / 2) =
      (M : ℝ)⁻¹ * ∑ o, (∑ x, P x * c₂ o x + ∑ x, P x * c₁ o x) / 2 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun x _ => by ring
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hP x)).trans (e.le.trans ?_)
  rw [inv_mul_le_iff₀ hM0]
  have h : ∀ o, (∑ x, P x * c₂ o x + ∑ x, P x * c₁ o x) / 2 ≤ B := by
    intro o
    have := h₂ o
    have := h₁ o
    simp only [hc₂, hc₁]
    linarith
  exact (Finset.sum_le_sum fun o _ => h o).trans_eq (by simp)

/-! ### The rows of `K_s` -/

lemma one_add_pow_le {t : ℝ} (ht : 0 ≤ t) (q : ℕ) : (1 + t) ^ q ≤ 2 ^ q * (1 + t ^ q) := by
  have h1 : 1 + t ≤ 2 * max 1 t := by
    have := le_max_left 1 t
    have := le_max_right 1 t
    linarith
  refine (pow_le_pow_left₀ (by linarith) h1 q).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (pow_nonneg ht _)
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left zero_le_one

/-- The moments of the rows of `K_s` with the weight `(1 + |x - y|_∞/h)^q`, `q ≤ Q`, from the moments of
Lemma 5.5 of orders `0` and `q`. -/
lemma sum_walk_row_le {K : Matrix Λ Λ ℂ} {h : ℝ} (hh : 0 ≤ h) (Cm : ℝ → ℝ)
    (hmom : ∀ m : ℝ, 0 ≤ m → ∀ x : Λ, ∑ y, ((supDist x.1 y.1 : ℝ) / h) ^ m * ‖K x y‖ ≤ Cm m * h ^ 2)
    {q Q : ℕ} (hq : q ≤ Q) (y : Λ) :
    ∑ x, (1 + (supDist x.1 y.1 : ℝ) / h) ^ q * ‖K y x‖ ≤
      2 ^ Q * (∑ m ∈ Finset.range (Q + 1), (|Cm 0| + |Cm m|)) * h ^ 2 := by
  set t : Λ → ℝ := fun x => (supDist y.1 x.1 : ℝ) / h with ht
  have ht0 : ∀ x, 0 ≤ t x := fun x => div_nonneg (Nat.cast_nonneg _) hh
  have h0 : ∑ x, ‖K y x‖ ≤ Cm 0 * h ^ 2 := by
    simpa only [Real.rpow_zero, one_mul] using hmom 0 le_rfl y
  have h1 : ∑ x, t x ^ q * ‖K y x‖ ≤ Cm q * h ^ 2 := by
    simpa only [Real.rpow_natCast] using hmom q (Nat.cast_nonneg q) y
  have hsum : ∑ x, (1 + (supDist x.1 y.1 : ℝ) / h) ^ q * ‖K y x‖ ≤
      2 ^ q * (∑ x, ‖K y x‖ + ∑ x, t x ^ q * ‖K y x‖) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [QD.Lib.SupDist.supDist_comm x.1 y.1]
    refine (mul_le_mul_of_nonneg_right (one_add_pow_le (ht0 x) q) (norm_nonneg _)).trans_eq ?_
    ring
  have hle : |Cm 0| + |Cm q| ≤ ∑ m ∈ Finset.range (Q + 1), (|Cm 0| + |Cm m|) :=
    Finset.single_le_sum (f := fun m : ℕ => |Cm 0| + |Cm m|) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hq))
  have h2 : ∑ x, ‖K y x‖ + ∑ x, t x ^ q * ‖K y x‖ ≤
      (∑ m ∈ Finset.range (Q + 1), (|Cm 0| + |Cm m|)) * h ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (sq_nonneg h))
    rw [add_mul]
    exact add_le_add (h0.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg h)))
      (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg h)))
  rw [mul_assoc]
  refine hsum.trans (mul_le_mul (pow_le_pow_right₀ one_le_two hq) h2 ?_ (pow_nonneg zero_le_two _))
  exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg (ht0 x) _) (norm_nonneg _))

/-! ### The three summations -/

section Summation

variable {Y : Λ → ℂ} {p₁ p₂ w : Λ → ℝ} {h D : ℝ}

lemma sqrt_sum_norm_sq_le (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x) (hY : ∀ x, ‖Y x‖ ≤ √(p₂ x) * √(p₁ x))
    (hD : 0 ≤ D) (h₁ : ∑ x, p₁ x ^ 2 ≤ D * h) (h₂ : ∑ x, p₂ x ^ 2 ≤ D * h) :
    √(∑ x, ‖Y x‖ ^ 2) ≤ √D * √h := by
  rw [← Real.sqrt_mul hD]
  refine Real.sqrt_le_sqrt ?_
  have h0 : 0 ≤ D * h := (Finset.sum_nonneg fun x _ => sq_nonneg (p₁ x)).trans h₁
  have hx : ∀ x, ‖Y x‖ ^ 2 ≤ p₂ x * p₁ x := by
    intro x
    refine (pow_le_pow_left₀ (norm_nonneg _) (hY x) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (hp₂ x), Real.sq_sqrt (hp₁ x)]
  refine (Finset.sum_le_sum fun x _ => hx x).trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  exact (mul_le_mul (Real.sqrt_le_sqrt h₂) (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt h0)

lemma sum_weighted_norm_le (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x) (hY : ∀ x, ‖Y x‖ ≤ √(p₂ x) * √(p₁ x))
    (hw : ∀ x, 0 ≤ w x) (P : Λ → ℝ) (hP : ∀ x, 0 ≤ P x) {B : ℝ} (hB : 0 ≤ B)
    (h₂ : ∑ x, w x * P x ^ 2 * p₂ x ≤ B) (h₁ : ∑ x, w x * p₁ x ≤ B) :
    ∑ x, w x * P x * ‖Y x‖ ≤ B := by
  have hx : ∀ x, w x * P x * ‖Y x‖ ≤ √(w x * P x ^ 2 * p₂ x) * √(w x * p₁ x) := by
    intro x
    refine (mul_le_mul_of_nonneg_left (hY x) (mul_nonneg (hw x) (hP x))).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (hw x) (sq_nonneg _)), Real.sqrt_mul (hw x), Real.sqrt_mul (hw x),
      Real.sqrt_sq (hP x)]
    conv_lhs => rw [← Real.mul_self_sqrt (hw x)]
    ring
  refine (Finset.sum_le_sum fun x _ => hx x).trans ((Real.sum_sqrt_mul_sqrt_le _
    (fun x => mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (hp₂ x)) fun x => mul_nonneg (hw x) (hp₁ x)).trans ?_)
  exact (mul_le_mul (Real.sqrt_le_sqrt h₂) (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hB)

end Summation

/-- The third bound (proof of Lemma 18.4): the triangle inequality for the displacement, then the sum over `x`, then
over
`y'`, which leaves the weight `1 + S u ≤ w` on `|Y|`. -/
lemma sum_row_matrix_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (hnear : ∀ x y : Λ, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) {h D Ck B : ℝ} (hh : 1 ≤ h) (hD : 0 ≤ D) (hCk : 0 ≤ Ck)
    (Y : Λ → ℂ) (R : Λ → Λ → ℝ) (hR : ∀ y x, 0 ≤ R y x) (u w : Λ → ℝ) (hu : ∀ y, 0 ≤ u y)
    (hw : ∀ x, 1 + (S *ᵥ u) x ≤ w x) (x₀ : Λ) (q : ℕ)
    (hrows : ∀ y, ∑ x, (1 + (supDist x.1 y.1 : ℝ) / h) ^ q * R y x ≤ h ^ 2 * (D * u y + Ck))
    (hY : ∑ x, w x * (1 + (supDist x.1 x₀.1 : ℝ) / h) ^ q * ‖Y x‖ ≤ B) :
    ∑ x, (1 + (supDist x.1 x₀.1 : ℝ) / h) ^ q * ∑ x', ∑ y', ‖Y x'‖ * S x' y' * R y' x ≤
      2 ^ q * h ^ 2 * (D + Ck) * B := by
  have hh0 : 0 < h := lt_of_lt_of_le one_pos hh
  set P : Λ → Λ → ℝ := fun x y => 1 + (supDist x.1 y.1 : ℝ) / h with hPdef
  have hP : ∀ x y, 0 ≤ P x y := fun x y => add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hh0.le)
  have htri : ∀ x x' y' : Λ, S x' y' ≠ 0 → P x x₀ ≤ 2 * P x y' * P x' x₀ := by
    intro x x' y' hne
    have h1 : supDist x.1 x₀.1 ≤ supDist x.1 y'.1 + 1 + supDist x'.1 x₀.1 := by
      have a1 := QD.Lib.Walk.supDist_triangle x.1 y'.1 x₀.1
      have a2 := QD.Lib.Walk.supDist_triangle y'.1 x'.1 x₀.1
      have a3 := hnear x' y' hne
      rw [QD.Lib.SupDist.supDist_comm y'.1 x'.1] at a2
      omega
    have h2 : (supDist x.1 x₀.1 : ℝ) / h ≤
        (supDist x.1 y'.1 : ℝ) / h + 1 / h + (supDist x'.1 x₀.1 : ℝ) / h := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hh0.le
    have h3 : 1 / h ≤ 1 := (div_le_one hh0).2 hh
    have h4 : (0 : ℝ) ≤ (supDist x.1 y'.1 : ℝ) / h := div_nonneg (Nat.cast_nonneg _) hh0.le
    have h5 : (0 : ℝ) ≤ (supDist x'.1 x₀.1 : ℝ) / h := div_nonneg (Nat.cast_nonneg _) hh0.le
    simp only [hPdef]
    nlinarith only [h2, h3, h4, h5, mul_nonneg h4 h5]
  have e : ∑ x, P x x₀ ^ q * ∑ x', ∑ y', ‖Y x'‖ * S x' y' * R y' x =
      ∑ x', ∑ y', ∑ x, P x x₀ ^ q * (‖Y x'‖ * S x' y' * R y' x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_comm
  have hxy : ∀ x' y' : Λ, ∑ x, P x x₀ ^ q * (‖Y x'‖ * S x' y' * R y' x) ≤
      2 ^ q * h ^ 2 * (‖Y x'‖ * P x' x₀ ^ q) * (S x' y' * (D * u y' + Ck)) := by
    intro x' y'
    have h0 : 0 ≤ ‖Y x'‖ * S x' y' := mul_nonneg (norm_nonneg _) (hS _ _)
    have h1 : ∀ x, P x x₀ ^ q * (‖Y x'‖ * S x' y' * R y' x) ≤
        2 ^ q * P x' x₀ ^ q * (‖Y x'‖ * S x' y') * (P x y' ^ q * R y' x) := by
      intro x
      by_cases hne : S x' y' = 0
      · simp [hne]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hP _ _) (htri x x' y' hne) q)
        (mul_nonneg h0 (hR _ _))).trans_eq ?_
      rw [mul_pow, mul_pow]
      ring
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hrows y') (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
      (pow_nonneg (hP _ _) _)) h0)).trans_eq ?_
    ring
  have hy : ∀ x' : Λ, ∑ y', S x' y' * (D * u y' + Ck) ≤ (D + Ck) * w x' := by
    intro x'
    have e1 : ∑ y', S x' y' * (D * u y' + Ck) = D * (S *ᵥ u) x' + Ck := by
      change _ = D * (∑ y', S x' y' * u y') + Ck
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow x', one_mul, Finset.mul_sum, mul_left_comm]
    have h1 : 0 ≤ (S *ᵥ u) x' := Finset.sum_nonneg fun y _ => mul_nonneg (hS _ _) (hu _)
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw x') (add_nonneg hD hCk))
    nlinarith only [mul_nonneg hCk h1, hD]
  refine e.le.trans ((Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => hxy x' y').trans ?_)
  have h6 : ∀ x', ∑ y', 2 ^ q * h ^ 2 * (‖Y x'‖ * P x' x₀ ^ q) * (S x' y' * (D * u y' + Ck)) ≤
      2 ^ q * h ^ 2 * (D + Ck) * (w x' * P x' x₀ ^ q * ‖Y x'‖) := by
    intro x'
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hy x') (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))
      (mul_nonneg (norm_nonneg _) (pow_nonneg (hP _ _) _)))).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun x' _ => h6 x').trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hY (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))
    (add_nonneg hD hCk))

end QD.RowsRow
