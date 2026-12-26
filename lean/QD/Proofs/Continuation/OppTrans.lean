module

public import QD.Proofs.Continuation.OppAlg

/-!
# The transforms for opposite signs (proof of Proposition 5.9)

`T_τ = 1 + κ_τ diag(v - v_*)𝒬` with `κ_τ = τ/(Δ + τv_*)`. Since `Δ + τv_* = v_*(λ - s)`, the symbol bound (5.8) at
`u = 1` gives `|κ_τ| ≤ c⁻²` and `|κ_{τ'} - κ_τ| ≤ c⁻⁴|Δ|/(|Δ| + τ')`. Near the reference `T_τ` and `𝒮_τ` are within `CR₀` of
the identity, and their differences for two data are bounded by `C‖diag([v])𝒬‖`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Continuation

variable {n : Type*} [Fintype n] [DecidableEq n]

section Scalar

variable {m₁ m₂ Δ vs : ℂ} {c : ℝ}

/-- `|Δ + tv_*| ≥ c²(|Δ| + t)`. -/
lemma kappa_den (hc : 0 < c) (hvs : vs ≠ 0) (hlam : walkLambda m₁ m₂ = 1 + Δ / vs) (hre : c ≤ vs.re)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 → c * (‖Δ‖ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c ^ 2 * (‖Δ‖ + t) ≤ ‖Δ + t * vs‖ := by
  have e : Δ + t * vs = vs * (walkLambda m₁ m₂ - ((1 - t : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) := by
    rw [hlam]
    push_cast
    field_simp
    ring
  have h1 := hsym (1 - t) 1 (by linarith) (by linarith) zero_le_one le_rfl
  have h2 : c ≤ ‖vs‖ := hre.trans (Complex.re_le_norm vs)
  rw [e, norm_mul]
  have : c * (‖Δ‖ + t) ≤ ‖walkLambda m₁ m₂ - ((1 - t : ℝ) : ℂ) * ((1 : ℝ) : ℂ)‖ := by
    convert h1 using 2; ring
  calc c ^ 2 * (‖Δ‖ + t) = c * (c * (‖Δ‖ + t)) := by ring
    _ ≤ ‖vs‖ * ‖walkLambda m₁ m₂ - ((1 - t : ℝ) : ℂ) * ((1 : ℝ) : ℂ)‖ :=
        mul_le_mul h2 this (by positivity) (norm_nonneg _)

/-- `|κ_t| ≤ c⁻²`. -/
lemma kappa_le (hc : 0 < c) (hvs : vs ≠ 0) (hlam : walkLambda m₁ m₂ = 1 + Δ / vs) (hre : c ≤ vs.re)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 → c * (‖Δ‖ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpos : 0 < ‖Δ‖ + t) :
    ‖(t : ℂ) / (Δ + t * vs)‖ ≤ (c ^ 2)⁻¹ := by
  have h := kappa_den hc hvs hlam hre hsym ht0 ht1
  have hd : 0 < ‖Δ + t * vs‖ := lt_of_lt_of_le (by positivity) h
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0, div_le_iff₀ hd]
  calc t ≤ ‖Δ‖ + t := by linarith [norm_nonneg Δ]
    _ = (c ^ 2)⁻¹ * (c ^ 2 * (‖Δ‖ + t)) := by field_simp
    _ ≤ (c ^ 2)⁻¹ * ‖Δ + t * vs‖ := mul_le_mul_of_nonneg_left h (by positivity)

/-- `|κ_{τ'} - κ_τ| ≤ c⁻⁴ |Δ|/(|Δ| + τ')` (proof of Proposition 5.9). -/
lemma kappa_sub_le (hc : 0 < c) (hvs : vs ≠ 0) (hlam : walkLambda m₁ m₂ = 1 + Δ / vs) (hre : c ≤ vs.re)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 → c * (‖Δ‖ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖)
    {τ τ' : ℝ} (hτ' : 0 ≤ τ') (hττ' : τ' ≤ τ) (hτ1 : τ ≤ 1) (hpos : 0 < ‖Δ‖ + τ') :
    ‖(τ' : ℂ) / (Δ + τ' * vs) - (τ : ℂ) / (Δ + τ * vs)‖ ≤ (c ^ 4)⁻¹ * (‖Δ‖ / (‖Δ‖ + τ')) := by
  have h := kappa_den hc hvs hlam hre hsym (hτ'.trans hττ') hτ1
  have h' := kappa_den hc hvs hlam hre hsym hτ' (hττ'.trans hτ1)
  have hpos2 : 0 < ‖Δ‖ + τ := by linarith
  have hd : 0 < ‖Δ + τ * vs‖ := lt_of_lt_of_le (by positivity) h
  have hd' : 0 < ‖Δ + τ' * vs‖ := lt_of_lt_of_le (by positivity) h'
  have hne : Δ + τ * vs ≠ 0 := norm_pos_iff.1 hd
  have hne' : Δ + τ' * vs ≠ 0 := norm_pos_iff.1 hd'
  have e : (τ' : ℂ) / (Δ + τ' * vs) - (τ : ℂ) / (Δ + τ * vs) =
      ((τ' - τ : ℝ) : ℂ) * Δ / ((Δ + τ' * vs) * (Δ + τ * vs)) := by
    rw [div_sub_div _ _ hne' hne]
    push_cast
    ring
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith),
    div_le_iff₀ (mul_pos hd' hd)]
  have hprod : c ^ 2 * (‖Δ‖ + τ') * (c ^ 2 * (‖Δ‖ + τ)) ≤ ‖Δ + τ' * vs‖ * ‖Δ + τ * vs‖ :=
    mul_le_mul h' h (by positivity) (norm_nonneg _)
  have hττ : -(τ' - τ) ≤ ‖Δ‖ + τ := by linarith [norm_nonneg Δ]
  calc -(τ' - τ) * ‖Δ‖ ≤ (‖Δ‖ + τ) * ‖Δ‖ := mul_le_mul_of_nonneg_right hττ (norm_nonneg _)
    _ = (c ^ 4)⁻¹ * (‖Δ‖ / (‖Δ‖ + τ')) * (c ^ 2 * (‖Δ‖ + τ') * (c ^ 2 * (‖Δ‖ + τ))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

end Scalar

/-- A real `x ∈ [0, 1]` is at most its square root. -/
lemma le_sqrt_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ √x := by
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- `x/(x + y) ∈ [0, 1]`. -/
lemma div_add_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x / (x + y) ∧ x / (x + y) ≤ 1 := by
  refine ⟨div_nonneg hx (add_nonneg hx hy), div_le_one_of_le₀ (by linarith) (add_nonneg hx hy)⟩

lemma norm_one_le' : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← QD.Lib.dg_one]
  exact QD.Lib.norm_dg_le zero_le_one fun _ => by simp

section Transforms

variable {S : Matrix n n ℝ}

/-- The transform and its `𝒮`, near the identity. -/
lemma transform_near (hSn : ‖cplx S‖ ≤ 1) {κ : ℂ} {D : Matrix n n ℂ} {K R : ℝ} (hκ : ‖κ‖ ≤ K) (hD : ‖D‖ ≤ R)
    (hKR : K * R ≤ 1 / 2) :
    ‖(1 + κ • D) - 1‖ ≤ K * R ∧ IsUnit (1 + κ • D) ∧ ‖(1 + κ • D)‖ ≤ 2 ∧ ‖(1 + κ • D)⁻¹‖ ≤ 2 ∧
      ‖transformS S (1 + κ • D) - 1‖ ≤ K * R ∧ IsUnit (transformS S (1 + κ • D)) ∧
      ‖transformS S (1 + κ • D)‖ ≤ 2 ∧ ‖(transformS S (1 + κ • D))⁻¹‖ ≤ 2 ∧
      ‖(transformS S (1 + κ • D))ᵀ * (1 + κ • D) - 1‖ ≤ 3 * (K * R) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hκ
  have h1 : ‖(1 + κ • D) - 1‖ ≤ K * R := by
    rw [add_sub_cancel_left, norm_smul]
    exact mul_le_mul hκ hD (norm_nonneg _) hK
  have h2 : ‖transformS S (1 + κ • D) - 1‖ ≤ K * R := by
    rw [transformS, add_sub_cancel_left]
    exact (norm_mul_le _ _).trans ((mul_le_mul hSn h1 (norm_nonneg _) (by norm_num)).trans (by rw [one_mul]))
  obtain ⟨hu1, hi1⟩ := inv_two (h1.trans hKR)
  obtain ⟨hu2, hi2⟩ := inv_two (h2.trans hKR)
  have hn : ∀ P : Matrix n n ℂ, ‖P - 1‖ ≤ K * R → ‖P‖ ≤ 2 := fun P hP => by
    have : P = (P - 1) + 1 := by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_one_le' (n := n)]
  refine ⟨h1, hu1, hn _ h1, hi1, h2, hu2, hn _ h2, hi2, ?_⟩
  set T := 1 + κ • D
  set P := transformS S T
  have e : Pᵀ * T - 1 = Pᵀ * (T - 1) + (P - 1)ᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_transpose]
  have := (norm_mul_le Pᵀ (T - 1)).trans (mul_le_mul (le_of_eq (norm_transpose P)) h1 (norm_nonneg _)
    (norm_nonneg _))
  nlinarith [hn _ h2, norm_nonneg (T - 1)]

end Transforms

end QD.Continuation
