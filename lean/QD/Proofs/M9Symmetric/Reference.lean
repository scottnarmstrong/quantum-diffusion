module

public import QD.Statements.M1.M1Variational
public import QD.Proofs.M9Symmetric.Glue
public import QD.Proofs.M9Symmetric.Band
public import QD.Lib.RelNormForms
public import QD.Lib.DirichletForms

/-!
# The reference form `𝒰` and the bound `‖Y‖_𝒰 ≤ C` (Lemma 14.14, §14.10)

Real quadratic forms, the minimization formula for `𝒰` (Lemma 5.11), the bounds (14.19) of a minimizer, and
`|⟨g, Yg⟩| ≤ C ⟨g, 𝒰g⟩`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M9Symmetric

open Finset QD.Lib.AltSlopes

/-! ### Real quadratic forms -/

section Forms

variable {m : Type*} [Fintype m] [DecidableEq m] {Y U : Matrix m m ℝ} {C : ℝ}

omit [DecidableEq m] in
lemma smul_form (M : Matrix m m ℝ) (a b : ℝ) (g f : m → ℝ) :
    (a • g) ⬝ᵥ (M *ᵥ (b • f)) = a * b * (g ⬝ᵥ (M *ᵥ f)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq m] in
/-- Homogeneity: a bound at `⟨g, Ug⟩ = 1`, with some bound everywhere, holds in relative form. -/
lemma abs_form_le_mul (hU : ∀ g, 0 ≤ g ⬝ᵥ (U *ᵥ g)) {k : ℝ} (h0 : ∀ g, |g ⬝ᵥ (Y *ᵥ g)| ≤ C * (g ⬝ᵥ (U *ᵥ g)))
    (h1 : ∀ g, g ⬝ᵥ (U *ᵥ g) = 1 → |g ⬝ᵥ (Y *ᵥ g)| ≤ k) (g : m → ℝ) :
    |g ⬝ᵥ (Y *ᵥ g)| ≤ k * (g ⬝ᵥ (U *ᵥ g)) := by
  set s := g ⬝ᵥ (U *ᵥ g) with hs
  rcases (hU g).lt_or_eq with h | h
  swap
  · have h2 := h0 g
    change |g ⬝ᵥ (Y *ᵥ g)| ≤ C * s at h2
    have h3 : s = 0 := h.symm
    rw [h3, mul_zero] at h2 ⊢
    exact h2
  have hr : (√s)⁻¹ * (√s)⁻¹ = s⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt h.le]
  have h2 := h1 ((√s)⁻¹ • g) (by rw [smul_form, hr, ← hs, inv_mul_cancel₀ h.ne'])
  rw [smul_form, hr, abs_mul, abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h, mul_comm] at h2
  exact h2

omit [DecidableEq m] in
/-- Polarization. -/
lemma abs_bil_le (hY : Yᵀ = Y) (hUt : Uᵀ = U) (h : ∀ g, |g ⬝ᵥ (Y *ᵥ g)| ≤ C * (g ⬝ᵥ (U *ᵥ g))) (g f : m → ℝ) :
    |g ⬝ᵥ (Y *ᵥ f)| ≤ C / 2 * (g ⬝ᵥ (U *ᵥ g) + f ⬝ᵥ (U *ᵥ f)) := by
  have e : ∀ M : Matrix m m ℝ, Mᵀ = M →
      (g + f) ⬝ᵥ (M *ᵥ (g + f)) = g ⬝ᵥ (M *ᵥ g) + 2 * (g ⬝ᵥ (M *ᵥ f)) + f ⬝ᵥ (M *ᵥ f) ∧
      (g - f) ⬝ᵥ (M *ᵥ (g - f)) = g ⬝ᵥ (M *ᵥ g) - 2 * (g ⬝ᵥ (M *ᵥ f)) + f ⬝ᵥ (M *ᵥ f) := by
    intro M hM
    have h1 := Lib.Cplx.dot_symm hM f g
    constructor
    · rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1]
      ring
    · rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1]
      ring
  have h1 := abs_le.1 (h (g + f))
  have h2 := abs_le.1 (h (g - f))
  rw [(e Y hY).1, (e U hUt).1] at h1
  rw [(e Y hY).2, (e U hUt).2] at h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A real quadratic bound `|⟨g, Yg⟩| ≤ k ⟨g, Ug⟩` bounds the relative norm. -/
lemma relNorm_le_of_form (hY : Yᵀ = Y) (hUt : Uᵀ = U) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ g, |g ⬝ᵥ (Y *ᵥ g)| ≤ k * (g ⬝ᵥ (U *ᵥ g))) : relNorm (cplx U) (cplx Y) ≤ ENNReal.ofReal k := by
  have hpsd : ∀ M : Matrix m m ℝ, Mᵀ = M → (∀ g, 0 ≤ g ⬝ᵥ (M *ᵥ g)) → (cplx M).PosSemidef := by
    intro M hM h0
    refine Lib.Cplx.posSemidef_cplx (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun g => ?_)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM]
    · rw [star_trivial]
      exact h0 g
  have e : ((k : ℂ) • cplx U - cplx Y) = cplx (k • U - Y) := by rw [Lib.Cplx.cplx_sub, Lib.Cplx.cplx_smul]
  have e' : ((k : ℂ) • cplx U + cplx Y) = cplx (k • U + Y) := by rw [Lib.Cplx.cplx_add, Lib.Cplx.cplx_smul]
  refine Lib.RelNormForms.relNorm_le_of_norm_form_le hk (Lib.DirichletForms.norm_form_le_of_sandwich hk ?_ ?_)
  · rw [e]
    refine hpsd (k • U - Y) (by rw [Matrix.transpose_sub, Matrix.transpose_smul, hUt, hY]) fun g => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.1 (h g)).2]
  · rw [e']
    refine hpsd (k • U + Y) (by rw [Matrix.transpose_add, Matrix.transpose_smul, hUt, hY]) fun g => ?_
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.1 (h g)).1]

omit [DecidableEq m] in
/-- Discarding a part `w₀` of `f` with `⟨w₀, Uw₀⟩ ≤ ρ²`. -/
lemma abs_form_le_discard (hY : Yᵀ = Y) (hUt : Uᵀ = U) (hC : 0 ≤ C)
    (hquad : ∀ g, |g ⬝ᵥ (Y *ᵥ g)| ≤ C * (g ⬝ᵥ (U *ᵥ g))) {f f' w₀ : m → ℝ} (hff : f = f' + w₀)
    (hf : f ⬝ᵥ (U *ᵥ f) = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hw : w₀ ⬝ᵥ (U *ᵥ w₀) ≤ ρ ^ 2) :
    |f ⬝ᵥ (Y *ᵥ f)| ≤ |f' ⬝ᵥ (Y *ᵥ f')| + 3 * C * ρ := by
  have hbil : |w₀ ⬝ᵥ (Y *ᵥ f)| ≤ C * ρ := by
    have h3 := abs_bil_le hY hUt hquad ((√ρ)⁻¹ • w₀) (√ρ • f)
    have hs : √ρ ≠ 0 := (Real.sqrt_pos.2 hρ0).ne'
    have e1 : (√ρ)⁻¹ * (√ρ)⁻¹ = ρ⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hρ0.le]
    rw [smul_form, smul_form, smul_form, inv_mul_cancel₀ hs, one_mul, e1, Real.mul_self_sqrt hρ0.le, hf,
      mul_one] at h3
    have h4 : ρ⁻¹ * (w₀ ⬝ᵥ (U *ᵥ w₀)) ≤ ρ := by
      rw [inv_mul_le_iff₀ hρ0, ← sq]
      exact hw
    refine h3.trans ?_
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h4 (le_refl ρ)) (div_nonneg hC zero_le_two)
    refine h5.trans_eq ?_
    ring
  have h3 : |w₀ ⬝ᵥ (Y *ᵥ w₀)| ≤ C * ρ := by
    refine (hquad w₀).trans (mul_le_mul_of_nonneg_left (hw.trans ?_) hC)
    rw [sq]
    exact mul_le_of_le_one_left hρ0.le hρ1
  have h4 : f ⬝ᵥ (Y *ᵥ f) = f' ⬝ᵥ (Y *ᵥ f') + 2 * (w₀ ⬝ᵥ (Y *ᵥ f)) - w₀ ⬝ᵥ (Y *ᵥ w₀) := by
    have e1 : f' = f - w₀ := by
      rw [hff]
      abel
    have h5 := Lib.Cplx.dot_symm hY f w₀
    rw [e1, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h5]
    ring
  rw [h4]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h3).trans ?_)
  rw [abs_mul, abs_two]
  linarith

end Forms

/-! ### The reference form -/

variable {J : ℝ} {a₀ : Fin 3 → ℤ} {n : ℕ} {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))}

lemma edgeForm_nonneg {Λ : Finset (Fin 3 → ℤ)} {c : Cond} (hc0 : ∀ x j, 0 ≤ c x j) (w : Λ → ℝ) : 0 ≤ edgeForm c w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hc0 _ _) (sq_nonneg _)

/-- `𝒰` as a real matrix, with its minimization formula. -/
lemma ref_form (hvar : QD.M1Variational.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs12 : cstar ≤ 1 / 12)
    {Λ : Finset (Fin 3 → ℤ)} (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hJ0 : 0 < J) {τ : ℝ} (hτ : τ = (J ^ 2)⁻¹) {Pm : Matrix Λ Λ ℝ}
    (hPt : Pmᵀ = Pm) (hPlow : (Pm - (1 / 2 : ℝ) • 1).PosSemidef) :
    ∃ U : Matrix Λ Λ ℝ, generalMinForm (walkMatrix c Λ) τ (cplx Pm) = cplx U ∧ Uᵀ = U ∧
      (∀ g w : Λ → ℝ, g ⬝ᵥ (U *ᵥ g) ≤ (g - w) ⬝ᵥ (Pm *ᵥ (g - w)) + J ^ 2 * edgeForm c w) ∧
      ∀ g : Λ → ℝ, g ⬝ᵥ (U *ᵥ g) =
        (g - generalMinimizer (walkMatrix c Λ) τ Pm g) ⬝ᵥ (Pm *ᵥ (g - generalMinimizer (walkMatrix c Λ) τ Pm g)) +
          J ^ 2 * edgeForm c (generalMinimizer (walkMatrix c Λ) τ Pm g) := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix Λ Λ ℝ, S = walkMatrix c Λ := ⟨_, rfl⟩
  rw [← hS]
  have hτ0 : 0 < τ := by
    rw [hτ]
    positivity
  have hSt : Sᵀ = S := by
    rw [hS]
    ext x y
    exact Lib.Walk.walkMatrix_symm y x
  have hPd : Pm.PosDef := by
    have h1 : ((1 / 2 : ℝ) • (1 : Matrix Λ Λ ℝ)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    have := Matrix.PosDef.posSemidef_add hPlow h1
    rwa [sub_add_cancel] at this
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix Λ Λ ℝ, U = Pm - τ • (Pm * (1 - S + τ • Pm)⁻¹ * Pm) := ⟨_, rfl⟩
  have hUc : generalMinForm S τ (cplx Pm) = cplx U := by
    rw [generalMinForm, hUdef, Lib.Cplx.cplx_sub, Lib.Cplx.cplx_smul, Lib.Cplx.cplx_mul, Lib.Cplx.cplx_mul,
      ← Lib.Cplx.cplx_inv, Lib.Cplx.cplx_add, Lib.Cplx.cplx_sub, Lib.Cplx.cplx_one, Lib.Cplx.cplx_smul]
  have hUt : Uᵀ = U := by
    have hB : (1 - S + τ • Pm)ᵀ = 1 - S + τ • Pm := by
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hSt, hPt]
    rw [hUdef, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, hB, hPt, Matrix.mul_assoc]
  have hmin := ((hvar cstar hcs hcs12 Λ hbox c hc hdeg τ hτ0).1 Pm hPd).2
  simp only [← hS] at hmin
  have hobj : ∀ g w : Λ → ℝ, generalMinObjective S τ Pm g w =
      (g - w) ⬝ᵥ (Pm *ᵥ (g - w)) + J ^ 2 * edgeForm c w := fun g w => by
    have h : w ⬝ᵥ ((1 - S) *ᵥ w) = edgeForm c w := by
      rw [hS]
      exact walk_form_eq c w
    rw [generalMinObjective, hτ, inv_inv, h]
  have hUeq : ∀ g : Λ → ℝ, g ⬝ᵥ (U *ᵥ g) = generalMinObjective S τ Pm g (generalMinimizer S τ Pm g) := by
    intro g
    have h := (hmin g).2.2
    rw [hUc, Lib.Cplx.cplx_form] at h
    exact (Complex.ofReal_injective h).symm
  refine ⟨U, hUc, hUt, fun g w => ?_, fun g => ?_⟩
  · rw [← hobj]
    exact (hUeq g).le.trans ((hmin g).1 w)
  · rw [← hobj]
    exact hUeq g

/-- The bounds of a minimizer `w`, `w' = g - w`, for `⟨g, 𝒰g⟩ ≤ 1`. -/
lemma minimizer_bounds {cstar : ℝ} (hcs : 0 < cstar) {Λ : Finset (Fin 3 → ℤ)} {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hJ0 : 0 < J) {Pm : Matrix Λ Λ ℝ} (hPlow : (Pm - (1 / 2 : ℝ) • 1).PosSemidef)
    {g w : Λ → ℝ} (h : (g - w) ⬝ᵥ (Pm *ᵥ (g - w)) + J ^ 2 * edgeForm c w ≤ 1) :
    ∑ x, (g - w) x ^ 2 ≤ 2 ∧ J ^ 2 * edgeForm c w ≤ 1 ∧ gradSq w ≤ 4 / cstar / J ^ 2 ∧
      gradSq w ≤ 1 / cstar / J ^ 2 := by
  have h1 : (1 / 2) * ∑ x, (g - w) x ^ 2 ≤ (g - w) ⬝ᵥ (Pm *ᵥ (g - w)) := by
    have := hPlow.dotProduct_mulVec_nonneg (g - w)
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] at this
    have e : (g - w) ⬝ᵥ (g - w) = ∑ x, (g - w) x ^ 2 := sum_congr rfl fun x _ => (sq _).symm
    linarith
  have h2 : 0 ≤ ∑ x, (g - w) x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have h3 := mul_nonneg (sq_nonneg J) (edgeForm_nonneg hc0 w)
  have h4 : J ^ 2 * edgeForm c w ≤ 1 := by linarith
  have h5 : cstar * gradSq w ≤ edgeForm c w := (walk_form_ge hcs hc hdeg w).trans_eq (walk_form_eq c w)
  have h6 : gradSq w ≤ 1 / cstar / J ^ 2 := by
    rw [div_div, le_div_iff₀ (mul_pos hcs (pow_pos hJ0 2))]
    have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg J)
    linarith
  refine ⟨by linarith, h4, h6.trans ?_, h6⟩
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hcs.le) (sq_nonneg _)

/-! ### (14.19) -/

/-- The residuals of `g` around the box means of `v`, and the mean differences of `v`. -/
lemma base_means (hP : IsAuxSidePartitions J a₀ n P) (hJ1 : 1 ≤ J) {G : ℝ} {g v : cube a₀ n → ℝ}
    (h2 : ∑ x, (g - v) x ^ 2 ≤ 2) (hg : gradSq v ≤ G / J ^ 2) :
    (∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) g (smean (productBox I) v))‖ ^ 2 ≤ 96 * G + 4) ∧
      ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        J ^ 3 * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v) ^ 2 ≤
          500000 * G * (1 + (onorm k : ℝ)) ^ 4 := by
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ1
  have hg' : J ^ 2 * gradSq v ≤ G := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hJ0 2)).1 hg
  constructor
  swap
  · intro k
    refine (sum_mean_le hP hJ1 v k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  have h1 : ∀ I : Fin 3 → Finset ℤ,
      ‖WithLp.toLp 2 (cellResidual (productBox I) g (smean (productBox I) v))‖ ^ 2 ≤
        2 * ‖WithLp.toLp 2 (cellResidual (productBox I) v (smean (productBox I) v))‖ ^ 2 +
          2 * ‖WithLp.toLp 2 (restr (Λ := cube a₀ n) (productBox I) (g - v))‖ ^ 2 := by
    intro I
    have e1 : cellResidual (productBox I) g (smean (productBox I) v) =
        cellResidual (productBox I) v (smean (productBox I) v) + restr (productBox I) (g - v) := by
      funext x
      unfold cellResidual restr
      simp only [Pi.add_apply, Pi.sub_apply]
      split_ifs <;> ring
    rw [e1, WithLp.toLp_add]
    have h3 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (WithLp.toLp 2 (cellResidual (productBox I) v (smean (productBox I) v)))
        (WithLp.toLp 2 (restr (productBox I) (g - v)))) 2
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (cellResidual (productBox I) v (smean (productBox I) v))‖ -
      ‖WithLp.toLp 2 (restr (productBox I) (g - v))‖)]
  refine (sum_le_sum fun I _ => h1 I).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_norm_sq_restr]
  have h3 := sum_res_le hP v
  have h4 : (2 * J + 2) ^ 2 ≤ 16 * J ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * J + 2) (by linarith : 2 * J + 2 ≤ 4 * J) 2
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (gradSq_nonneg v)
  linarith

end QD.M9Symmetric
