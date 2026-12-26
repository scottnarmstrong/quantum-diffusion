module

public import QD.Proofs.Tails.Phase
public import QD.Proofs.Tails.Profile

/-!
# Proposition 20.1, Step 3: the deterministic part

The matrix elements of `Υ_q(t) = δ⁻¹ A₁^* 𝗆_q A₂` move little when the parameters `(E, δ, t, q)` move by `h`
(proof of Proposition 20.1): in `(E, δ, t)` the column operators are Lipschitz in operator norm; in `q` the
multiplier is close to the identity at distance `≤ r²` from the column site and the far part is a spatial tail.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace

namespace QD.Tails

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {A : Hil M →ₗ.[ℂ] Hil M}

/-- The change of `a⁻¹ ⟨A₁u, m A₂v⟩` with the operators and the scalar. -/
lemma inner_sub_le {u v : Hil M} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {A₁ A₂ B₁ B₂ m : Hil M →L[ℂ] Hil M} {K₀ : ℝ}
    (hA₁ : ‖A₁‖ ≤ K₀) (hA₂ : ‖A₂‖ ≤ K₀) (hB₁ : ‖B₁‖ ≤ K₀) (hm : ‖m‖ ≤ 1) (a b : ℝ) (hb : 0 ≤ b) :
    ‖(a : ℂ)⁻¹ * ⟪A₁ u, m (A₂ v)⟫_ℂ - (b : ℂ)⁻¹ * ⟪B₁ u, m (B₂ v)⟫_ℂ‖ ≤
      |a⁻¹ - b⁻¹| * K₀ ^ 2 + b⁻¹ * (‖A₁ - B₁‖ * K₀ + K₀ * ‖A₂ - B₂‖) := by
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans hA₁
  have hop : ∀ (T : Hil M →L[ℂ] Hil M) (x : Hil M), ‖x‖ = 1 → ‖T x‖ ≤ ‖T‖ := fun T x hx => by
    simpa [hx] using T.le_opNorm x
  have hmx : ∀ x : Hil M, ‖m x‖ ≤ ‖x‖ := fun x => by
    simpa using (m.le_opNorm x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg x))
  have hX : ‖⟪A₁ u, m (A₂ v)⟫_ℂ‖ ≤ K₀ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul ((hop _ _ hu).trans hA₁) ((hmx _).trans ((hop _ _ hv).trans hA₂)) (norm_nonneg _) hK₀
  have hXY : ‖⟪A₁ u, m (A₂ v)⟫_ℂ - ⟪B₁ u, m (B₂ v)⟫_ℂ‖ ≤ ‖A₁ - B₁‖ * K₀ + K₀ * ‖A₂ - B₂‖ := by
    have e : ⟪A₁ u, m (A₂ v)⟫_ℂ - ⟪B₁ u, m (B₂ v)⟫_ℂ =
        ⟪(A₁ - B₁) u, m (A₂ v)⟫_ℂ + ⟪B₁ u, m ((A₂ - B₂) v)⟫_ℂ := by
      rw [sub_apply, sub_apply, map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul (hop _ _ hu) ((hmx _).trans ((hop _ _ hv).trans hA₂)) (norm_nonneg _) (norm_nonneg _)
    · refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul ((hop _ _ hu).trans hB₁) ((hmx _).trans (hop _ _ hv)) (norm_nonneg _) hK₀
  have e : (a : ℂ)⁻¹ * ⟪A₁ u, m (A₂ v)⟫_ℂ - (b : ℂ)⁻¹ * ⟪B₁ u, m (B₂ v)⟫_ℂ =
      ((a⁻¹ - b⁻¹ : ℝ) : ℂ) * ⟪A₁ u, m (A₂ v)⟫_ℂ +
        ((b⁻¹ : ℝ) : ℂ) * (⟪A₁ u, m (A₂ v)⟫_ℂ - ⟪B₁ u, m (B₂ v)⟫_ℂ) := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hb)]
    exact mul_le_mul_of_nonneg_left hXY (inv_nonneg.2 hb)

/-- A vector of `ℝ³` with coordinates at most `h` has norm at most `2h`. -/
lemma norm_R3_le {q : R3} {h : ℝ} (hq : ∀ i, |q.ofLp i| ≤ h) : ‖q‖ ≤ 2 * h := by
  have hh : 0 ≤ h := (abs_nonneg _).trans (hq 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  have h0 := sq_le_sq' (abs_le.1 (hq 0)).1 (abs_le.1 (hq 0)).2
  have h1 := sq_le_sq' (abs_le.1 (hq 1)).1 (abs_le.1 (hq 1)).2
  have h2 := sq_le_sq' (abs_le.1 (hq 2)).1 (abs_le.1 (hq 2)).2
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- The column operators between two parameters at distance `h`, with widths at least `r⁻²`. -/
lemma norm_colOp_sub_mesh (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {Lb K₀ K₁ margin : ℝ}
    (hK₀ : ∀ θ, |χ θ| ≤ K₀) (hK₁ : ∀ θ, |iteratedDeriv 1 χ θ| ≤ K₁) (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb)
    (hK₁0 : 0 ≤ K₁) (hLb : 0 ≤ Lb) (hm : 0 ≤ margin) {r h E E' δ δ' t t' : ℝ} (hr : 0 < r)
    (hδ : (r ^ 2)⁻¹ ≤ δ) (hδ' : (r ^ 2)⁻¹ ≤ δ') (hadm' : IsAdmissibleCenter margin χ E' δ') (hE : |E - E'| ≤ h)
    (hδh : |δ - δ'| ≤ h) (ht : |t - t'| ≤ h) :
    ‖colOp Φ χ E δ r t - colOp Φ χ E' δ' r t'‖ ≤ (K₁ * (Lb + 1) + 2 * K₀) * r ^ 2 * h := by
  have hK₀0 : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ 0)
  refine (norm_colOp_sub_le hAlg hΦ hχ.continuous hK₀ (profile_lipschitz hχ hK₁) hsupp hK₁0 hLb hm
    (by positivity) hδ hδ' hadm').trans ?_
  rw [div_inv_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)]
  have h1 : Lb * |δ - δ'| + |E - E'| ≤ (Lb + 1) * h := by nlinarith
  have h2 : K₁ * (Lb * |δ - δ'| + |E - E'|) * r ^ 2 ≤ K₁ * ((Lb + 1) * h) * r ^ 2 := by gcongr
  have h3 : 2 * K₀ * (r ^ 2 * |t - t'|) ≤ 2 * K₀ * (r ^ 2 * h) := by gcongr
  nlinarith

/-- The matrix element of `Υ_q(t)` between two parameters `(E, δ, t)`, at the same `q`. -/
lemma entry_op_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) (χ₁ χ₂ : ℝ → ℝ) {K₀ Λ r h E E' δ δ' t t' : ℝ} (q : R3)
    (hA₁ : ‖colOp Φ χ₁ E δ r t‖ ≤ K₀) (hA₂ : ‖colOp Φ χ₂ E δ r t‖ ≤ K₀) (hB₁ : ‖colOp Φ χ₁ E' δ' r t'‖ ≤ K₀)
    (hd₁ : ‖colOp Φ χ₁ E δ r t - colOp Φ χ₁ E' δ' r t'‖ ≤ Λ)
    (hd₂ : ‖colOp Φ χ₂ E δ r t - colOp Φ χ₂ E' δ' r t'‖ ≤ Λ) (hr : 0 < r) (hδ : (r ^ 2)⁻¹ ≤ δ)
    (hδ' : (r ^ 2)⁻¹ ≤ δ') (hδh : |δ - δ'| ≤ h) (x₀ y₀ : Site) (o o' : Fin M) :
    ‖⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ E δ r q t (basisVec y₀ o')⟫_ℂ -
        ⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ E' δ' r q t' (basisVec y₀ o')⟫_ℂ‖ ≤
      r ^ 4 * h * K₀ ^ 2 + r ^ 2 * (2 * K₀ * Λ) := by
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans hA₁
  have hρ : 0 < (r ^ 2)⁻¹ := by positivity
  have hδ0 : 0 < δ := hρ.trans_le hδ
  have hδ'0 : 0 < δ' := hρ.trans_le hδ'
  rw [inner_upsilonOp hAlg hΦ, inner_upsilonOp hAlg hΦ]
  refine (inner_sub_le (norm_basisVec x₀ o) (norm_basisVec y₀ o') hA₁ hA₂ hB₁ (norm_phaseMultiplier_le q r)
    δ δ' hδ'0.le).trans ?_
  have hinv : |δ⁻¹ - δ'⁻¹| ≤ r ^ 4 * h := by
    rw [inv_sub_inv hδ0.ne' hδ'0.ne', abs_div, abs_of_pos (mul_pos hδ0 hδ'0), abs_sub_comm]
    rw [div_le_iff₀ (mul_pos hδ0 hδ'0)]
    have : (r ^ 2)⁻¹ * (r ^ 2)⁻¹ ≤ δ * δ' := mul_le_mul hδ hδ' hρ.le hδ0.le
    have e : r ^ 4 * ((r ^ 2)⁻¹ * (r ^ 2)⁻¹) = 1 := by field_simp
    have hh : 0 ≤ h := (abs_nonneg _).trans hδh
    calc |δ - δ'| ≤ h := hδh
      _ = r ^ 4 * h * ((r ^ 2)⁻¹ * (r ^ 2)⁻¹) := by rw [mul_right_comm, e, one_mul]
      _ ≤ r ^ 4 * h * (δ * δ') := by gcongr
  have hδ'inv : δ'⁻¹ ≤ r ^ 2 := by
    rw [inv_le_comm₀ hδ'0 (by positivity)]
    exact hδ'
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hd₁
  calc |δ⁻¹ - δ'⁻¹| * K₀ ^ 2 + δ'⁻¹ * (‖colOp Φ χ₁ E δ r t - colOp Φ χ₁ E' δ' r t'‖ * K₀ +
        K₀ * ‖colOp Φ χ₂ E δ r t - colOp Φ χ₂ E' δ' r t'‖)
      ≤ r ^ 4 * h * K₀ ^ 2 + r ^ 2 * (Λ * K₀ + K₀ * Λ) := by gcongr
    _ = r ^ 4 * h * K₀ ^ 2 + r ^ 2 * (2 * K₀ * Λ) := by ring

/-- The matrix element of `Υ_q(t)` between two values of `q`, through the spatial tail beyond `r²`. -/
lemma entry_q_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) (χ₁ χ₂ : ℝ → ℝ) {K₀ C₀ r h τ E δ t : ℝ} {q q' : R3}
    (hA₁ : ‖colOp Φ χ₁ E δ r t‖ ≤ K₀) (hA₂ : ‖colOp Φ χ₂ E δ r t‖ ≤ K₀) (hr : 1 ≤ r) (hδ : (r ^ 2)⁻¹ ≤ δ)
    (hq : ‖q - q'‖ ≤ 2 * h) (hh : 0 ≤ h) (hC₀ : 0 ≤ C₀) (x₀ y₀ : Site) (hy₀ : Site.norm y₀ ≤ C₀ * r)
    (htail : ∑' x, (if r ^ 2 < Site.norm (x - y₀) then hsNorm (siteBlock M (colOp Φ χ₂ E δ r t) x y₀) ^ 2 else 0) ≤ τ)
    (o o' : Fin M) :
    ‖⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ E δ r q t (basisVec y₀ o')⟫_ℂ -
        ⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ E δ r q' t (basisVec y₀ o')⟫_ℂ‖ ≤
      r ^ 2 * K₀ * (2 * h * (C₀ + 1) * r * K₀ + 2 * √τ) := by
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans hA₁
  have hr0 : 0 < r := by linarith
  have hρ : 0 < (r ^ 2)⁻¹ := by positivity
  have hδ0 : 0 < δ := hρ.trans_le hδ
  rw [inner_upsilonOp hAlg hΦ, inner_upsilonOp hAlg hΦ, ← mul_sub, ← inner_sub_right,
    ← sub_apply]
  classical
  set S : Set Site := {x | r ^ 2 < Site.norm (x - y₀)} with hS
  have hρx : ∀ x, x ∉ S → ‖q - q'‖ * ‖Site.toE x‖ / r ≤ 2 * h * (C₀ + 1) * r := by
    intro x hx
    have hx' : Site.norm (x - y₀) ≤ r ^ 2 := not_lt.1 hx
    have hxn : ‖Site.toE x‖ ≤ (C₀ + 1) * r ^ 2 := by
      have e : Site.toE x = Site.toE y₀ + Site.toE (x - y₀) := by
        ext i
        simp [Site.toE]
      rw [e]
      refine (norm_add_le _ _).trans ?_
      change Site.norm y₀ + Site.norm (x - y₀) ≤ _
      have h1 : r ≤ r ^ 2 := by nlinarith
      have h2 : C₀ * r ≤ C₀ * r ^ 2 := mul_le_mul_of_nonneg_left h1 hC₀
      nlinarith
    rw [div_le_iff₀ hr0]
    calc ‖q - q'‖ * ‖Site.toE x‖ ≤ 2 * h * ((C₀ + 1) * r ^ 2) :=
          mul_le_mul hq hxn (norm_nonneg _) (by positivity)
      _ = 2 * h * (C₀ + 1) * r * r := by ring
  have hmul := norm_phaseMultiplier_sub_apply_le q q' hr0 (colOp Φ χ₂ E δ r t) y₀ o' S (by positivity) hρx
  have hτ : √(∑' x, if x ∈ S then hsNorm (siteBlock M (colOp Φ χ₂ E δ r t) x y₀) ^ 2 else 0) ≤ √τ :=
    Real.sqrt_le_sqrt (le_of_eq_of_le (tsum_congr fun x => by
      by_cases hx : r ^ 2 < Site.norm (x - y₀) <;> simp [hS, hx]) htail)
  have hcol : ‖colOp Φ χ₂ E δ r t (basisVec y₀ o')‖ ≤ K₀ := by
    simpa [norm_basisVec] using (colOp Φ χ₂ E δ r t).le_opNorm (basisVec y₀ o') |>.trans
      (by rw [norm_basisVec, mul_one]; exact hA₂)
  have hcol₁ : ‖colOp Φ χ₁ E δ r t (basisVec x₀ o)‖ ≤ K₀ := by
    refine ((colOp Φ χ₁ E δ r t).le_opNorm (basisVec x₀ o)).trans ?_
    rw [norm_basisVec, mul_one]
    exact hA₁
  have hδinv : ‖((δ : ℂ))⁻¹‖ ≤ r ^ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, inv_le_comm₀ hδ0 (by positivity)]
    exact hδ
  rw [norm_mul, mul_assoc]
  refine mul_le_mul hδinv ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
  refine mul_le_mul hcol₁ (hmul.trans ?_) (norm_nonneg _) hK₀
  gcongr

/-- For a vanishing profile the matrix elements of `Υ_q(t)` vanish. -/
lemma entry_zero (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {χ₁ χ₂ : ℝ → ℝ} (hz : (∀ θ, χ₁ θ = 0) ∨ ∀ θ, χ₂ θ = 0) (E δ r : ℝ) (q : R3) (t : ℝ) (u v : Hil M) :
    ⟪u, upsilonOp Φ χ₁ χ₂ E δ r q t v⟫_ℂ = 0 := by
  have hc : ∀ χ : ℝ → ℝ, (∀ θ, χ θ = 0) → colOp Φ χ E δ r t = 0 := by
    intro χ h
    have e : filterFn χ E δ = 0 := by
      funext s
      simp [filterFn, h]
    rw [colOp, e, calc_zero hAlg hΦ, ContinuousLinearMap.comp_zero]
  rw [inner_upsilonOp hAlg hΦ]
  rcases hz with h | h
  · rw [hc χ₁ h]
    simp
  · rw [hc χ₂ h]
    simp

end QD.Tails
