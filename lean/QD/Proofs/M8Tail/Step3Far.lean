module

public import QD.Proofs.M8Tail.Step2Tail
public import QD.Proofs.M8Tail.Step2At
public import QD.Proofs.M8Tail.Step2Path

/-!
# Step 3 of Lemma 13.9: the data before the first correction

"Apply (13.25) with `m = 1` to the data before the correction. [...] This bounds the far part of the first term directly,
and also the far part of `𝒫` after allowing one lattice step. The same shell sum as in Step 2 bounds the remaining part."

`step3_far_at`: for a nonnegative Ward pair `X` (weight `w ∈ [R⁻², R²]`) whose row `y` has entries `≤ c` beyond `r` and
Euclidean norm `≤ E₂`, the far mass of `X̄ = 𝒴_δ(X) = X + 𝒫X̄` (`𝒫 = δXS`) at radius `ρ ≥ 2(r + 1)` is at most
* `|Λ|c` (the far part of `X`);
* `R⁴/(τ₁ - δ + η) · δ|Λ|c` (the far part of `𝒫` at radius `r + 1`, one step of `S`, times the row sums of `X̄`);
* `C_s h²·δE₂·12√((5ρ)³)(2h/ρ)^{200}` (the inner part of `𝒫` against the shells, `‖𝒫_y‖₂ ≤ δ‖X_y‖₂`).
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The far mass of a row with entries `≤ c` beyond `r` is at most `|Λ|c`. -/
lemma wMass_far_le_card (X : Matrix Λ Λ ℂ) (y : Λ) {r : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hfar : ∀ x : Λ, r < supDist x.1 y.1 → ‖X y x‖ ≤ c) :
    wMass X (fun _ => 1) y (farSet y.1 r) ≤ Fintype.card Λ * c := by
  calc wMass X (fun _ => 1) y (farSet y.1 r) ≤ ∑ _x ∈ (farSet y.1 r : Finset Λ), c :=
        Finset.sum_le_sum fun x hx => by
          rw [mul_one]
          exact (Complex.re_le_norm _).trans (hfar x (mem_farSet.1 hx))
    _ = (farSet y.1 r : Finset Λ).card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card Λ * c := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hc0

/-- One step of a stochastic `S` (range one) from a row with entries `≤ c` beyond `r`: the far mass of `δXS` at `r + 1` is
at most `δ|Λ|c`. -/
lemma far_step_card_le {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {S : Matrix Λ Λ ℝ} (hS : ∀ u x, 0 ≤ S u x)
    (hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1) (hSrow : ∀ x, ∑ y, S x y = 1) {δ : ℝ} (hδ : 0 ≤ δ) (y : Λ)
    {r : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hfar : ∀ x : Λ, r < supDist x.1 y.1 → ‖X y x‖ ≤ c) :
    wMass ((δ : ℂ) • (X * cplx S)) (fun _ => 1) y (farSet y.1 (r + 1)) ≤ δ * (Fintype.card Λ * c) := by
  have h := far_step_le hX hS hSloc (w := fun _ => 1) (fun _ => zero_le_one) hδ r y
  have e : ∀ u, (S *ᵥ fun _ => (1 : ℝ)) u = 1 := fun u => by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact hSrow u
  simp only [e, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ)
  have := wMass_far_le_card X y hc0 hfar
  simpa [wMass] using this

/-- The row `y` of `δXS` is `δ X_y S`. -/
lemma row_smul_mul (X : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℂ) (δ : ℝ) (y : Λ) :
    ((δ : ℂ) • (X * S)) y = (δ : ℂ) • (X y ᵥ* S) := by
  funext x
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- **Step 3 for the data before the correction** at one row `y` ((13.25) with `m = 1`). -/
theorem step3_far_at {lo hi : Fin 3 → ℤ} (hΛ : Λ = box lo hi) {S : Matrix Λ Λ ℝ}
    (hS : ∀ u x, 0 ≤ S u x) (hSloc : ∀ u x : Λ, S u x ≠ 0 → supDist u.1 x.1 ≤ 1) (hSrow : ∀ x, ∑ y, S x y = 1)
    (hSn : ‖cplx S‖ ≤ 1) {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {η τ₁ δ R : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hδτ : δ < τ₁) (hR : 1 ≤ R) {w : Λ → ℝ} (hlo : ∀ x, (R ^ 2)⁻¹ ≤ w x) (hhi : ∀ x, w x ≤ R ^ 2)
    (hW : X *ᵥ ((fun _ => (η : ℂ)) + ((τ₁ : ℝ) : ℂ) • (cplx S *ᵥ fun x => (w x : ℂ))) = fun x => (w x : ℂ))
    (y : Λ) {r ρ Nm : ℕ} {c E₂ : ℝ} (hc0 : 0 ≤ c) (hfar : ∀ x : Λ, r < supDist x.1 y.1 → ‖X y x‖ ≤ c)
    (hE : nv (X y) ≤ E₂) (hρ : 1 ≤ ρ) (ha : 2 * (r + 1) ≤ ρ) (hNm : ∀ x : Λ, supDist x.1 y.1 ≤ Nm) {Cs h : ℝ}
    (hCs : 0 ≤ Cs) (hh : 0 < h)
    (hsep : ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ → ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      ‖Matrix.diagonal (indicator Λ') * continuation S δ X * Matrix.diagonal (indicator Λ'')‖ ≤
        Cs * h ^ 2 * (1 + d / h) ^ (-200 : ℤ)) :
    wMass (continuation S δ X) (fun _ => 1) y (farSet y.1 ρ) ≤
      Fintype.card Λ * c + R ^ 4 / (τ₁ - δ + η) * (δ * (Fintype.card Λ * c)) +
        Cs * h ^ 2 * (δ * E₂) * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hRinv : 0 < (R ^ 2)⁻¹ := inv_pos.2 (by positivity)
  set v : Λ → ℂ := fun x => (w x : ℂ) with hv
  have hvpos : ∀ x, 0 < v x := fun x => Complex.zero_lt_real.2 (hRinv.trans_le (hlo x))
  have hc : (0 : Λ → ℂ) ≤ fun _ => (η : ℂ) := fun _ => Complex.zero_le_real.2 hη.le
  have hτ : 0 < τ₁ := hδ.trans_lt hδτ
  obtain ⟨hU, -, -, hXb, hWb⟩ := continuation_pos hX hS hc hvpos hδ hδτ hW
  have hK₂ := wMass_univ_le_ward hXb hS hSrow hη.le (by linarith) (by linarith) hR hlo hhi hWb
  obtain ⟨hP, -⟩ := step_bounds hX hS hc hτ hδ hW
  -- `X̄ = X + 𝒫X̄`
  have e := wMass_continuation_split S δ X hU 1 (fun _ => 1) y (farSet y.1 ρ)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one] at e
  -- the far part of `X`
  have h1 : wMass X (fun _ => 1) y (farSet y.1 ρ) ≤ Fintype.card Λ * c :=
    (wMass_mono hX (fun _ => zero_le_one) y (fun x hx => mem_farSet.2 (lt_of_le_of_lt (by omega)
      (mem_farSet.1 hx)))).trans (wMass_far_le_card X y hc0 hfar)
  -- the far part of `𝒫` and the inner part
  have h2 := far_split hP hK₂ hXb y (r + 1) (farSet y.1 ρ)
  have h3 := far_step_card_le hX hS hSloc hSrow hδ y hc0 hfar
  have h4 := inner_shell_le hΛ hXb hCs hh hsep (ξ := fun z => (((δ : ℂ) • (X * cplx S)) y z).re)
    (fun z => re_nonneg_of hP y z) y hρ ha hNm
  have h5 := sqrt_sum_re_sq_le (((δ : ℂ) • (X * cplx S)) y)
    (Finset.univ.filter fun z : Λ => supDist z.1 y.1 ≤ r + 1)
  have h6 : nv (((δ : ℂ) • (X * cplx S)) y) ≤ δ * E₂ := by
    rw [row_smul_mul, nv_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left ((nv_vecMul_le _ _).trans
      ((mul_le_mul_of_nonneg_right hSn (nv_nonneg _)).trans_eq (one_mul _) |>.trans hE)) hδ
  have hS0 : 0 ≤ 12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200) := by positivity
  have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h5.trans h6)
    (by positivity : 0 ≤ Cs * h ^ 2)) hS0
  have hK0 : 0 ≤ R ^ 4 / (τ₁ - δ + η) := div_nonneg (by positivity) (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h3 hK0
  rw [e]
  linarith

end QD.M8Tail
