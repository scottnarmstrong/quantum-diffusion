module

public import QD.Proofs.M8Tail.Step3
public import QD.Proofs.M8Tail.Positive

/-!
# Step 3 of Lemma 13.9: row sums of the two continuation inverses

"Each has maximum row sum bounded by `CR⁴(h̃(s')/h̃(s₁))²`, by summing the positive series with ratio `(s' - s₁)/(1 - s₁)` in the
norm weighted by `Im g_{s₁}` or `S Im g_{s₁}` for the right inverse."

For a nonnegative Ward pair `X(c + τ₁Sv) = v` (`c ≥ 0`, `S ≥ 0`) and `0 ≤ δ < τ₁`:
* `inv_rowSum_le`: a nonnegative `A` with `Av ≤ θv`, `θ < 1`, `d ≤ v ≤ V` has `∑ₓ |(1 - A)⁻¹_{yx}| ≤ (1 - θ)⁻¹V/d`;
* `left_inv_rowSum_le`: the left inverse `(1 - δXS)⁻¹`, weight `v`;
* `right_step_le`: `δSX(Sv) ≤ (δ/τ₁)Sv`; `right_inv_rowSum_le`: the right inverse `(1 - δSX)⁻¹`, weight `Sv`.
The factor `(1 - δ/τ₁)⁻¹ = τ₁/(τ₁ - δ)` is `(h̃(s')/h̃(s₁))²` for `τ₁ = 1 - s₁`, `δ = s' - s₁`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row sums of `(1 - A)⁻¹` for a nonnegative `A` with `Av ≤ θv`, `θ < 1`, `d ≤ v`, `Re v ≤ V`. -/
lemma inv_rowSum_le {A : Matrix ι ι ℂ} (hA : IsNonneg A) (hU : IsUnit (1 - A)) {v : ι → ℂ} (hv : ∀ x, 0 < v x)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hAv : A *ᵥ v ≤ (θ : ℂ) • v) {d V : ℝ} (hd : 0 < d)
    (hvd : ∀ x, (d : ℂ) ≤ v x) (hvV : ∀ x, (v x).re ≤ V) (y : ι) :
    ∑ x, ‖(1 - A)⁻¹ y x‖ ≤ (1 - θ)⁻¹ * V / d := by
  have hN := inv_one_sub_nonneg hA hU hv hθ hθ1 hAv
  have hNv := inv_one_sub_mulVec_le hA hU hv hθ hθ1 hAv y
  have hWv : (1 - A)⁻¹ *ᵥ v = (1 - A)⁻¹ *ᵥ v := rfl
  have hrow := rowSum_le hN hWv hd hvd y
  have e : ∑ x, ‖(1 - A)⁻¹ y x‖ = (∑ x, (1 - A)⁻¹ y x).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => norm_eq_re_of_nonneg (hN y x)
  have h2 := (Complex.le_def.1 hNv).1
  rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at h2
  have hθ' : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.2 (by linarith)
  rw [e]
  refine hrow.trans ?_
  rw [mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left (hvV y) hθ')) hd.le

/-- **The left inverse** `(1 - δXS)⁻¹` of a nonnegative Ward pair: row sums at most `(1 - δ/τ₁)⁻¹V/d` for `d ≤ v`,
`Re v ≤ V`. -/
lemma left_inv_rowSum_le {X : Matrix ι ι ℂ} (hX : IsNonneg X) {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y)
    {c v : ι → ℂ} (hc : 0 ≤ c) (hv : ∀ x, 0 < v x) {τ₁ δ : ℝ} (hδ : 0 ≤ δ) (hδτ : δ < τ₁)
    (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) {d V : ℝ} (hd : 0 < d) (hvd : ∀ x, (d : ℂ) ≤ v x)
    (hvV : ∀ x, (v x).re ≤ V) (y : ι) :
    ∑ x, ‖(1 - (δ : ℂ) • (X * cplx S))⁻¹ y x‖ ≤ (1 - δ / τ₁)⁻¹ * V / d := by
  have hτ : 0 < τ₁ := hδ.trans_lt hδτ
  obtain ⟨hP, hPv⟩ := step_bounds hX hS hc hτ hδ hW
  have hθ1 : δ / τ₁ < 1 := (div_lt_one hτ).2 hδτ
  exact inv_rowSum_le hP (isUnit_one_sub hP hv (div_nonneg hδ hτ.le) hθ1 hPv) hv (div_nonneg hδ hτ.le) hθ1 hPv hd
    hvd hvV y

omit [DecidableEq ι] in
/-- The right step `δSX` in the weight `Sv`: `δSX(Sv) ≤ (δ/τ₁)Sv` from the Ward identity. -/
lemma right_step_le {X : Matrix ι ι ℂ} (hX : IsNonneg X) {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y)
    {c v : ι → ℂ} (hc : 0 ≤ c) {τ₁ δ : ℝ} (hτ : 0 < τ₁) (hδ : 0 ≤ δ)
    (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) :
    IsNonneg ((δ : ℂ) • (cplx S * X)) ∧
      ((δ : ℂ) • (cplx S * X)) *ᵥ (cplx S *ᵥ v) ≤ ((δ / τ₁ : ℝ) : ℂ) • (cplx S *ᵥ v) := by
  obtain ⟨-, hPv⟩ := step_bounds hX hS hc hτ hδ hW
  have hδc : (0 : ℂ) ≤ (δ : ℂ) := Complex.zero_le_real.2 hδ
  refine ⟨fun x y => ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hδc (isNonneg_mul (cplx_nonneg hS) hX x y)
  · have e : ((δ : ℂ) • (cplx S * X)) *ᵥ (cplx S *ᵥ v) = cplx S *ᵥ (((δ : ℂ) • (X * cplx S)) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [e, ← Matrix.mulVec_smul]
    exact mulVec_mono (cplx_nonneg hS) hPv

/-- **The right inverse** `(1 - δSX)⁻¹`: row sums at most `(1 - δ/τ₁)⁻¹V/d` for `d ≤ Sv`, `Re Sv ≤ V`. -/
lemma right_inv_rowSum_le {X : Matrix ι ι ℂ} (hX : IsNonneg X) {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y)
    {c v : ι → ℂ} (hc : 0 ≤ c) {τ₁ δ : ℝ} (hδ : 0 ≤ δ) (hδτ : δ < τ₁)
    (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) {d V : ℝ} (hd : 0 < d)
    (hvd : ∀ x, (d : ℂ) ≤ (cplx S *ᵥ v) x) (hvV : ∀ x, (((cplx S *ᵥ v) x)).re ≤ V) (y : ι) :
    ∑ x, ‖(1 - (δ : ℂ) • (cplx S * X))⁻¹ y x‖ ≤ (1 - δ / τ₁)⁻¹ * V / d := by
  have hτ : 0 < τ₁ := hδ.trans_lt hδτ
  obtain ⟨hP, hPv⟩ := right_step_le hX hS hc hτ hδ hW
  have hθ1 : δ / τ₁ < 1 := (div_lt_one hτ).2 hδτ
  have hpos : ∀ x, 0 < (cplx S *ᵥ v) x := fun x => (Complex.zero_lt_real.2 hd).trans_le (hvd x)
  exact inv_rowSum_le hP (isUnit_one_sub hP hpos (div_nonneg hδ hτ.le) hθ1 hPv) hpos (div_nonneg hδ hτ.le) hθ1 hPv
    hd hvd hvV y

/-- **Step 3 at one row**: two nonnegative Ward pairs `X₁` (after the correction, weight `v₁`) and `X₀` (before it, weight
`v₀`) at the same `τ₁`, with `∑_w |(X₁ - X₀)_{zw}| ≤ D`: the far mass of `𝒴(X₁)` over `T` is at most that of `𝒴(X₀)` plus
`ϑV₁/d₁ · D · ϑV₀/d₀`, `ϑ = (1 - δ/τ₁)⁻¹` (`continuation_sub`, the two inverses, `wMass_le_of_sub`). -/
theorem step3_far_le {X₁ X₀ : Matrix ι ι ℂ} (hX₁ : IsNonneg X₁) (hX₀ : IsNonneg X₀) {S : Matrix ι ι ℝ}
    (hS : ∀ x y, 0 ≤ S x y) {c v₁ v₀ : ι → ℂ} (hc : 0 ≤ c) (hv₁ : ∀ x, 0 < v₁ x) (hv₀ : ∀ x, 0 < v₀ x)
    {τ₁ δ : ℝ} (hδ : 0 ≤ δ) (hδτ : δ < τ₁) (hW₁ : X₁ *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v₁)) = v₁)
    (hW₀ : X₀ *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v₀)) = v₀) {d₁ V₁ d₀ V₀ D : ℝ} (hd₁ : 0 < d₁)
    (hvd₁ : ∀ x, (d₁ : ℂ) ≤ v₁ x) (hvV₁ : ∀ x, (v₁ x).re ≤ V₁) (hd₀ : 0 < d₀)
    (hvd₀ : ∀ x, (d₀ : ℂ) ≤ (cplx S *ᵥ v₀) x) (hvV₀ : ∀ x, ((cplx S *ᵥ v₀) x).re ≤ V₀) (hD0 : 0 ≤ D)
    (hD : ∀ z, ∑ w, ‖(X₁ - X₀) z w‖ ≤ D) (y : ι) (T : Finset ι) :
    wMass (continuation S δ X₁) (fun _ => 1) y T ≤ wMass (continuation S δ X₀) (fun _ => 1) y T +
      (1 - δ / τ₁)⁻¹ * V₁ / d₁ * (D * ((1 - δ / τ₁)⁻¹ * V₀ / d₀)) := by
  have hτ : 0 < τ₁ := hδ.trans_lt hδτ
  have hθ0 : 0 ≤ δ / τ₁ := div_nonneg hδ hτ.le
  have hθ1 : δ / τ₁ < 1 := (div_lt_one hτ).2 hδτ
  obtain ⟨hP₁, hPv₁⟩ := step_bounds hX₁ hS hc hτ hδ hW₁
  obtain ⟨hP₀, hPv₀⟩ := step_bounds hX₀ hS hc hτ hδ hW₀
  obtain ⟨hQ₀, hQv₀⟩ := right_step_le hX₀ hS hc hτ hδ hW₀
  have hpos₀ : ∀ x, 0 < (cplx S *ᵥ v₀) x := fun x => (Complex.zero_lt_real.2 hd₀).trans_le (hvd₀ x)
  have hsub := continuation_sub S δ X₁ X₀ (isUnit_one_sub hP₁ hv₁ hθ0 hθ1 hPv₁)
    (isUnit_one_sub hP₀ hv₀ hθ0 hθ1 hPv₀) (isUnit_one_sub hQ₀ hpos₀ hθ0 hθ1 hQv₀)
  have hV₀0 : 0 ≤ (1 - δ / τ₁)⁻¹ * V₀ / d₀ :=
    (Finset.sum_nonneg fun x _ => norm_nonneg _).trans (right_inv_rowSum_le hX₀ hS hc hδ hδτ hW₀ hd₀ hvd₀ hvV₀ y)
  have htr := rowSum_triple_le (left_inv_rowSum_le hX₁ hS hc hv₁ hδ hδτ hW₁ hd₁ hvd₁ hvV₁) hD
    (right_inv_rowSum_le hX₀ hS hc hδ hδτ hW₀ hd₀ hvd₀ hvV₀) hD0 hV₀0 y
  refine wMass_le_of_sub _ _ y T ?_
  rw [hsub]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun x _ _ => norm_nonneg _).trans htr

end QD.M8Tail
