module

public import QD.Proofs.M9Mixed.Symbol
public import QD.Defs.M1.Transforms
public import QD.Lib.CellAverage
public import QD.Lib.GridTerm

/-!
# The distance from the walk (Lemma 14.23)

`𝒞 - Φ^Δ` is the sum of the centred error, the real error `𝒞⁰ - ℰ`, the symbol comparison and `α diag(T^t 𝟙 - 𝟙)`;
each is bounded in the form `ℰ_{τ,|Δ|}`.
-/

public section

open scoped Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Mixed

open QD.Lib QD.Lib.RelNormForms

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The cell mean of a site function is bounded by its cell root mean square. -/
lemma norm_cellAverage_mulVec_le (𝒢 : Finpartition Λ) (w : Λ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ Q ∈ 𝒢.parts, boxMean Q (fun z => ‖w z‖ ^ 2) ≤ r ^ 2) (x : Λ) : ‖(cellAverage 𝒢 *ᵥ w) x‖ ≤ r := by
  have hmean : ∑ y, realAverage 𝒢 x y * ‖w y‖ ^ 2 = boxMean (𝒢.part x.1) (fun z => ‖w z‖ ^ 2) := by
    rw [boxMean, Finset.sum_filter, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : 𝒢.part x.1 = 𝒢.part y.1 ↔ y.1 ∈ 𝒢.part x.1 := by
      rw [eq_comm]
      exact GridTerm.part_eq_iff_mem_part 𝒢 x y
    unfold realAverage
    by_cases hy : y.1 ∈ 𝒢.part x.1
    · rw [ite_eq_left (e.2 hy), ite_eq_left hy]
    · rw [ite_eq_right (mt e.1 hy), ite_eq_right hy, zero_mul, mul_zero]
  have h1 : ‖(cellAverage 𝒢 *ᵥ w) x‖ ≤ ∑ y, realAverage 𝒢 x y * ‖w y‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [cellAverage_eq_cplx]
    change ‖((realAverage 𝒢 x y : ℝ) : ℂ) * w y‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (realAverage_nonneg 𝒢 x y)]
  refine h1.trans ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y => √(realAverage 𝒢 x y))
    (fun y => √(realAverage 𝒢 x y) * ‖w y‖)
  have e1 : ∑ y, √(realAverage 𝒢 x y) * (√(realAverage 𝒢 x y) * ‖w y‖) = ∑ y, realAverage 𝒢 x y * ‖w y‖ :=
    Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (realAverage_nonneg 𝒢 x y)]
  have e2 : ∑ y, √(realAverage 𝒢 x y) ^ 2 = 1 := by
    rw [← realAverage_row_sum 𝒢 x]
    exact Finset.sum_congr rfl fun y _ => Real.sq_sqrt (realAverage_nonneg 𝒢 x y)
  have e3 : ∑ y, (√(realAverage 𝒢 x y) * ‖w y‖) ^ 2 = ∑ y, realAverage 𝒢 x y * ‖w y‖ ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (realAverage_nonneg 𝒢 x y)]
  rw [e1, e2, e3, Real.sqrt_one, one_mul, hmean] at hcs
  exact hcs.trans ((Real.sqrt_le_left hr).2 (h _ (𝒢.part_mem.2 x.2)))

/-- **The transform.** `‖T - 1‖ ≤ r/c` and `‖α (T^t 𝟙 - 𝟙)‖ ≤ ‖α‖ (τ/‖Δ + τ v_*‖) r`. -/
lemma transform_bounds (𝒢 : Finpartition Λ) {τ c r : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hr : 0 ≤ r) {Δ vs : ℂ}
    (hΔ : 0 ≤ Δ.re) (hvs : c ≤ vs.re) {v : Λ → ℂ}
    (h : ∀ Q ∈ 𝒢.parts, boxMean Q (fun z => ‖v z - vs‖ ^ 2) ≤ r ^ 2) :
    let T := transformT (cellAverage 𝒢) τ Δ vs v
    ‖T - 1‖ ≤ r / c ∧ τ * c ≤ ‖Δ + τ * vs‖ ∧
      ∀ x, ‖(Tᵀ *ᵥ fun _ => (1 : ℂ)) x - 1‖ ≤ τ / ‖Δ + τ * vs‖ * r := by
  intro T
  have hden : τ * c ≤ ‖Δ + τ * vs‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left hvs hτ.le
    linarith
  have hden0 : 0 < ‖Δ + τ * vs‖ := lt_of_lt_of_le (mul_pos hτ hc) hden
  have hk : ‖(τ : ℂ) / (Δ + τ * vs)‖ = τ / ‖Δ + τ * vs‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hT : T - 1 = ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (fun x => v x - vs) * cellAverage 𝒢) := by
    simp only [T, transformT, add_sub_cancel_left]
  refine ⟨?_, hden, fun x => ?_⟩
  · have hg := GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 (fun x => v x - vs) hr h
    rw [hT, norm_smul, hk, div_eq_mul_inv r, mul_comm r]
    refine mul_le_mul ?_ hg (norm_nonneg _) (inv_nonneg.2 hc.le)
    rw [div_le_iff₀ hden0, inv_mul_eq_div, le_div_iff₀ hc]
    exact hden
  · have e : (Tᵀ *ᵥ fun _ => (1 : ℂ)) x - 1 =
        (τ : ℂ) / (Δ + τ * vs) * (cellAverage 𝒢 *ᵥ fun y => v y - vs) x := by
      have e1 : Tᵀ = 1 + ((τ : ℂ) / (Δ + τ * vs)) • (cellAverage 𝒢 * Matrix.diagonal fun x => v x - vs) := by
        simp only [T, transformT, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
          Matrix.transpose_mul, Matrix.diagonal_transpose, cellAverage_transpose]
      have e2 : (Matrix.diagonal fun x => v x - vs) *ᵥ (fun _ => (1 : ℂ)) = fun y => v y - vs := by
        ext y
        rw [Matrix.mulVec_diagonal, mul_one]
      rw [e1, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, e2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [e, norm_mul, hk]
    exact mul_le_mul_of_nonneg_left (norm_cellAverage_mulVec_le 𝒢 _ hr h x) (div_nonneg hτ.le (norm_nonneg _))

/-- **The assembly of the four terms** (proof of Lemma 14.23). -/
lemma relNorm_transfer_sub_mixed_le {S : Matrix Λ Λ ℝ} (hL : (1 - cplx S).PosSemidef) (𝒢 : Finpartition Λ)
    {τ c r k₁ k₂ : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hr : 0 ≤ r) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) {Δ vs : ℂ}
    (hΔ : 0 ≤ Δ.re) (hΔ0 : 0 < ‖Δ‖) (hΔτ : ‖Δ‖ ≤ τ) (hvs : c ≤ vs.re) (hδ : ‖Δ / vs‖ ≤ τ / 4) {v : Λ → ℂ}
    (hcell : ∀ Q ∈ 𝒢.parts, boxMean Q (fun z => ‖v z - vs‖ ^ 2) ≤ r ^ 2) (F C₀ : Matrix Λ Λ ℂ)
    (h1 : relNorm (energyForm S τ 0)
      (comparisonC (transformT (cellAverage 𝒢) τ Δ vs v) F -
        alphaTau τ Δ vs • Matrix.diagonal ((transformT (cellAverage 𝒢) τ Δ vs v)ᵀ *ᵥ fun _ => 1) - C₀) ≤
      ENNReal.ofReal k₁)
    (h2 : ∀ f w : Λ → ℂ, ‖star f ⬝ᵥ ((C₀ - energyForm S τ 0) *ᵥ w)‖ ≤
      k₂ * formLen (energyForm S τ 0) f * formLen (energyForm S τ 0) w) :
    ‖transformT (cellAverage 𝒢) τ Δ vs v - 1‖ ≤ r / c ∧
      relNorm (energyForm S τ ‖Δ‖)
        (comparisonC (transformT (cellAverage 𝒢) τ Δ vs v) F - mixedEnergy S τ Δ vs) ≤
      ENNReal.ofReal (k₁ + k₂ + 4 * ‖Δ / vs‖ / τ + 2 * r / c ^ 2) := by
  obtain ⟨hTn, hden, hT1⟩ := transform_bounds 𝒢 hτ hc hr hΔ hvs hcell
  refine ⟨hTn, ?_⟩
  set T := transformT (cellAverage 𝒢) τ Δ vs v with hT
  set α := alphaTau τ Δ vs with hα
  have hden0 : 0 < ‖Δ + τ * vs‖ := lt_of_lt_of_le (mul_pos hτ hc) hden
  have hvs0 : vs ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hvs
    linarith
  have hαδ : α = Δ / vs / (Δ / vs + τ) := by
    have e : Δ / vs + τ = (Δ + τ * vs) / vs := by
      rw [add_div, mul_div_cancel_right₀ _ hvs0]
    rw [e, div_div_div_cancel_right₀ hvs0]
    rfl
  -- the diagonal term
  set d : Λ → ℂ := fun x => α * ((Tᵀ *ᵥ fun _ => (1 : ℂ)) x - 1) with hd
  set M₀ : ℝ := ‖α‖ * (τ / ‖Δ + τ * vs‖ * r) with hM₀
  have hM0 : 0 ≤ M₀ := mul_nonneg (norm_nonneg _) (mul_nonneg (div_nonneg hτ.le (norm_nonneg _)) hr)
  have h4 : relNorm (energyForm S τ ‖Δ‖) (Matrix.diagonal d) ≤ ENNReal.ofReal (2 * r / c ^ 2) := by
    have hrr : 0 < ‖Δ‖ / (‖Δ‖ + τ) := div_pos hΔ0 (by linarith)
    refine (relNorm_diagonal_le (M := M₀) hM0 hrr (fun x => ?_)
      (energyForm_lower hL hΔ0 hτ.le)).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [hd, norm_mul]
      exact mul_le_mul_of_nonneg_left (hT1 x) (norm_nonneg _)
    have hαn : ‖α‖ = ‖Δ‖ / ‖Δ + τ * vs‖ := by rw [hα, alphaTau, norm_div]
    have e : M₀ / (‖Δ‖ / (‖Δ‖ + τ)) = (τ / ‖Δ + τ * vs‖) * ((‖Δ‖ + τ) / ‖Δ + τ * vs‖) * r := by
      rw [hM₀, hαn]
      field_simp
    have ha : τ / ‖Δ + τ * vs‖ ≤ 1 / c := by
      rw [div_le_div_iff₀ hden0 hc, one_mul]
      exact hden
    have hb : (‖Δ‖ + τ) / ‖Δ + τ * vs‖ ≤ 2 / c := by
      rw [div_le_div_iff₀ hden0 hc]
      have := mul_le_mul_of_nonneg_right hΔτ hc.le
      linarith
    rw [e]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul ha hb (div_nonneg (by positivity) (norm_nonneg _))
      (by positivity)) hr).trans_eq ?_
    field_simp
  refine relNorm_le_of_norm_form_le (by positivity) fun f w => ?_
  obtain ⟨hlen, -⟩ := symbol_bounds hL hτ (norm_nonneg Δ) hδ f w
  obtain ⟨hlen', -⟩ := symbol_bounds hL hτ (norm_nonneg Δ) hδ w f
  obtain ⟨-, h3⟩ := symbol_bounds hL hτ (norm_nonneg Δ) hδ f w
  change formLen (energyForm S τ 0) f ≤ formLen (energyForm S τ ‖Δ‖) f at hlen
  change formLen (energyForm S τ 0) w ≤ formLen (energyForm S τ ‖Δ‖) w at hlen'
  change ‖star f ⬝ᵥ ((mixedEnergy S τ Δ vs - (Δ / vs / (Δ / vs + τ)) • 1 - energyForm S τ 0) *ᵥ w)‖ ≤
    4 * ‖Δ / vs‖ / τ * formLen (energyForm S τ 0) f * formLen (energyForm S τ 0) w at h3
  rw [← hαδ] at h3
  have hmono : ∀ k : ℝ, 0 ≤ k → k * formLen (energyForm S τ 0) f * formLen (energyForm S τ 0) w ≤
      k * formLen (energyForm S τ ‖Δ‖) f * formLen (energyForm S τ ‖Δ‖) w := fun k hk =>
    mul_le_mul (mul_le_mul_of_nonneg_left hlen hk) hlen' (formLen_nonneg _ _)
      (mul_nonneg hk (formLen_nonneg _ _))
  have b1 := (norm_form_le_of_relNorm_le hk₁ h1 f w).trans (hmono k₁ hk₁)
  have b2 := (h2 f w).trans (hmono k₂ hk₂)
  have b3 := h3.trans (hmono _ (div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hτ.le))
  have b4 := norm_form_le_of_relNorm_le (by positivity) h4 f w
  have hsplit : comparisonC T F - mixedEnergy S τ Δ vs =
      (comparisonC T F - α • Matrix.diagonal (Tᵀ *ᵥ fun _ => 1) - C₀) + (C₀ - energyForm S τ 0) -
        (mixedEnergy S τ Δ vs - α • 1 - energyForm S τ 0) + Matrix.diagonal d := by
    have e : Matrix.diagonal d = α • Matrix.diagonal (Tᵀ *ᵥ fun _ => 1) - α • (1 : Matrix Λ Λ ℂ) := by
      rw [Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      congr 1
      ext x
      simp only [hd, Pi.smul_apply, smul_eq_mul, mul_sub, mul_one]
    rw [e]
    abel
  rw [hsplit]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
  simp only [Matrix.sub_mulVec, dotProduct_sub] at b1 b2 b3
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) _).trans ?_)
  exact (add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans_eq (by ring)

end QD.M9Mixed
