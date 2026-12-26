module

public import QD.Proofs.PHomresp.Gradient
public import QD.Proofs.PHomresp.LatticeSum

/-!
# Proposition 16.3: the `A`-part of the residual

"Summing by parts gives `-r^{-1}∑ᵢ ∂*_{i'}(A_{i'i}Ψ̃_{r,i})`; Taylor's formula identifies it with `r^{-1}(-div A∇Ψ̃)_r` up to `P r^{-2}`
times the weight."

For the test field `p' = (∂v', w')` and `G_{i'} = ∑ᵢ A_{i'i}ψᵢ` vanishing at the sites with a neighbour outside `Λ`,
`∑_{x,i'} conj(p'_{i'}(x)) G_{i'}(x) = ∑_x conj(v'(x)) ∑_{i'} (G_{i'}(x - e_{i'}) - G_{i'}(x))` (`apart_sbp`), and the backward
differences of the sampled derivatives are `-r^{-1}` times the sampled second derivatives up to `2^{10}P wt/r²`
(`norm_psiD_back_le`), so the divergence is `r^{-1}(LΨ)(x/r)` up to `9·2^{10}‖A‖P wt/r²` (`norm_divG_le`), with
`LΨ = -∑ A_{ij}∂ᵢ∂ⱼΨ` (`opL`).
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {Λ : Finset Site}

lemma toE_neg (x : Site) : Site.toE (-x) = -Site.toE x := by
  ext i
  simp [Site.toE]

lemma site_norm_neg (x : Site) : Site.norm (-x) = Site.norm x := by
  rw [Site.norm, toE_neg, norm_neg]
  rfl

/-- `LΨ = -∑ᵢⱼ A_{ij}∂ᵢ∂ⱼΨ` with the sampled second derivatives. -/
noncomputable def opL (A : Matrix (Fin 3) (Fin 3) ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -∑ i, ∑ j, (A i j : ℂ) * dd Ψ 2 (Fin.cons (Site.toE (coordVec i)) ![Site.toE (coordVec j)]) y

/-- The backward difference of a sampled derivative. -/
lemma norm_psiD_back_le {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r) (x : Site)
    (i j : Fin 3) :
    ‖(psiD r Ψ j (x - coordVec i) - psiD r Ψ j x) +
        (r⁻¹ : ℂ) * dd Ψ 2 (Fin.cons (Site.toE (coordVec i)) ![Site.toE (coordVec j)]) (samplePt r x)‖ ≤
      2 ^ 10 * P * wt r x / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have h := norm_dd_sample_taylor_le hΨ hD hr0 (n := 1) (by norm_num) ![Site.toE (coordVec j)] x (-coordVec i)
    (by rw [site_norm_neg, site_norm_coordVec]; exact hr)
  rw [site_norm_neg, site_norm_coordVec, toE_neg, smul_neg, ← neg_smul, dd_cons_smul hΨ (by norm_num)] at h
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, toE_coordVec_norm, mul_one, ← sub_eq_add_neg] at h
  unfold psiD
  have e : (((-r⁻¹ : ℝ)) : ℂ) = -(r⁻¹ : ℂ) := by push_cast; ring
  rw [e] at h
  calc _ = ‖dd Ψ 1 ![Site.toE (coordVec j)] (samplePt r (x - coordVec i)) -
        dd Ψ 1 ![Site.toE (coordVec j)] (samplePt r x) -
        -(r⁻¹ : ℂ) * dd Ψ (1 + 1) (Fin.cons (Site.toE (coordVec i)) ![Site.toE (coordVec j)]) (samplePt r x)‖ := by
        congr 1
        ring
    _ ≤ 2 ^ 10 * P * wt r x * (1 / r) ^ 2 := h
    _ = 2 ^ 10 * P * wt r x / r ^ 2 := by ring

/-- `G_{i'} = ∑ᵢ A_{i'i}ψᵢ`. -/
noncomputable def gA (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (i' : Fin 3) (x : Site) : ℂ :=
  ∑ i, (A i' i : ℂ) * psiD r Ψ i x

/-- The divergence `∑_{i'} (G_{i'}(x - e_{i'}) - G_{i'}(x))`. -/
noncomputable def divG (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : Site) : ℂ :=
  ∑ i', (gA A r Ψ i' (x - coordVec i') - gA A r Ψ i' x)

/-- **The divergence is `r^{-1}LΨ` at the sample.** -/
theorem norm_divG_le {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (A : Matrix (Fin 3) (Fin 3) ℝ) {a : ℝ} (ha : ∀ i j, |A i j| ≤ a) (x : Site) :
    ‖divG A r Ψ x - (r⁻¹ : ℂ) * opL A Ψ (samplePt r x)‖ ≤ 9 * a * (2 ^ 10 * P * wt r x / r ^ 2) := by
  have e : divG A r Ψ x - (r⁻¹ : ℂ) * opL A Ψ (samplePt r x) = ∑ i', ∑ i, (A i' i : ℂ) *
      ((psiD r Ψ i (x - coordVec i') - psiD r Ψ i x) +
        (r⁻¹ : ℂ) * dd Ψ 2 (Fin.cons (Site.toE (coordVec i')) ![Site.toE (coordVec i)]) (samplePt r x)) := by
    simp only [divG, gA, opL, mul_add, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  have hb : ∀ i' i, ‖(A i' i : ℂ) * ((psiD r Ψ i (x - coordVec i') - psiD r Ψ i x) +
      (r⁻¹ : ℂ) * dd Ψ 2 (Fin.cons (Site.toE (coordVec i')) ![Site.toE (coordVec i)]) (samplePt r x))‖ ≤
      a * (2 ^ 10 * P * wt r x / r ^ 2) := fun i' i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (ha i' i) (norm_psiD_back_le hΨ hD hr x i' i) (norm_nonneg _) ((abs_nonneg _).trans (ha i' i))
  calc _ ≤ ∑ i' : Fin 3, ∑ i : Fin 3, a * (2 ^ 10 * P * wt r x / r ^ 2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => hb i' i))
    _ = 9 * a * (2 ^ 10 * P * wt r x / r ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Summation by parts of the `A`-part.** -/
theorem apart_sbp (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (v' w' : Λ → ℂ)
    (hvan : ∀ x i', gA A r Ψ i' x ≠ 0 → x ∈ Λ ∧ x + coordVec i' ∈ Λ) :
    ∑ x ∈ Λ, ∑ i', conj (pOf Λ v' w' x (some i')) * gA A r Ψ i' x =
      ∑ x : Λ, conj (v' x) * divG A r Ψ x.1 := by
  have hGfin : ∀ i', (Function.support (gA A r Ψ i')).Finite := fun i' =>
    support_finite_of (S := Λ) fun x hx => by
      by_contra h
      exact hx (hvan x i' h).1
  have hVfin : (Function.support (siteValue v')).Finite :=
    support_finite_of (S := Λ) fun x hx => by simp [siteValue, hx]
  have h1 : ∀ i', ∑ x ∈ Λ, conj (pOf Λ v' w' x (some i')) * gA A r Ψ i' x =
      ∑ᶠ x, conj (siteValue v' (x + coordVec i') - siteValue v' x) * gA A r Ψ i' x := fun i' => by
    rw [sum_eq_finsum Λ fun x hx => by
      by_cases hg : gA A r Ψ i' x = 0
      · rw [hg, mul_zero]
      · exact absurd (hvan x i' hg).1 hx]
    refine finsum_congr fun x => ?_
    by_cases hg : gA A r Ψ i' x = 0
    · rw [hg, mul_zero, mul_zero]
    · obtain ⟨hx, hx'⟩ := hvan x i' hg
      simp only [pOf, hx, hx', and_self, ↓reduceIte]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i' _ => h1 i']
  simp only [fun i' => finsum_sbp hVfin (hGfin i') (coordVec i')]
  rw [sum_subtype_eq_finsum]
  have hfin : ∀ i', (Function.support fun x => conj (siteValue v' x) *
      (gA A r Ψ i' (x - coordVec i') - gA A r Ψ i' x)).Finite := fun i' =>
    hVfin.subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  rw [← finsum_sum_comm Finset.univ (fun x i' => conj (siteValue v' x) *
      (gA A r Ψ i' (x - coordVec i') - gA A r Ψ i' x)) fun i' _ => hfin i']
  refine finsum_congr fun x => ?_
  by_cases hx : x ∈ Λ
  · simp only [siteValue, hx, dite_true, divG, Finset.mul_sum]
  · simp [siteValue, hx]

end QD.PHomresp
