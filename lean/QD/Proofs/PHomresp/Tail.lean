module

public import QD.Proofs.PHomresp.MassNum
public import QD.Proofs.PHomresp.CutRes

/-!
# Proposition 16.3: the cutoff residual in `ℓ²_{(r)}`

"`‖Ψ̃_r - ū_r‖_{(r)} + ‖((-div a_J∇ + ζρ_J)Ψ̃ - ρ_J f)_r‖_{(r)} ≤ P/r`. Indeed, the normalized square sum of `(1 + |x|/r)^{-10}`
outside radius `r^{5/4}` is bounded by `Cr^{-17/4}`."

Here the cutoff is at radius `r` (sites at distance `r²`), where `wt ≤ r^{-2}` (`wt_le_of_far`). A field bounded by `B wt` and
vanishing within distance `r²` has `(r√r)⁻¹(∑|ψ|²)^{1/2} ≤ 6B/r` (`tail_le`); the two fields of (16.35) are of this kind
(`cutRes_sample_le`, `cutPsi_sub_sample_le`). `norm_opL_le` bounds `L Ψ = -∑ A_{ij}∂_i∂_jΨ` by `9aP(1 + |y|)^{-10}`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {Λ : Finset Site}

lemma norm_samplePt {r : ℝ} (hr : 0 < r) (x : Site) : ‖samplePt r x‖ = Site.norm x / r := by
  rw [samplePt, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, Site.norm, inv_mul_eq_div]

lemma wt_le_of_far {r : ℝ} (hr : 1 ≤ r) {x : Site} (hx : r ^ 2 ≤ Site.norm x) : wt r x ≤ (r ^ 2)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have h1 : r ≤ 1 + Site.norm x / r := by
    have : r ≤ Site.norm x / r := by
      rw [le_div_iff₀ hr0]
      nlinarith
    linarith
  unfold wt
  rw [zpow_neg, zpow_ofNat]
  have hb : 1 ≤ 1 + Site.norm x / r := hr.trans h1
  refine inv_anti₀ (by positivity) ?_
  calc r ^ 2 ≤ (1 + Site.norm x / r) ^ 2 := pow_le_pow_left₀ hr0.le h1 2
    _ ≤ (1 + Site.norm x / r) ^ 10 := pow_le_pow_right₀ hb (by norm_num)

/-- **The tail bound.** -/
lemma tail_le {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (ψ : Λ → ℂ) (hψ : ∀ x : Λ, ‖ψ x‖ ≤ B * wt r x.1)
    (h0 : ∀ x : Λ, Site.norm x.1 < r ^ 2 → ψ x = 0) :
    (r * √r)⁻¹ * √(∑ x, ‖ψ x‖ ^ 2) ≤ 6 * B / r := by
  have hr0 : 0 < r := by linarith
  have h1 : √(∑ x, ‖ψ x‖ ^ 2) ≤ B / r * √((1 + 2 * r) ^ 3) := by
    refine le_mul_sqrt_of_sq_le (by positivity) ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ x, ‖ψ x‖ ^ 2 ≤ ∑ x : Λ, (B / r) ^ 2 * wt r x.1 := Finset.sum_le_sum fun x _ => by
          by_cases hx : Site.norm x.1 < r ^ 2
          · rw [h0 x hx, norm_zero]
            have := (wt_pos hr0 x.1).le
            rw [zero_pow two_ne_zero]
            positivity
          · push Not at hx
            have hw := wt_le_of_far hr hx
            have hw0 := (wt_pos hr0 x.1).le
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (hψ x) 2
            calc ‖ψ x‖ ^ 2 ≤ (B * wt r x.1) ^ 2 := h2
              _ = B ^ 2 * wt r x.1 * wt r x.1 := by ring
              _ ≤ B ^ 2 * (r ^ 2)⁻¹ * wt r x.1 := by gcongr
              _ = (B / r) ^ 2 * wt r x.1 := by rw [div_pow, div_eq_mul_inv]
      _ = (B / r) ^ 2 * ∑ x ∈ Λ, wt r x := by rw [← Finset.mul_sum, Finset.sum_coe_sort Λ (fun x => wt r x)]
      _ ≤ (B / r) ^ 2 * (1 + 2 * r) ^ 3 := mul_le_mul_of_nonneg_left (sum_wt_le hr0 _) (sq_nonneg _)
  have h6 := geom_le' hr
  have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr0.le (Real.sqrt_nonneg _))
  calc (r * √r)⁻¹ * √(∑ x, ‖ψ x‖ ^ 2) ≤ (r * √r)⁻¹ * (B / r * √((1 + 2 * r) ^ 3)) := mul_le_mul_of_nonneg_left h1 hi
    _ = B / r * ((r * √r)⁻¹ * √((1 + 2 * r) ^ 3)) := by ring
    _ ≤ B / r * 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 6 * B / r := by ring

lemma pair_tail_le {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (φ ψ : Λ → ℂ) (hψ : ∀ x : Λ, ‖ψ x‖ ≤ B * wt r x.1)
    (h0 : ∀ x : Λ, Site.norm x.1 < r ^ 2 → ψ x = 0) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj (φ x) * ψ x‖ ≤ scaledNorm r φ * (6 * B / r) :=
  (norm_scaled_pair_le (by linarith) φ ψ).trans
    (mul_le_mul_of_nonneg_left (tail_le hr hB ψ hψ h0) (scaledNorm_nonneg (by linarith) _))

lemma scaledNorm_tail_le {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (ψ : Λ → ℂ) (hψ : ∀ x : Λ, ‖ψ x‖ ≤ B * wt r x.1)
    (h0 : ∀ x : Λ, Site.norm x.1 < r ^ 2 → ψ x = 0) : scaledNorm r ψ ≤ 6 * B / r := by
  rw [scaledNorm_eq (by linarith)]
  exact tail_le hr hB ψ hψ h0

/-- `|LΨ| ≤ 9aP(1 + |y|)^{-10}`. -/
lemma norm_opL_le {A : Matrix (Fin 3) (Fin 3) ℝ} {a P : ℝ} (ha : ∀ i j, |A i j| ≤ a) {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hD : DecayBound 2 P Ψ) (y : EuclideanSpace ℝ (Fin 3)) : ‖opL A Ψ y‖ ≤ 9 * a * P * (1 + ‖y‖) ^ (-10 : ℤ) := by
  have hterm : ∀ i j, ‖((A i j : ℝ) : ℂ) * dd Ψ 2 (Fin.cons (Site.toE (coordVec i)) ![Site.toE (coordVec j)]) y‖ ≤
      a * (P * (1 + ‖y‖) ^ (-10 : ℤ)) := fun i j => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (ha i j) ?_ (norm_nonneg _) ((abs_nonneg _).trans (ha i j))
    refine (norm_dd_le _ _ _ _).trans ?_
    rw [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_fin_one, toE_coordVec_norm, toE_coordVec_norm,
      mul_one, mul_one]
    exact hD 2 le_rfl y
  unfold opL
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)).trans
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The sampled cutoff residual vanishes within distance `r²` and is bounded by `(9a + |ζ||ρ|)P wt`. -/
lemma cutRes_sample_le {A : Matrix (Fin 3) (Fin 3) ℝ} {a ρ P r : ℝ} {ζ : ℂ} {f u : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : ∀ i j, |A i j| ≤ a)
    (hr : 1 ≤ r) (hu : ContDiff ℝ 2 u)
    (heq : ∀ y, -(∑ i : Fin 3, ∑ j : Fin 3, ((A i j : ℝ) : ℂ) * secondPartial u i j y) + ζ * (ρ : ℂ) * u y = (ρ : ℂ) * f y)
    (hD : DecayBound 2 P (cutPsi r u)) (hf : ∀ y : EuclideanSpace ℝ (Fin 3), r ≤ ‖y‖ → f y = 0) (x : Site) :
    ‖cutRes A ρ ζ f (cutPsi r u) (samplePt r x)‖ ≤ (9 * a + ‖ζ‖ * |ρ|) * P * wt r x ∧
      (Site.norm x < r ^ 2 → cutRes A ρ ζ f (cutPsi r u) (samplePt r x) = 0) := by
  have hr0 : 0 < r := by linarith
  have hn := norm_samplePt hr0 x
  constructor
  · by_cases hx : ‖samplePt r x‖ < r
    · rw [cutRes_eq_zero hu heq hr0 hx, norm_zero]
      have hP := decay_P_nonneg hD
      have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha 0 0)
      have := (wt_pos hr0 x).le
      positivity
    · push Not at hx
      rw [← decay_samplePt hr0 x]
      exact norm_cutRes_le ha hD hf hx
  · intro hx
    refine cutRes_eq_zero hu heq hr0 ?_
    rw [hn, div_lt_iff₀ hr0]
    nlinarith

/-- `Ψ̃ - ū` at the samples vanishes within distance `r²` and is bounded by `P wt`. -/
lemma cutPsi_sub_sample_le {P r : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hr : 1 ≤ r) (hD : DecayBound 0 P u) (x : Site) :
    ‖cutPsi r u (samplePt r x) - u (samplePt r x)‖ ≤ P * wt r x ∧
      (Site.norm x < r ^ 2 → cutPsi r u (samplePt r x) - u (samplePt r x) = 0) := by
  have hr0 : 0 < r := by linarith
  constructor
  · refine (norm_cutPsi_sub_le u _).trans ?_
    have h := hD 0 le_rfl (samplePt r x)
    rwa [norm_iteratedFDeriv_zero, decay_samplePt hr0] at h
  · intro hx
    have hy : ‖samplePt r x‖ < r := by
      rw [norm_samplePt hr0, div_lt_iff₀ hr0]
      nlinarith
    rw [(cutPsi_eq_near hr0 u hy).eq_of_nhds, sub_self]

end QD.PHomresp
