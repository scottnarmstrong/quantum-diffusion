module

public import QD.Proofs.M8Distances.LeftGood
public import QD.Proofs.M8Distances.CDelta
public import QD.Lib.MomentKernel
public import QD.Lib.ContinuationInverses

/-!
# Lemma 13.8: the bounded factors at a reached time

"... since `τh² ≤ 1`, the coefficient of the trace in `T_τ` of (5.25) is bounded and the distance bounds
`‖T_τ - Id‖` by `Cμ`."

At an upper parameter `z` in the bulk (`|Re z| ≤ A < 2`, `0 < Im z ≤ 1`) with `Δ = Im z`, `v_* = Im m(z) ≥ √((4 - A²)/64)`
(`msc_facts`), a distance from the walk `≤ μ` gives (`factor_bounds`):
* the coefficient `|τ/(Δ + τv_*)| ≤ 1/v_*` and `|α_τ| = Δ/(Δ + τv_*) ≤ 1`;
* `‖T_τ‖ ≤ 1 + μ/v_*` (the trace term of the distance is `‖diag(v - v_*)𝒬‖ ≤ μ`);
* `‖1 - τXS‖ ≤ 2 + μ` (`τ‖K_s‖ ≤ τh² ≤ 1` by `walkKernel_norm_le`, and `τ‖X - K_s‖ ≤ μ` from the second term).
These are the factors `b, a, κ, α₀` of `norm_circDeriv_le`; none is a power of `ℓ_in`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The first two terms of `distOpp` are bounded by the distance. -/
lemma distOpp_terms_le {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ} {v v' : Λ → ℂ} {X X' : Matrix Λ Λ ℂ}
    {μ : ℝ} (hμ : 0 ≤ μ) (hd : distOpp S 𝒬 τ Δ vs v X v' X' ≤ ENNReal.ofReal μ) :
    ‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ ≤ μ ∧ (τ + ‖Δ‖) * ‖X - X'‖ ≤ μ := by
  rw [distOpp] at hd
  constructor
  · refine (ENNReal.ofReal_le_ofReal_iff hμ).1 (le_trans ?_ hd)
    exact le_add_right (le_add_right le_rfl)
  · refine (ENNReal.ofReal_le_ofReal_iff hμ).1 (le_trans ?_ hd)
    exact le_add_right (le_add_left le_rfl)

/-- **The bounded factors at a reached time.** -/
theorem factor_bounds {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒬 : Matrix Λ Λ ℂ) {A : ℝ}
    (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1) {t μ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hμ : 0 ≤ μ) {g : Λ → ℂ} {X : Matrix Λ Λ ℂ}
    (hd : distFromWalk (walkMatrix c Λ) 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) X ≤
      ENNReal.ofReal μ) :
    let τ := 1 - t
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let v := (scStieltjes z).im
    √((4 - A ^ 2) / 64) ≤ v ∧ ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ 1 / v ∧ ‖alphaTau τ Δ vs‖ ≤ 1 ∧
      ‖transformT 𝒬 τ Δ vs (traceGap g fun x => conj (g x))‖ ≤ 1 + μ / v ∧
      ‖1 - (τ : ℂ) • (X * cplx (walkMatrix c Λ))‖ ≤ 2 + μ := by
  intro τ Δ vs v
  have hτ : 0 ≤ τ := by simp only [τ]; linarith
  have hv0 : √((4 - A ^ 2) / 64) ≤ v := by
    have h := (QD.Lib.ContinuationInverses.msc_facts hA hre him.le him1 (m := scStieltjes z)
      (by simp only [him, ↓reduceIte, Complex.eta])).2.2
    exact h
  have hv : 0 < v := im_scStieltjes_pos_of_re him (hre.trans_lt hA)
  have eΔ : Δ = ((z.im : ℝ) : ℂ) := specGap_conj_eq z
  have evs : vs = ((v : ℝ) : ℂ) := vStar_conj_eq z
  have hκ : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ 1 / v := by
    rw [eΔ, evs]
    exact norm_coeff_le hτ him.le hv
  have hα : ‖alphaTau τ Δ vs‖ ≤ 1 := by
    rw [alphaTau, eΔ, evs]
    have e : ((z.im : ℝ) : ℂ) / ((z.im : ℝ) + τ * (v : ℂ)) = ((z.im / (z.im + τ * v) : ℝ) : ℂ) := by push_cast; ring
    have hden : 0 < z.im + τ * v := by positivity
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one hden]
    nlinarith
  obtain ⟨hd1, hd2⟩ := distOpp_terms_le hμ hd
  refine ⟨hv0, hκ, hα, ?_, ?_⟩
  · rw [transformT]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rcases isEmpty_or_nonempty Λ with h | h
      · rw [Subsingleton.elim (1 : Matrix Λ Λ ℂ) 0, norm_zero]; norm_num
      · rw [norm_one]
    rw [norm_smul]
    have h2 : ‖(τ : ℂ) / (Δ + τ * vs)‖ * ‖Matrix.diagonal (fun x => traceGap g (fun x => conj (g x)) x - vs) * 𝒬‖ ≤
        1 / v * μ := mul_le_mul hκ hd1 (norm_nonneg _) (by positivity)
    have : 1 / v * μ = μ / v := by ring
    linarith
  · have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg
    have hpos : 0 < 1 - t + z.im := by linarith
    have hK := (QD.Lib.Moment.walkKernel_norm_le (Λ := Λ) hre hA him.le him1 hc hdeg ht0 hpos).2
    rw [QD.Lib.Moment.mval_eq] at hK
    simp only [him, ↓reduceIte, Complex.eta] at hK
    rw [QD.Lib.Moment.heightLength_sq hpos, ← QD.Lib.Semicircle.scStieltjes_conj] at hK
    set K := walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes (conj z))
    have hτK : τ * ‖K‖ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hK hτ
      refine h.trans ?_
      rw [← div_eq_mul_inv, div_le_one hpos]
      simp only [τ]; linarith
    have hΔn : ‖Δ‖ = z.im := by rw [eΔ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos him]
    have hτX : τ * ‖X - K‖ ≤ μ := by
      refine le_trans ?_ hd2
      rw [hΔn]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hX : τ * ‖X‖ ≤ 1 + μ := by
      have := norm_le_norm_add_norm_sub' X K
      nlinarith [norm_nonneg (X - K)]
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rcases isEmpty_or_nonempty Λ with h | h
      · rw [Subsingleton.elim (1 : Matrix Λ Λ ℂ) 0, norm_zero]; norm_num
      · rw [norm_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
    have h2 : τ * ‖X * cplx (walkMatrix c Λ)‖ ≤ 1 + μ := by
      refine le_trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hτ) ?_
      have := mul_le_mul_of_nonneg_left hS (mul_nonneg hτ (norm_nonneg X))
      nlinarith [norm_nonneg X]
    linarith

end QD.M8Distances
