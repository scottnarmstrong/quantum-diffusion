module

public import QD.Proofs.PHomresp.APart
public import QD.Proofs.PHomresp.Psi

/-!
# Proposition 16.3: the residual of the cut-off solution

"Let `Ψ̃ = ūχ(·/r)`. … `(-div A∇ + ζρ)Ψ̃ - ρf` vanishes on `|y| < r` and decays like `(1 + |y|)^{-10}` beyond."

For the decaying solution `ū` of `-∑ A_{ij}∂ᵢ∂ⱼū + ζρū = ρf` and `Ψ = cutPsi r ū` with decay bound `P` up to order two:
the cutoff residual `g = LΨ + ζρΨ - ρf` vanishes for `‖y‖ < r` (`cutRes_eq_zero`), and `‖g(y)‖ ≤ (9a + ‖ζ‖|ρ|)P(1 + ‖y‖)^{-10}`
when `f` vanishes beyond `r` (`norm_cutRes_le`).
-/

@[expose] public section

namespace QD.PHomresp


lemma toE_coordVec (i : Fin 3) : Site.toE (coordVec i) = EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h
    simp [Site.toE, coordVec]
  · simp [Site.toE, coordVec, h, Pi.single_apply]

/-- The cutoff residual `LΨ + ζρΨ - ρf`. -/
noncomputable def cutRes (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (ζ : ℂ) (f Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  opL A Ψ y + ζ * (ρ : ℂ) * Ψ y - (ρ : ℂ) * f y

lemma dd_eq_of_eventuallyEq {F G : EuclideanSpace ℝ (Fin 3) → ℂ} {y : EuclideanSpace ℝ (Fin 3)} (h : F =ᶠ[nhds y] G) (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 3)) :
    dd F n v y = dd G n v y := by
  unfold dd
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]

/-- **The cutoff residual vanishes inside the ball of radius `r`.** -/
lemma cutRes_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ} {ζ : ℂ} {f u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ y, -(∑ i : Fin 3, ∑ j : Fin 3, ((A i j : ℝ) : ℂ) * secondPartial u i j y) + ζ * (ρ : ℂ) * u y = (ρ : ℂ) * f y)
    {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < r) : cutRes A ρ ζ f (cutPsi r u) y = 0 := by
  have hnear := cutPsi_eq_near hr u hy
  have hval : cutPsi r u y = u y := hnear.eq_of_nhds
  have hL : opL A (cutPsi r u) y = -(∑ i : Fin 3, ∑ j : Fin 3, ((A i j : ℝ) : ℂ) * secondPartial u i j y) := by
    unfold opL
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dd_eq_of_eventuallyEq hnear, secondPartial_eq_dd hu le_rfl, toE_coordVec, toE_coordVec]
  rw [cutRes, hL, hval, heq y, sub_self]

/-- **The cutoff residual decays.** -/
lemma norm_cutRes_le {A : Matrix (Fin 3) (Fin 3) ℝ} {a : ℝ} (ha : ∀ i j, |A i j| ≤ a) {ρ : ℝ} {ζ : ℂ} {f Ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {P r : ℝ} (hD : DecayBound 2 P Ψ) (hf : ∀ y : EuclideanSpace ℝ (Fin 3), r ≤ ‖y‖ → f y = 0) {y : EuclideanSpace ℝ (Fin 3)} (hy : r ≤ ‖y‖) :
    ‖cutRes A ρ ζ f Ψ y‖ ≤ (9 * a + ‖ζ‖ * |ρ|) * P * (1 + ‖y‖) ^ (-10 : ℤ) := by
  have hw : 0 ≤ P * (1 + ‖y‖) ^ (-10 : ℤ) := (norm_nonneg _).trans (hD 0 (by norm_num) y)
  have hdd : ∀ i j, ‖dd Ψ 2 (Fin.cons (Site.toE (coordVec i)) ![Site.toE (coordVec j)]) y‖ ≤
      P * (1 + ‖y‖) ^ (-10 : ℤ) := fun i j => by
    refine (norm_dd_le _ _ _ _).trans ?_
    simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_fin_one, toE_coordVec_norm, mul_one]
    exact hD 2 le_rfl y
  have hΨ : ‖Ψ y‖ ≤ P * (1 + ‖y‖) ^ (-10 : ℤ) := by
    have h := hD 0 (by norm_num) y
    rwa [norm_iteratedFDeriv_zero] at h
  have hL : ‖opL A Ψ y‖ ≤ 9 * a * (P * (1 + ‖y‖) ^ (-10 : ℤ)) := by
    unfold opL
    rw [norm_neg]
    calc ‖∑ i : Fin 3, ∑ j : Fin 3, ((A i j : ℝ) : ℂ) * dd Ψ 2 (Fin.cons (Site.toE (coordVec i)) ![Site.toE (coordVec j)]) y‖
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, a * (P * (1 + ‖y‖) ^ (-10 : ℤ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (ha i j) (hdd i j) (norm_nonneg _) ((abs_nonneg _).trans (ha i j))))
      _ = 9 * a * (P * (1 + ‖y‖) ^ (-10 : ℤ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [cutRes, hf y hy, mul_zero, sub_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hζ : ‖ζ‖ * |ρ| * ‖Ψ y‖ ≤ ‖ζ‖ * |ρ| * (P * (1 + ‖y‖) ^ (-10 : ℤ)) :=
    mul_le_mul_of_nonneg_left hΨ (by positivity)
  nlinarith [hL, hζ]

end QD.PHomresp
