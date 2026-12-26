module

public import QD.Proofs.Inputchange.RealPrep

/-!
# Proposition 12.3: the real parameter, the transfer bounds and `realDataDiff`

`real_step`: at an old real solution with relative error and cell root mean squares at most `μ ≤ μ₁`, the factors
`τX⁺(1 - S)`, `τ(1 - S)X⁺` have norm `≤ 1/4` (Lemma 5.13), `‖T - 1‖ ≤ μ/c₁`, and `realDataDiff ≤ K J^{215}‖V‖` (with
`M1TransfersumsClaim` for the zero sums).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The constant of `realDataDiff` at a real parameter. -/
noncomputable def realK (Cb a b : ℝ) : ℝ := Cb * 10 ^ 7 * 21000 * (vLow a b)⁻¹ ^ 2 + (vLow a b)⁻¹ + 16

lemma le_realK {Cb a b : ℝ} (hCb : 0 < Cb) (hv : 0 < vLow a b) : 16 ≤ realK Cb a b := by
  unfold realK
  have : 0 ≤ Cb * 10 ^ 7 * 21000 * (vLow a b)⁻¹ ^ 2 + (vLow a b)⁻¹ := by positivity
  linarith

/-- **The real parameter: transfer bounds, the old transform and `realDataDiff`.** -/
theorem real_step (hR : QD.M1Recover.Stmt) (hB : QD.M2Boxes.Stmt) (hA : QD.M2AnchorFactsClaim.Stmt)
    (hTS : QD.M1TransfersumsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) :
    ∃ μ₁ Cb : ℝ, 0 < μ₁ ∧ 0 < Cb ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ {M : ℕ}, 0 < M → ∀ {J : ℝ}, 8000 ≤ J → (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J) → J ≤ n →
      Real.exp (2 * ((J ^ 9)⁻¹ / 2) * M3.gridDiameter 𝒢) ≤ 2 → Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2 →
      ∀ {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, V.IsHermitian → IsRangeOne V → 27 * ‖V‖ * J ^ 100 ≤ 1 →
      ∀ {E μ : ℝ}, E ∈ Set.Icc a b → 0 ≤ μ → μ ≤ μ₁ → ∀ {g g' : Λ → ℂ},
      Strict H (walkMatrix c Λ) J E g → Moved H V (walkMatrix c Λ) J E g g' →
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))) →
      relError (walkMatrix c Λ) (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal μ →
      (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ) →
      (‖((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
          (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))‖ ≤ 1 / 4 ∧
        ‖((tauOf J : ℝ) : ℂ) • ((1 - cplx (walkMatrix c Λ)) *
          twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)‖ ≤ 1 / 4) ∧
      ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ μ / vLow a b ∧
      M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (tauOf J) (vStarPair (mscBoundary E) (conj (mscBoundary E)))
          (traceGap g' fun x => conj (g' x))
          (twoRes (shiftedResolvent (H + V) (walkMatrix c Λ) (timeOf J) (E : ℂ) g')
            (shiftedResolvent (H + V) (walkMatrix c Λ) (timeOf J) (E : ℂ) g')ᴴ)
          (traceGap g fun x => conj (g x))
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤
        ENNReal.ofReal (realK Cb a b * J ^ 215 * ‖V‖) := by
  obtain ⟨c₀, CR, hc₀, hCR, hrec⟩ := old_transfer hR hc0 hc
  obtain ⟨Cb, hCb, hrd⟩ := real_data hB hA hc0 hc
  set c₁ := vLow a b with hc₁def
  refine ⟨min (c₀ / (1 + c₁⁻¹)) ((16 * CR * (1 + c₁⁻¹))⁻¹), Cb, ?_, hCb, fun n Λ hΛ c hcs hdeg 𝒢 M hM J hJ hcard
    hnJ hgrid hκ2 H V hVh hVr hV E μ hE hμ hμ₁ g g' st mv hU hrel hrms => ?_⟩
  · have : 0 < c₁ := (vLow_facts ha hb ⟨le_rfl, hab⟩).1
    exact lt_min (by positivity) (by positivity)
  · have hJ0 : 0 < J := by linarith
    obtain ⟨hc₁, hcv, hv1, hE1, hE2⟩ := vLow_facts ha hb hE
    have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    have hτ0 := tauOf_pos hJ0
    have hτ16 : tauOf J ≤ 1 / 16 := by
      rw [tauOf_eq hJ0, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hμ1 : μ ≤ c₀ / (1 + c₁⁻¹) := hμ₁.trans (min_le_left _ _)
    have hμ2 : μ ≤ (16 * CR * (1 + c₁⁻¹))⁻¹ := hμ₁.trans (min_le_right _ _)
    have hp : 0 < 1 + c₁⁻¹ := by positivity
    have hsum : μ + μ / c₁ = μ * (1 + c₁⁻¹) := by rw [div_eq_mul_inv]; ring
    have hs1 : μ + μ / c₁ ≤ c₀ := by rw [hsum]; exact (le_div_iff₀ hp).1 hμ1
    have hs2 : CR * (μ + μ / c₁) ≤ 1 / 16 := by
      have k := mul_le_mul_of_nonneg_right hμ2 (show 0 ≤ 16 * CR * (1 + c₁⁻¹) by positivity)
      rw [inv_mul_cancel₀ (by positivity)] at k
      rw [hsum]
      linarith
    have hT1 : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ μ / c₁ := by
      rw [QD.Lib.RealTEq.realT_eq]
      exact realT_sub_one_le 𝒢 (by rw [one_sub_timeOf]; exact hτ0.ne') hμ hc₁ hcv hrms
    obtain ⟨k1, k2⟩ := hrec n Λ hΛ hn c hcs hdeg 𝒢 (by linarith) hE1 hE2 st.old hU hμ (by positivity) hrel hT1 hs1
    have k1' := k1.trans (show 2 * tauOf J + 2 * (CR * (μ + μ / c₁)) ≤ 1 / 4 by linarith)
    have k2' := k2.trans (show 2 * tauOf J + 2 * (CR * (μ + μ / c₁)) ≤ 1 / 4 by linarith)
    refine ⟨⟨k1', k2'⟩, hT1, ?_⟩
    set vs := vStarPair (mscBoundary E) (conj (mscBoundary E)) with hvsdef
    have hvsE : vs = ((vStarReal E : ℝ) : ℂ) := QD.Lib.VStarConj.vStarPair_conj (mscBoundary E)
    have hre : c₁ ≤ vs.re := by rw [hvsE, Complex.ofReal_re]; exact hcv
    have hvn : ‖vs‖ ≤ 1 := by
      rw [hvsE, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hv1
    have hCc1 : 1 ≤ c₁⁻¹ := (one_le_inv₀ hc₁).2 (hcv.trans hv1)
    have hCc : ‖(tauOf J : ℂ) / (0 + tauOf J * vs)‖ ≤ c₁⁻¹ := by
      rw [zero_add, div_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hτ0.ne'), norm_inv, hvsE, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact inv_anti₀ hc₁ hcv
    have hvs0 : vs ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hre
      linarith
    exact hrd n Λ hΛ c hcs hdeg 𝒢 hM hJ hcard hnJ hgrid hκ2 hVh hVr hV hCc1 hCc hvn hc₁ hre st mv ⟨k1', k2'⟩
      fun H' g₁ o₁ t₁ => real_zero_sums hTS hc0 hc hΛ hn hcs hdeg 𝒢 hJ0 hvs0 H' g₁ o₁ t₁

end QD.Inputchange
