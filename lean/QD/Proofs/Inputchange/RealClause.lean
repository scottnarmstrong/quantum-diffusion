module

public import QD.Proofs.Inputchange.RealStep
public import QD.Proofs.Inputchange.RelBoth
public import QD.Proofs.Inputchange.RealCont

/-!
# Proposition 12.3: the real parameter, the clauses

`real_clause`: with `ρ = K J^{215}‖V‖` (`real_step`) and `L J^{215}‖V‖ ≤ J^{-100}`: the new transform and transfer factor are
invertible (`‖T' - 1‖ ≤ μ/c₁ + ρ ≤ 1/4`, `tsmall_of_near`), the relative errors differ by at most `4C_Fρ ≤ J^{-100}`
(`rel_both`), `realDataDiff ≤ ρ ≤ J^{-100}`, and the continuations are defined and differ by `C_Tρ` (`cont_bound`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The real clauses of the statement after `Changes`.** -/
theorem real_clause (hR : QD.M1Recover.Stmt) (hTwo : QD.M1Two.Stmt) (hB : QD.M2Boxes.Stmt)
    (hA : QD.M2AnchorFactsClaim.Stmt) (hTS : QD.M1TransfersumsClaim.Stmt) (hF : QD.FormsCompareClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ μ₂ C L : ℝ, 0 < μ₂ ∧ 0 < C ∧ 0 < L ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
      ∀ {M : ℕ}, 0 < M → ∀ {J : ℝ}, 8000 ≤ J → (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J) → J ≤ n →
      Real.exp (2 * ((J ^ 9)⁻¹ / 2) * M3.gridDiameter 𝒢) ≤ 2 → Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2 →
      ∀ {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, V.IsHermitian → IsRangeOne V → 27 * ‖V‖ * J ^ 100 ≤ 1 →
      L * J ^ 215 * ‖V‖ ≤ J ^ (-100 : ℝ) →
      ∀ {E μ : ℝ}, E ∈ Set.Icc a b → 0 ≤ μ → μ ≤ μ₂ → ∀ {g g' : Λ → ℂ},
      Strict H (walkMatrix c Λ) J E g → Moved H V (walkMatrix c Λ) J E g g' →
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))) →
      relError (walkMatrix c Λ) (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal μ →
      (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ) →
      let S := walkMatrix c Λ
      let 𝒬 := cellAverage 𝒢
      let τ := tauOf J
      let m := mscBoundary E
      let X := twoRes (shiftedResolvent H S (timeOf J) E g) (shiftedResolvent H S (timeOf J) E g)ᴴ
      let X' := twoRes (shiftedResolvent (H + V) S (timeOf J) E g') (shiftedResolvent (H + V) S (timeOf J) E g')ᴴ
      IsUnit (realT 𝒬 (timeOf J) E g') ∧ IsUnit (1 + (τ : ℂ) • (X' * (1 - cplx S))) ∧
        relError S τ (realT 𝒬 (timeOf J) E g') X' ≤ relError S τ (realT 𝒬 (timeOf J) E g) X +
          ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
        relError S τ (realT 𝒬 (timeOf J) E g) X ≤ relError S τ (realT 𝒬 (timeOf J) E g') X' +
          ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
        M7.realDataDiff S 𝒬 τ (vStarPair m (conj m)) (traceGap g' fun x => conj (g' x)) X'
          (traceGap g fun x => conj (g x)) X ≤ ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
        ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
          IsUnit (1 - ((τ - τ' : ℝ) : ℂ) • (X * cplx S)) ∧ IsUnit (1 - ((τ - τ' : ℝ) : ℂ) • (X' * cplx S)) ∧
          IsUnit (1 + (τ' : ℂ) • (continuation S (τ - τ') X * (1 - cplx S))) ∧
          IsUnit (1 + (τ' : ℂ) • (continuation S (τ - τ') X' * (1 - cplx S))) ∧
          matOpNorm (transfer S τ' (continuation S (τ - τ') X') - transfer S τ' (continuation S (τ - τ') X)) ≤
            C * J ^ (-100 : ℝ) := by
  obtain ⟨μ₁, Cb, hμ₁, hCb, hst⟩ := real_step hR hB hA hTS hc0 hc ha hab hb
  obtain ⟨CF, hCF, hrb⟩ := rel_both hF hc0 hc
  obtain ⟨c₀, CT, hc₀, hCT, hcont⟩ := cont_bound hTwo hc0 hc
  have hv := (vLow_facts ha hb ⟨le_rfl, hab⟩).1
  set c₁ := vLow a b with hc₁def
  set K := realK Cb a b with hKdef
  have hK : 16 ≤ K := le_realK hCb hv
  set Q := 8 + 4 * CF + 2 * (3 * CF + 1) / c₀ with hQ
  have hQ2 : 0 ≤ 2 * (3 * CF + 1) / c₀ := by positivity
  refine ⟨min μ₁ (min (c₁ / 8) (min 1 (c₀ / (2 * (1 + c₁⁻¹))))), CT, K * Q, ?_, hCT, by positivity,
    fun n Λ hΛ c hcs hdeg 𝒢 M hM J hJ hcard hnJ hgrid hκ2 H V hVh hVr hV hL E μ hE hμ hμ₂ g g' st mv hU hrel hrms => ?_⟩
  · exact lt_min hμ₁ (lt_min (by positivity) (lt_min one_pos (by positivity)))
  intro S 𝒬 τ m X X'
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨-, -, hv1, hE1, hE2⟩ := vLow_facts ha hb hE
  have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hbox := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  have hS : WalkFacts S := walkFacts_walkMatrix (fun x j => hc0.le.trans (hcs x j)) hdeg
  have hτ0 : 0 < τ := tauOf_pos hJ0
  have hτ1 : τ ≤ 1 := tauOf_le_one hJ1
  have hμ1 : μ ≤ μ₁ := hμ₂.trans (min_le_left _ _)
  have hμc : μ ≤ c₁ / 8 := hμ₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμo : μ ≤ 1 := hμ₂.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμT : μ ≤ c₀ / (2 * (1 + c₁⁻¹)) :=
    hμ₂.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hp : 0 < 1 + c₁⁻¹ := by positivity
  have hμc' : μ / c₁ ≤ 1 / 8 := by rw [div_le_iff₀ hv]; linarith
  have hμT' : μ + μ / c₁ ≤ c₀ / 2 := by
    have e : μ + μ / c₁ = μ * (1 + c₁⁻¹) := by rw [div_eq_mul_inv]; ring
    rw [e]
    have := (le_div_iff₀ (by positivity : 0 < 2 * (1 + c₁⁻¹))).1 hμT
    linarith
  -- the size `ρ` of the change
  set ρ := K * J ^ 215 * ‖V‖ with hρdef
  have hV0 : 0 ≤ ‖V‖ := norm_nonneg V
  have hρ0 : 0 ≤ ρ := by positivity
  have hJm : J ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hρQ : ρ * Q ≤ J ^ (-100 : ℝ) := by rw [hρdef]; linarith [show K * Q * J ^ 215 * ‖V‖ = K * J ^ 215 * ‖V‖ * Q by ring]
  have hρ8 : ρ * 8 ≤ J ^ (-100 : ℝ) := (mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Q by linarith) hρ0).trans hρQ
  have hρF : 4 * CF * ρ ≤ J ^ (-100 : ℝ) := by
    have := mul_le_mul_of_nonneg_left (show 4 * CF ≤ Q by linarith) hρ0
    linarith
  have hCρ : 0 ≤ CF * ρ := mul_nonneg hCF.le hρ0
  have hρT : (3 * CF + 1) * ρ ≤ c₀ / 2 := by
    have h1 : ρ * (2 * (3 * CF + 1) / c₀) ≤ 1 :=
      ((mul_le_mul_of_nonneg_left (show 2 * (3 * CF + 1) / c₀ ≤ Q by linarith) hρ0).trans hρQ).trans hJm
    rw [mul_div_assoc', div_le_iff₀ hc₀] at h1
    linarith
  obtain ⟨h₀, hT1, hrd⟩ := hst n Λ hΛ c hcs hdeg 𝒢 hM hJ hcard hnJ hgrid hκ2 hVh hVr hV hE hμ hμ1 st mv hU hrel hrms
  have hrdJ := hrd.trans (ENNReal.ofReal_le_ofReal (show K * J ^ 215 * ‖V‖ ≤ J ^ (-100 : ℝ) by linarith))
  rw [M7.realDataDiff, transformT_eq_realT, transformT_eq_realT] at hrd
  set T₀ := realT 𝒬 (timeOf J) E g with hT₀
  set T₁ := realT 𝒬 (timeOf J) E g' with hT₁
  have hmo : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  have hAB := le_self_add.trans hrd
  have hTT : ‖T₀ - T₁‖ ≤ ρ := by
    have h := (le_add_self.trans hAB)
    rw [← ENNReal.ofReal_le_ofReal_iff hρ0]
    rwa [QD.Lib.matOpNorm_sub_rev, hmo] at h
  have hrr := le_self_add.trans hAB
  rw [QD.Lib.relNorm_sub_comm] at hrr
  -- the new transfer factor and the new transform
  have hX := Moved.twoRes_adj_sub_le hM hS hJ1 st.old mv mv
  have hK1 : 8 * J ^ 53 * ‖V‖ ≤ 1 / 8 := by
    have j : J ^ 53 ≤ J ^ 215 := pow_le_pow_right₀ hJ1 (by norm_num)
    have k : 8 * J ^ 53 * ‖V‖ ≤ ρ := by
      have k1 : J ^ 53 * ‖V‖ ≤ J ^ 215 * ‖V‖ := mul_le_mul_of_nonneg_right j hV0
      have k2 : 8 * (J ^ 215 * ‖V‖) ≤ K * (J ^ 215 * ‖V‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hJ0.le _) hV0)
      rw [hρdef]
      linarith
    linarith
  have tN : TSmall S τ X' := tsmall_of_near hS hτ0.le h₀ (by
    have := mul_le_mul hτ1 hX (norm_nonneg _) zero_le_one
    linarith)
  have hU' := tN.facts.1.1
  have hT1' : ‖T₁ - 1‖ ≤ 1 / 4 := by
    have e : T₁ - 1 = (T₁ - T₀) + (T₀ - 1) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev]
    linarith
  have hTim : ∀ h : Λ → ℂ, ∀ x y, (realT 𝒬 (timeOf J) E h x y).im = 0 := fun h x y => by
    rw [QD.Lib.RealTEq.realT_eq]
    exact QD.Lib.Transforms.transformT_im 𝒢 _ _ _ x y
  obtain ⟨rnew, r1, r2⟩ := hrb Λ hbox c hcs hdeg hτ0 (hTim g) (hTim g') (hT1.trans (by linarith)) hT1' hU hU' hμ hμo
    hρ0 hρ0 hrel hTT hrr (by linarith)
  have hr4 : ENNReal.ofReal (CF * (3 * ρ + ρ)) ≤ ENNReal.ofReal (J ^ (-100 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le hT1' (by norm_num), hU',
    r1.trans (add_le_add le_rfl hr4), r2.trans (add_le_add le_rfl hr4), hrdJ, fun τ' hτ' hτ'τ => ?_⟩
  -- the continuations
  obtain ⟨Xr, hXr, hXe⟩ := exists_realX (shiftedResolvent H S (timeOf J) E g)
  obtain ⟨Xr', hXr', hXe'⟩ := exists_realX (shiftedResolvent (H + V) S (timeOf J) E g')
  have hs1 : timeOf J < 1 := by have := one_sub_timeOf J; linarith
  have hs0 : 0 ≤ timeOf J := by have := one_sub_timeOf J; linarith
  have e0 : ∀ h : Λ → ℂ, transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((h x).im : ℝ) : ℂ)) =
      realT 𝒬 (timeOf J) E h := fun h => (QD.Lib.RealTEq.realT_eq _ _ _ _).symm
  have w0 := real_ward st.old
  have w1 := real_ward mv.old
  rw [← one_sub_timeOf, ← hXe] at w0
  rw [← one_sub_timeOf, ← hXe'] at w1
  have u0 : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (cplx Xr * (1 - cplx S))) := by rw [hXe, one_sub_timeOf]; exact hU
  have u1 : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (cplx Xr' * (1 - cplx S))) := by
    rw [hXe', one_sub_timeOf]; exact hU'
  have q0 : relError S (1 - timeOf J) (transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ)
      fun x => (((g x).im : ℝ) : ℂ)) (cplx Xr) + ENNReal.ofReal (matOpNorm
        (transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) - 1)) ≤
      ENNReal.ofReal c₀ := by
    rw [e0, hXe, one_sub_timeOf, hmo]
    refine (add_le_add hrel (ENNReal.ofReal_le_ofReal hT1)).trans ?_
    rw [← ENNReal.ofReal_add hμ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have q1 : relError S (1 - timeOf J) (transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ)
      fun x => (((g' x).im : ℝ) : ℂ)) (cplx Xr') + ENNReal.ofReal (matOpNorm
        (transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((g' x).im : ℝ) : ℂ)) - 1)) ≤
      ENNReal.ofReal c₀ := by
    rw [e0, hXe', one_sub_timeOf, hmo]
    have hT1'' : ‖T₁ - 1‖ ≤ μ / c₁ + ρ := by
      have e : T₁ - 1 = (T₁ - T₀) + (T₀ - 1) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev]
      linarith
    refine (add_le_add rnew (ENNReal.ofReal_le_ofReal hT1'')).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have qρ : relNorm (energyForm S (1 - timeOf J) 0)
      (comparisonC (transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ) fun x => (((g x).im : ℝ) : ℂ))
          (transfer S (1 - timeOf J) (cplx Xr)) -
        comparisonC (transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ) fun x => (((g' x).im : ℝ) : ℂ))
          (transfer S (1 - timeOf J) (cplx Xr'))) +
      ENNReal.ofReal (matOpNorm (transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (((g x).im : ℝ) : ℂ)) - transformT 𝒬 (1 - timeOf J) 0 ((vStarReal E : ℝ) : ℂ)
          fun x => (((g' x).im : ℝ) : ℂ))) ≤ ENNReal.ofReal ρ := by
    rw [e0, e0, hXe, hXe', one_sub_timeOf, QD.Lib.relNorm_sub_comm, QD.Lib.matOpNorm_sub_rev]
    exact hAB
  have k := hcont Λ hbox c hcs hdeg 𝒢 hE1 hE2 hs0 hs1 (v := fun x => (g x).im) (v' := fun x => (g' x).im)
    (fun x => st.old.im_pos hJ0 x) hXr w0 u0 q0 (fun x => mv.old.im_pos hJ0 x) hXr' w1 u1 q1 hρ0 qρ τ' hτ'
    (by rw [one_sub_timeOf]; exact hτ'τ)
  rw [one_sub_timeOf, hXe, hXe'] at k
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  exact ⟨k1, k2, k3, k4, k5.trans (mul_le_mul_of_nonneg_left (by linarith) hCT.le)⟩

end QD.Inputchange
