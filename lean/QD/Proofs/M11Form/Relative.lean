module

public import QD.Proofs.M11Form.Average
public import QD.Proofs.M11Form.Forms
public import QD.Statements.M1.M1Average
public import QD.Lib.SmoothFacts

/-!
# Lemma 16.5, Steps 2 and 3: from the grid to the sliding averages

On the grid, (G3) and (5.45) bound `𝒞_g - ℰ_τ` and (G4) bounds `𝒞_g - 𝒞_gᵗ`; Lemma 5.16 moves both bounds to the
sliding averages. Both sums of `𝒞` vanish.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate ENNReal

open QD.Lib.RelNormForms QD.Lib.Smooth

namespace QD.M11Form

open QD.Lib.PhiEnergy

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `3ℓ_J ≤ J` for `J ≥ 100`. -/
lemma ellOf_facts {J : ℝ} (hJ : 100 ≤ J) : 1 ≤ ellOf J ∧ 3 * (ellOf J : ℝ) ≤ J := by
  have hJ0 : 0 < J := by linarith
  have hx0 : 0 ≤ J ^ Numbers.cellExp := Real.rpow_nonneg hJ0.le _
  refine ⟨Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hJ0 _), ?_⟩
  have h1 : (ellOf J : ℝ) ≤ J ^ Numbers.cellExp + 1 := (Nat.ceil_lt_add_one hx0).le
  have h5 : (J ^ Numbers.cellExp) ^ 5 = J ^ 3 := by
    rw [← Real.rpow_natCast (J ^ Numbers.cellExp) 5, ← Real.rpow_mul hJ0.le, ← Real.rpow_natCast J 3,
      Numbers.cellExp]
    norm_num
  have h2 : J ^ Numbers.cellExp ≤ J / 6 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [h5, div_pow, le_div_iff₀ (by norm_num)]
    have h3 : (6 : ℝ) ^ 5 ≤ J ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJ 2)
    exact (mul_le_mul_of_nonneg_left h3 (pow_nonneg hJ0.le 3)).trans_eq (by ring)
  linarith

/-- Both sums of `𝒞` vanish ((5.34) at `Δ = 0`, which uses only `𝒬𝟙 = 𝟙`). -/
lemma comparison_sums {S : Matrix Λ Λ ℝ} (hS : IsWalk S) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : H.IsHermitian) {s E : ℝ} {g : Λ → ℂ} (hbr : IsPositiveBranch H S s E g) {𝒬 : Matrix Λ Λ ℂ}
    (hQ : 𝒬 *ᵥ (fun _ => 1) = fun _ => 1) {τ : ℝ} (hτ : 1 - s = τ) (hτ0 : τ ≠ 0)
    (hN : IsUnit (1 + (τ : ℂ) • (twoRes (shiftedResolvent H S s E g) (shiftedResolvent H S s E g)ᴴ * (1 - cplx S))))
    (vstar : ℝ) :
    let G := shiftedResolvent H S s E g
    slidingComparison S 𝒬 τ vstar g G *ᵥ (fun _ => 1) = 0 ∧
      (slidingComparison S 𝒬 τ vstar g G)ᵀ *ᵥ (fun _ => 1) = 0 := by
  intro G
  set v : Λ → ℂ := fun x => (((g x).im : ℝ) : ℂ) with hv
  have hW : WardPair S τ 0 v (twoRes G Gᴴ) := hτ ▸ ward_pair hH hbr
  have hgap := QD.Lib.WardContinuation.transfer_mulVec_gap (cplx_transpose hS) hW hN
  have hkill : ∀ A : Matrix Λ Λ ℂ, A *ᵥ ((0 : ℂ) • 1 + (τ : ℂ) • v) = (0 : ℂ) • 1 → A *ᵥ v = 0 := by
    intro A hA
    rw [zero_smul, zero_add, Matrix.mulVec_smul] at hA
    exact (smul_eq_zero.1 hA).resolve_left (by exact_mod_cast hτ0)
  have hT : slidingTransform 𝒬 (massRatio g vstar) *ᵥ (fun _ => 1) = ((vstar : ℝ) : ℂ)⁻¹ • v := by
    funext x
    rw [slidingTransform, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hQ, Pi.add_apply,
      Matrix.mulVec_diagonal, mul_one, Pi.smul_apply, smul_eq_mul, add_sub_cancel, massRatio, hv,
      Complex.ofReal_div, div_eq_inv_mul]
  have hF : ∀ A : Matrix Λ Λ ℂ, A *ᵥ v = 0 →
      comparisonC (slidingTransform 𝒬 (massRatio g vstar)) A *ᵥ (fun _ => 1) = 0 := fun A hA =>
    comparison_one hT (by rw [Matrix.mulVec_smul, hA, smul_zero])
  refine ⟨hF _ (hkill _ hgap.1), ?_⟩
  rw [slidingComparison, comparison_transpose]
  exact hF _ (hkill _ hgap.2)

/-- Steps 2 and 3: the relative bounds of `𝒞 - ℰ_τ` and of `𝒞 - 𝒞ᵗ` for the sliding averages. -/
lemma relative_bounds (hMA : QD.M1Average.Stmt) (hMV : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc12 : cstar ≤ 1 / 12) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ (c : Fin 3 → ℤ) (n : ℕ), IsBox (cube c n) →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (M : ℕ) (H : Matrix (cube c n × Fin M) (cube c n × Fin M) ℂ), H.IsHermitian →
      ∀ J E A : ℝ, 100 ≤ J → ellOf J + 1 ≤ n → |E| ≤ A → A < 2 →
      ∀ (g : cube c n → ℂ) (𝒢 : Finpartition (cube c n)),
        IsPositiveBranch H (walkMatrix cf (cube c n)) (timeOf J) E g → IsGridOfLevel (ellOf J) (cube c n) 𝒢 →
      ∀ a e δ k4 : ℝ, 0 ≤ a → 0 ≤ e → 0 ≤ k4 → e + a / (√(4 - A ^ 2) / 2) ≤ δ → 0 < δ → δ ≤ 1 / 14 →
        (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a) →
        (∀ y : cube c n, rmsDeviation (nbhd (cube c n) (ellOf J) y.1) g (mscBoundary E) ≤ a) →
      let S := walkMatrix cf (cube c n)
      let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
      let U := realU S (cellAverage 𝒢) (timeOf J) E g
      let Cg := realC S (cellAverage 𝒢) (timeOf J) E g G
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) →
      relNorm U (Cg - U) ≤ ENNReal.ofReal e → relNorm U (Cg - Cgᵀ) ≤ ENNReal.ofReal k4 →
      let C := slidingComparison S (slidingAverage (cube c n) (ellOf J)) (tauOf J) (vStarReal E) g G
      relNorm (phi J S) (C - phi J S) ≤ ENNReal.ofReal ((16 * Ca + 7) * δ) ∧
        relNorm (phi J S) (C - Cᵀ) ≤ ENNReal.ofReal ((1 + 8 * Ca) * (4 * k4)) := by
  obtain ⟨Ca, hCa, hav⟩ := hMA cstar hc0 hc12 (1 / 2) (by norm_num)
  refine ⟨Ca, hCa, fun c n hbox cf hcf hdeg M H hH J E A hJ hℓn hE hA g 𝒢 hbr h𝒢 a e δ k4 ha he hk4 hδ hδ0
    hδ14 hcells hnb => ?_⟩
  intro S G U Cg hN hG3 hG4 C
  have hJ0 : 0 < J := by linarith
  set ℓ := ellOf J with hℓ
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hS : IsWalk S := isWalk_walkMatrix cf hcf0 hdeg
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := cube c n) hcf0 hdeg
  obtain ⟨hv0, hv, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
  set v₀ : ℝ := √(4 - A ^ 2) / 2 with hv₀
  set d := a / v₀ with hd
  have hd0 : 0 ≤ d := div_nonneg ha hv0.le
  have hdδ : d ≤ δ := (le_add_of_nonneg_left he).trans hδ
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  set T := realT (cellAverage 𝒢) (timeOf J) E g with hTdef
  set T' := slidingTransform (slidingAverage (cube c n) ℓ) (massRatio g (vStarReal E)) with hT'def
  have hTd : ‖T - 1‖ ≤ d := QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hbr.1 hE hA ha hcells
  have hT'd : ‖T' - 1‖ ≤ 3 * d :=
    (dbd_slidingTransform_sub_one hℓn (fun _ => 0) (fun _ _ _ => by simp) _ hd0
      (fun y => boxMean_massRatio_le hE hA g (hnb y))).norm_le
  have hsmallT : ‖T - 1‖ < 1 := by linarith
  have hU : U = refU S (tauOf J) T := by
    have h := QD.Lib.RealFactors.realU_eq_refU hcf0 hdeg 𝒢 hbr.1 hsmallT
    rwa [hsτ] at h
  -- the grid: `𝒞_g - ℰ_τ`
  have hfin : relNorm U (Cg - U) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG3
  have htoReal : (relNorm U (Cg - U)).toReal ≤ e := ENNReal.toReal_le_of_le_ofReal he hG3
  have hsum : (relNorm U (Cg - U)).toReal + matOpNorm (T - 1) ≤ δ :=
    (add_le_add htoReal hTd).trans hδ
  have hvE : 0 < √(4 - E ^ 2) / 2 := by
    rw [← QD.Lib.BranchRegularity.mscBoundary_im]
    exact hv0.trans_le hv
  obtain ⟨hTreal, -, hform, -, -⟩ := realForms_facts hMV hc0 hc12 hbox hcf hdeg hJ0 hH hvE hbr 𝒢 hδ0 hδ14 hN
    hsum hfin
  have hY1 : relNorm (phi J S) (Cg - phi J S) ≤ ENNReal.ofReal (7 * δ) :=
    relNorm_le_of_norm_form_le (by linarith) hform
  have hCg : relNorm (phi J S) Cg ≤ ENNReal.ofReal 2 := by
    have e1 : Cg = (Cg - phi J S) + phi J S := (sub_add_cancel _ _).symm
    rw [e1]
    refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans
      ((add_le_add hY1 (relNorm_phi_self_le hS J)).trans ?_)
    rw [← ENNReal.ofReal_add (by linarith) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the average
  have hTeq : transformT (cellAverage 𝒢) (tauOf J) 0 (vStarReal E : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) = T := by
    rw [hTdef, QD.Lib.RealTEq.realT_eq, hsτ]
  have hT'eq : transformT (slidingAverage (cube c n) ℓ) (tauOf J) 0 (vStarReal E : ℂ)
      (fun x => (((g x).im : ℝ) : ℂ)) = T' := by
    rw [← hsτ, ← QD.Lib.RealTEq.realT_eq, realT_eq_slidingTransform _ hbr.1 hE hA]
  obtain ⟨h1ℓ, h3ℓ⟩ := ellOf_facts hJ
  obtain ⟨hQ1, hQ2, hQ3⟩ := cellAverage_facts h𝒢
  obtain ⟨hQ1', hQ2', hQ3'⟩ := slidingAverage_facts ℓ c n
  have hR : (1 : ℝ) ≤ 3 * (ℓ : ℝ) := by
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1ℓ
    linarith
  have hmain := hav (cube c n) hbox cf hcf hdeg (3 * (ℓ : ℝ)) hR (cellAverage 𝒢) (slidingAverage (cube c n) ℓ)
    hQ1 hQ1' hQ2 hQ2' hQ3 hQ3' (tauOf J) 0 (vStarReal E : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) hτ0.le
  simp only [hTeq, hT'eq] at hmain
  have hhalf : matOpNorm (T - 1) ≤ 1 / 2 := hTd.trans (by linarith)
  have hhalf' : matOpNorm (T' - 1) ≤ 1 / 2 := hT'd.trans (by linarith)
  obtain ⟨-, hV, -, hY⟩ := hmain hhalf hhalf' J (phi J S) hJ0 (isEnergyFloor_phi hS hL hJ0)
    (posSemidef_one_sub_phi hS J)
  set V := T⁻¹ * T' with hVdef
  set θ : ℝ := max 1 (3 * (ℓ : ℝ) / J) * (matOpNorm (T - 1) + matOpNorm (T' - 1)) with hθ
  have hθeq : θ = ‖T - 1‖ + ‖T' - 1‖ := by
    rw [hθ, max_eq_left (div_le_one_of_le₀ h3ℓ hJ0.le), one_mul]
    rfl
  have hθ0 : 0 ≤ θ := by
    rw [hθeq]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hθδ : θ ≤ 4 * δ := by
    rw [hθeq]
    linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hfac : Ca * θ * (1 + θ) ≤ 8 * Ca * δ := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hθδ hCa.le) (by linarith : 1 + θ ≤ 2) (by linarith)
      (mul_nonneg hCa.le (by linarith))).trans_eq ?_
    ring
  have hmove : ∀ (Y : Matrix (cube c n) (cube c n) ℂ) (y : ℝ), relNorm (phi J S) Y ≤ ENNReal.ofReal y →
      relNorm (phi J S) (Vᵀ * Y * V - Y) ≤ ENNReal.ofReal (8 * Ca * δ * y) := by
    intro Y y hy
    refine (hY Y).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hCa.le) hδ0.le)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hfac) hy
  have hCg' : Cg = comparisonC T (transfer S (tauOf J) (twoRes G Gᴴ)) := by
    change comparisonC T (transfer S (1 - timeOf J) (twoRes G Gᴴ)) = _
    rw [hsτ]
  have hC : C = Vᵀ * Cg * V := by
    rw [hCg']
    exact hV (twoRes G Gᴴ) hN
  clear_value V Cg
  constructor
  · have e1 : C - phi J S = (Vᵀ * Cg * V - Cg) + (Cg - phi J S) := by
      rw [hC]
      abel
    rw [e1]
    refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans ((add_le_add (hmove Cg 2 hCg) hY1).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa.le) hδ0.le) zero_le_two)
      (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · set Y2 := Cg - Cgᵀ with hY2
    have hup : (((1 + ‖T - 1‖) ^ 2 : ℝ) • phi J S - U).PosSemidef := by
      have hTu : IsUnit T := by
        have h1 := isUnit_one_sub_of_norm_lt_one (x := 1 - T) (by rwa [norm_sub_rev])
        rwa [sub_sub_cancel] at h1
      obtain ⟨-, hM⟩ := hMV cstar hc0 hc12 (cube c n) hbox cf hcf hdeg (tauOf J) hτ0
      obtain ⟨-, -, -, -, -, -, hup, -⟩ := hM T hTreal hTu
      rw [← energyForm_eq_phi hS hJ0, hU]
      exact hup
    have hlen : ∀ f, formLen U f ≤ 2 * formLen (phi J S) f := by
      intro f
      have h1 := hup.re_dotProduct_nonneg f
      rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h1
      change (star f ⬝ᵥ (U *ᵥ f)).re ≤ (star f ⬝ᵥ ((((1 + ‖T - 1‖) ^ 2 : ℝ) • phi J S) *ᵥ f)).re at h1
      rw [re_form_smul] at h1
      have h2 : formLen U f ≤ (1 + ‖T - 1‖) * formLen (phi J S) f := by
        refine (Real.sqrt_le_sqrt h1).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (add_nonneg zero_le_one (norm_nonneg _)), formLen]
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (formLen_nonneg _ _))
    have hY2n : relNorm (phi J S) Y2 ≤ ENNReal.ofReal (4 * k4) := by
      refine relNorm_le_of_norm_form_le (mul_nonneg (by norm_num) hk4) fun f w => ?_
      refine (norm_form_le_of_relNorm_le hk4 hG4 f w).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hlen f) hk4) (hlen w) (formLen_nonneg _ _)
        (mul_nonneg hk4 (mul_nonneg zero_le_two (formLen_nonneg _ _)))).trans_eq ?_
      ring
    have e1 : C - Cᵀ = (Vᵀ * Y2 * V - Y2) + Y2 := by
      rw [sub_add_cancel, hC, hY2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Vᵀ Cgᵀ V]
    rw [e1]
    refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans ((add_le_add (hmove Y2 _ hY2n) hY2n).trans ?_)
    have h4 : 0 ≤ 4 * k4 := mul_nonneg (by norm_num) hk4
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa.le) hδ0.le) h4) h4]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : 8 * Ca * δ ≤ 8 * Ca :=
      mul_le_of_le_one_right (mul_nonneg (by norm_num) hCa.le) (by linarith)
    refine (add_le_add (mul_le_mul_of_nonneg_right h5 h4) le_rfl).trans_eq ?_
    ring


end QD.M11Form
