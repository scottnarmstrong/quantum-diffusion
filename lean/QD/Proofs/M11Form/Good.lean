module

public import QD.Proofs.M11Form.Input
public import QD.Lib.GridBoxCells

/-!
# Lemma 16.5 for one good input: all bounds in terms of `δ = 𝖾 + 𝖺/v_0`

The clauses (G1)-(G4) of Definition 3.1 for the positive branch give every bound of Lemma 16.5 except the decay of the
blocks,
which is `QD.M11Form.block_bound` applied to the commutator bound here.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

open QD.Lib.Smooth

namespace QD.M11Form

/-- All bounds of Lemma 16.5 for one good input on the cube `cube c n`. -/
lemma good_bounds (hMA : QD.M1Average.Stmt) (hMR : QD.M1Recover.Stmt) (hMV : QD.M1Variational.Stmt)
    (hMW : QD.M1Walk.Stmt) (hMI : QD.M2Interp.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : A < 2) :
    ∃ δ₀ Ca Cr b : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 14 ∧ 0 < Ca ∧ 0 < Cr ∧
      ∀ (c : Fin 3 → ℤ) (n : ℕ), IsBox (cube c n) → 1 ≤ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (M : ℕ), 0 < M → ∀ H : Matrix (cube c n × Fin M) (cube c n × Fin M) ℂ, H.IsHermitian →
      ∀ J E : ℝ, 100 ≤ J → ellOf J + 1 ≤ n → 2 * J ≤ n → |E| ≤ A →
      ∀ (g : cube c n → ℂ) (𝒢 : Finpartition (cube c n)),
        IsPositiveBranch H (walkMatrix cf (cube c n)) (timeOf J) E g → IsGridOfLevel (ellOf J) (cube c n) 𝒢 →
      ∀ Cpr ν₀ Cemp q₀ γ₃ CG a e δ : ℝ, 0 ≤ CG → 0 ≤ a → 0 ≤ e →
        RegularClauses (walkMatrix cf (cube c n)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H g →
        e + a / (√(4 - A ^ 2) / 2) ≤ δ → 0 < δ → δ ≤ δ₀ →
      let S := walkMatrix cf (cube c n)
      let τ := tauOf J
      let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
      let 𝒬 := slidingAverage (cube c n) (ellOf J)
      let υ := massRatio g (vStarReal E)
      let T := slidingTransform 𝒬 υ
      let 𝒞 := slidingComparison S 𝒬 τ (vStarReal E) g G
      let 𝓡 := formRemainder S τ (symPart 𝒞)
      let Xp := twoRes G Gᴴ
      let Kp := walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))
      let F := 1 + (τ : ℂ) • (Xp * (1 - cplx S))
      𝒞 *ᵥ (fun _ => 1) = 0 ∧ 𝒞ᵀ *ᵥ (fun _ => 1) = 0 ∧
      ENNReal.ofReal (‖T - 1‖ + ⨆ x, ‖transposeSum T x - 1‖) + relNorm (energyForm S τ 0) 𝓡 ≤
        ENNReal.ofReal ((16 * Ca + 18) * δ) ∧
      relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤ ENNReal.ofReal ((1 + 8 * Ca) * (4 * (CG * J ^ (-(3 * γ₃))))) ∧
      ‖𝓡‖ ≤ (16 * Ca + 18) * δ ∧
      (∀ i, ‖dpow (coordW J i) 200 𝓡‖ ≤ b) ∧
      (⨆ x, ∑ y, (𝒬 y x).re * |υ y - 1| ^ 2) + ‖slidingTransform (cellAverage 𝒢) υ - 1‖ ^ 2 ≤
        9 * (a / (√(4 - A ^ 2) / 2)) ^ 2 ∧
      τ * ‖Xp - Kp‖ ≤ Cr * δ ∧ IsUnit F ∧ ‖F⁻¹‖ ≤ 2 := by
  obtain ⟨Ca, hCa, hrel⟩ := relative_bounds hMA hMV hc0 hc12
  obtain ⟨c₀, Cr, hc₀, hCr, hinv⟩ := inverse_bounds hMR hMW hc0 hc12 hA0 hA
  obtain ⟨βX, βE, -, -, hcomm⟩ := commutator_bounds hMW hMI hc0 hc12 hA0 hA
  set δ₀ : ℝ := min (1 / 14) (min c₀ (1 / (4 * (Cr + 1)))) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by norm_num) (lt_min hc₀ (by positivity))
  refine ⟨δ₀, Ca, Cr, remBound βX βE, hδ₀0, min_le_left _ _, hCa, hCr,
    fun c n hbox hn1 cf hcf hdeg M hM H hH J E hJ hℓn h2Jn hE g 𝒢 hbr hgrid Cpr ν₀ Cemp q₀ γ₃ CG a e δ hCG ha0 he0
      hReg hed hδ0 hδδ => ?_⟩
  intro S τ G 𝒬 υ T 𝒞 𝓡 Xp Kp F
  obtain ⟨hG1, hG2, hN, hG3, hG4⟩ := hReg
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hδ14 : δ ≤ 1 / 14 := hδδ.trans (min_le_left _ _)
  have hδc : δ ≤ c₀ := hδδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCrδ : Cr * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (Cr + 1)) := hδδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨hv0, -, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
  set d : ℝ := a / (√(4 - A ^ 2) / 2) with hd
  have hd0 : 0 ≤ d := div_nonneg ha0 hv0.le
  have hdδ : d ≤ δ := (le_add_of_nonneg_left he0).trans hed
  have hnb : ∀ y : cube c n, rmsDeviation (nbhd (cube c n) (ellOf J) y.1) g (mscBoundary E) ≤ a := fun y =>
    (hG2 _ (Finset.filter_subset _ _) (nbhd_sides hℓn y.2)).1
  have hℓ0 : 0 < ellOf J := (ellOf_facts hJ).1
  have hcells : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a := fun Q hQ =>
    (hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ0 hgrid hQ)).1
  have hυ : ∀ y : cube c n, boxMean (nbhd (cube c n) (ellOf J) y.1) (fun x => |υ x - 1| ^ 2) ≤ d ^ 2 :=
    fun y => boxMean_massRatio_le hE hA g (hnb y)
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  have hS : IsWalk S := isWalk_walkMatrix cf hcf0 hdeg
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hs1 : timeOf J < 1 := hbr.1
  have hsτ : 1 - timeOf J = τ := sub_sub_cancel 1 _
  -- Steps 2 and 3
  have hk4 : 0 ≤ CG * J ^ (-(3 * γ₃)) := mul_nonneg hCG (Real.rpow_nonneg hJ0.le _)
  obtain ⟨hR1, hR2⟩ := hrel c n hbox cf hcf hdeg M H hH J E A hJ hℓn hE hA g 𝒢 hbr hgrid a e δ _ ha0 he0 hk4
    hed hδ0 hδ14 hcells hnb hN hG3 hG4
  have hρ0 : 0 ≤ (16 * Ca + 7) * δ := mul_nonneg (by linarith) hδ0.le
  obtain ⟨h𝓡rel, h𝓡norm⟩ := remainder_bounds hS hJ0 hρ0 hR1
  change relNorm (energyForm S τ 0) 𝓡 ≤ _ at h𝓡rel
  change ‖𝓡‖ ≤ _ at h𝓡norm
  obtain ⟨-, -, hQ1⟩ := slidingAverage_facts (ellOf J) c n
  obtain ⟨hsum1, hsum2⟩ := comparison_sums hS hH hbr hQ1 hsτ hτ0.ne' hN (vStarReal E)
  -- the transforms
  have hT : ‖T - 1‖ ≤ 3 * d :=
    (dbd_slidingTransform_sub_one hℓn (fun _ => 0) (fun _ _ _ => by simp) υ hd0 hυ).norm_le
  have hϖ : (⨆ x : cube c n, ‖transposeSum T x - 1‖) ≤ 8 * d :=
    Real.iSup_le (fun x => norm_transposeSum_sub_one_le hℓn υ hd0 hυ x) (mul_nonneg (by norm_num) hd0)
  have hTg : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ d :=
    QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1 hE hA ha0 hcells
  have hd1 : d < 1 := lt_of_le_of_lt (hdδ.trans hδ14) (by norm_num)
  -- (16.11)
  have h2J : J ≤ n := by linarith
  obtain ⟨hXK, hFinv⟩ := hinv c n hbox hn1 cf hcf hdeg M hM H hH J E hJ1 h2J hE g 𝒢 hbr e d δ he0 hd0 hd1 hed
    hδc hCrδ hN hG3 hTg
  change τ * ‖Xp - Kp‖ ≤ Cr * δ at hXK
  change ‖F⁻¹‖ ≤ 2 at hFinv
  -- the commutators
  have hXKn : ‖(τ : ℂ) • (Xp - Kp)‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    exact hXK.trans (hCrδ.trans (by norm_num))
  have hDR : ∀ i, DBd (coordW J i) 𝓡 (remBound βX βE) := by
    intro i
    obtain ⟨hXd, hEd⟩ := hcomm c n hn1 cf hcf hdeg J E hJ1 h2Jn hE Xp hXKn hG1.2.2 i
    have hTd : DBd (coordW J i) T 2 := by
      have h1 := dbd_slidingTransform_sub_one hℓn (coordW J i) (fun x y h => by
        refine norm_coordW_sub_le_one hJ0 i (le_trans (Nat.cast_le.2 h) ?_)
        have := (ellOf_facts hJ).2
        linarith) υ hd0 hυ
      have h2 := (dbd_one (coordW J i)).add h1
      rw [add_sub_cancel] at h2
      exact h2.mono (by linarith)
    exact dbd_remainder hTd (dbd_walk hS hJ1 i) hXd hEd hN hFinv
  have hρ18 : (16 * Ca + 7) * δ ≤ (16 * Ca + 18) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  have hR2' : relNorm (energyForm S τ 0) (𝒞 - 𝒞ᵀ) ≤
      ENNReal.ofReal ((1 + 8 * Ca) * (4 * (CG * J ^ (-(3 * γ₃))))) := by
    rw [energyForm_eq_phi hS hJ0]
    exact hR2
  refine ⟨hsum1, hsum2, ?_, hR2', h𝓡norm.trans hρ18, fun i => hDR i 200 le_rfl, ?_, hXK, hN, hFinv⟩
  · refine (add_le_add (ENNReal.ofReal_le_ofReal (add_le_add hT hϖ)) h𝓡rel).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) hρ0]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  · have h1 := iSup_average_le hℓn υ hυ
    have h2 : ‖slidingTransform (cellAverage 𝒢) υ - 1‖ ≤ d := by
      rw [← realT_eq_slidingTransform _ hs1 hE hA g]
      exact hTg
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    change (⨆ x : cube c n, ∑ y, (𝒬 y x).re * |υ y - 1| ^ 2) ≤ 8 * d ^ 2 at h1
    linarith

end QD.M11Form
