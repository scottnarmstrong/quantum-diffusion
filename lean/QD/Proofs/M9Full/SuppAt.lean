module

public import QD.Proofs.M9Full.AgrFull
public import QD.Proofs.M9Full.Supp
public import QD.Lib.M9FullCore.PairNear
public import QD.Lib.M9FullCore.Kernel
public import QD.Lib.CubeBox
public import QD.Lib.GridBoxCells
public import QD.Lib.RealFactors

/-!
# Lemma 14.20: (14.37) on the full cube

`supp_all` with: the comparison forms at `z₀ = E + iJ^{-10}` against those at `E` on the full cube and on every subcube
((14.34), `forms_change`), the shift of Lemma 14.19 from the corrected branch on every subcube, the agreement at
`z₀` near every site (`agr_full`), Lemma 14.16 on every subcube (the relative error `𝖾_{j-1} + C(J_-^{-0.1} + J^{-0.4})`),
and the floor `‖f‖² ≤ K (J^{1.05}/J)² fᵗ𝒰f` (`sum_sq_le_formU`); then the numerics.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- The real-energy deviations and `‖T⁰ - 1‖` from the deviations at `E + iη` and nearby solutions. -/
lemma rms_E {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ) {g g₁ : Λ → ℂ} {s E A η r δ : ℝ} (hs : s < 1)
    (hEA : |E| ≤ A) (hA : A < 2) (hη : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 ≤ δ) (hr : 0 ≤ r)
    (h6 : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g₁ (scStieltjes ⟨E, η⟩) ≤ r) (hδ : ∀ x, ‖g x - g₁ x‖ ≤ δ)
    (hsm : r + (δ + η / (2 * √((4 - A ^ 2) / 64))) ≤ √(4 - A ^ 2) / 4) :
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ r + (δ + η / (2 * √((4 - A ^ 2) / 64)))) ∧
      ‖realT (cellAverage 𝒢) s E g - 1‖ ≤ 1 / 2 := by
  have hk := norm_scStieltjes_sub_msc_le hEA hA hη hη1
  have h1 : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ r + (δ + η / (2 * √((4 - A ^ 2) / 64))) :=
    fun Q hQ => (rmsDeviation_le_of_near Q (m := scStieltjes ⟨E, η⟩) hδ0 hδ).trans (by linarith [h6 Q hQ])
  refine ⟨h1, (QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs hEA hA (by positivity) h1).trans ?_⟩
  have hv := (QD.Lib.RealFactors.msc_im_lower hEA hA).1
  rw [div_le_iff₀ hv]; linarith

/-- The first summand of a sum with an operator norm. -/
lemma le_of_add_matOpNorm {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ} {X : Matrix n n ℂ}
    (h : a + matOpNorm X ≤ b) : a ≤ b := by
  have := norm_nonneg X; rw [QD.Lib.Moment.matOpNorm_eq_norm] at h; linarith

/-- The last two of three operator norms. -/
lemma last_two {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃]
    [DecidableEq n₃] {X : Matrix n₁ n₁ ℂ} {Y : Matrix n₂ n₂ ℂ} {Z : Matrix n₃ n₃ ℂ} {η : ℝ}
    (h : matOpNorm X + matOpNorm Y + matOpNorm Z ≤ η) : matOpNorm Y + matOpNorm Z ≤ η := by
  have := norm_nonneg X; simp only [QD.Lib.Moment.matOpNorm_eq_norm] at h ⊢; linarith

/-- The first two of three operator norms. -/
lemma first_two {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃]
    [DecidableEq n₃] {X : Matrix n₁ n₁ ℂ} {Y : Matrix n₂ n₂ ℂ} {Z : Matrix n₃ n₃ ℂ} {η : ℝ}
    (h : matOpNorm X + matOpNorm Y + matOpNorm Z ≤ η) : matOpNorm X + matOpNorm Y ≤ η := by
  have := norm_nonneg Z; simp only [QD.Lib.Moment.matOpNorm_eq_norm] at h ⊢; linarith

/-- The last of three operator norms. -/
lemma third_of {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃]
    [DecidableEq n₃] {X : Matrix n₁ n₁ ℂ} {Y : Matrix n₂ n₂ ℂ} {Z : Matrix n₃ n₃ ℂ} {η : ℝ}
    (h : matOpNorm X + matOpNorm Y + matOpNorm Z ≤ η) : matOpNorm Z ≤ η := by
  have := norm_nonneg X; have := norm_nonneg Y; simp only [QD.Lib.Moment.matOpNorm_eq_norm] at h ⊢; linarith

/-- The squared box ratio `(J^{1.05}/J)² J^a = J^{a + 0.1}`. -/
lemma box_ratio {J : ℝ} (hJ : 0 < J) (a : ℝ) : (J ^ (1.05 : ℝ) / J) ^ 2 * J ^ a = J ^ (a + 0.1) := by
  have e1 : J ^ (1.05 : ℝ) / J = J ^ (0.05 : ℝ) := by
    rw [div_eq_iff hJ.ne', ← Real.rpow_add_one hJ.ne']; norm_num
  rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le, ← Real.rpow_add hJ]
  congr 1; push_cast; ring

/-- The numerics of the supported bound. -/
lemma supp_num {e eB Cc Jm1 J4 J2 J25 Kf Cf' Ctl' sK Cfull : ℝ} (he : e = eB + Cc * (Jm1 + J4))
    (he1 : e ≤ 1) (hCc : 0 ≤ Cc) (hsK : sK ≤ Kf * (2 * Cf' + Ctl' + 2) * J25) (hsK0 : 0 ≤ sK) (hJ4 : J4 ≤ J2)
    (hJ25 : J25 ≤ J2) (hJ2 : 0 ≤ J2) (hJm1 : 0 ≤ Jm1) (hKf : 0 ≤ Kf) (hCf' : 0 ≤ Cf') (hCtl' : 0 ≤ Ctl')
    (hCf : Cc + 2 * Kf * (Ctl' + 2 * Cf' + 2) + 1 ≤ Cfull) :
    e + (1 + e) * sK ≤ eB + Cfull * (Jm1 + J2) := by
  have h1 : (1 + e) * sK ≤ 2 * sK := mul_le_mul_of_nonneg_right (by linarith) hsK0
  have h2 : Kf * (2 * Cf' + Ctl' + 2) * J25 ≤ Kf * (2 * Cf' + Ctl' + 2) * J2 :=
    mul_le_mul_of_nonneg_left hJ25 (by positivity)
  have h3 : Cc * (Jm1 + J4) ≤ Cc * (Jm1 + J2) := mul_le_mul_of_nonneg_left (by linarith) hCc
  have h4 : (Cc + 2 * Kf * (Ctl' + 2 * Cf' + 2)) * (Jm1 + J2) ≤ Cfull * (Jm1 + J2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : 2 * Kf * (Ctl' + 2 * Cf' + 2) * J2 ≤ 2 * Kf * (Ctl' + 2 * Cf' + 2) * (Jm1 + J2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- The numerics of the supported bound at the length `J`. -/
lemma supp_tail {J Jm Kf Cf Ctl Ccor eB Cfull : ℝ} (hJ2 : 2 ≤ J) (hJm : 0 ≤ Jm) (hKf : 0 < Kf)
    (he1 : eB + |Ccor| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ)) ≤ 1)
    (hCf : |Ccor| + 2 * Kf * (|Ctl| + 2 * |Cf| + 2) + 1 ≤ Cfull) :
    eB + |Ccor| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ)) + (1 + (eB + |Ccor| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ)))) *
      (|Cf| * J ^ (-6 : ℝ) + |Cf| * J ^ (-6 : ℝ) + |Ctl| * J ^ (-0.35 : ℝ) + J ^ (-1 : ℝ) + J ^ (-1 : ℝ)) *
      (Kf * (J ^ (1.05 : ℝ) / J) ^ 2) ≤ eB + Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hq1 := box_ratio hJ0 (-6)
  have hq2 := box_ratio hJ0 (-0.35)
  have hq3 := box_ratio hJ0 (-1)
  have r1 : J ^ ((-6 : ℝ) + 0.1) ≤ J ^ (-0.25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have r2 : J ^ ((-0.35 : ℝ) + 0.1) ≤ J ^ (-0.25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have r3 : J ^ ((-1 : ℝ) + 0.1) ≤ J ^ (-0.25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hsK : (|Cf| * J ^ (-6 : ℝ) + |Cf| * J ^ (-6 : ℝ) + |Ctl| * J ^ (-0.35 : ℝ) + J ^ (-1 : ℝ) + J ^ (-1 : ℝ)) *
      (Kf * (J ^ (1.05 : ℝ) / J) ^ 2) ≤ Kf * (2 * |Cf| + |Ctl| + 2) * J ^ (-0.25 : ℝ) := by
    have e : (|Cf| * J ^ (-6 : ℝ) + |Cf| * J ^ (-6 : ℝ) + |Ctl| * J ^ (-0.35 : ℝ) + J ^ (-1 : ℝ) + J ^ (-1 : ℝ)) *
        (Kf * (J ^ (1.05 : ℝ) / J) ^ 2) = Kf * (2 * |Cf| * ((J ^ (1.05 : ℝ) / J) ^ 2 * J ^ (-6 : ℝ)) +
          |Ctl| * ((J ^ (1.05 : ℝ) / J) ^ 2 * J ^ (-0.35 : ℝ)) + 2 * ((J ^ (1.05 : ℝ) / J) ^ 2 * J ^ (-1 : ℝ))) := by
      ring
    rw [e, hq1, hq2, hq3, mul_assoc Kf]
    refine mul_le_mul_of_nonneg_left ?_ hKf.le
    have a1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 2 * |Cf| by positivity)
    have a2 := mul_le_mul_of_nonneg_left r2 (abs_nonneg Ctl)
    linarith
  rw [mul_assoc (1 + _)]
  exact supp_num rfl he1 (abs_nonneg _) hsK (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)) (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
    (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJm _) hKf.le (abs_nonneg _) (abs_nonneg _) hCf

/-- The conclusion of `forms_change` ((14.34)) with its constants. -/
def FormsHyp (cstar A c₀f Cf J₀f : ℝ) : Prop :=
  ∀ J : ℝ, J₀f ≤ J → 2 ≤ J →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n' : ℕ), IsCubeOfSide Λ n' →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒢 : Finpartition Λ), H.IsHermitian →
    ∀ (E : ℝ) (g g₁ : Λ → ℂ) (μ : ℝ), |E| ≤ A →
      let S := walkMatrix c Λ
      let s := timeOf J
      let τ := tauOf J
      let 𝒬 := cellAverage 𝒢
      let z₀ : ℂ := ⟨E, J ^ (-10 : ℝ)⟩
      let G := shiftedResolvent H S s (E : ℂ) g
      let G₁ := shiftedResolvent H S s z₀ g₁
      let T' := pairT 𝒬 s z₀ (conj z₀) (scStieltjes z₀) (conj (scStieltjes z₀)) g₁ (fun x => conj (g₁ x))
      IsPositiveBranch H S s E g → IsUpperSolution H S s z₀ g₁ →
      (∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ)) → (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ c₀f) →
      matOpNorm (twoRes G₁ G₁ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ) → ‖realT 𝒬 s E g - 1‖ ≤ 1 / 2 → ‖T' - 1‖ ≤ 1 / 2 →
      τ * matOpNorm (twoRes G Gᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 24 →
      τ * J ^ (-5 : ℝ) ≤ 1 / 24 →
      τ * matOpNorm (twoRes G G - walkKernel S s (mscBoundary E) (mscBoundary E)) ≤ μ →
      μ * (16 / (4 - A ^ 2)) ≤ 1 / 2 →
      matOpNorm (transfer S τ (twoRes G₁ G₁ᴴ) - transfer S τ (twoRes G Gᴴ)) +
        matOpNorm (comparisonC T' (transfer S τ (twoRes G₁ G₁ᴴ)) - realC S 𝒬 s E g G) +
        matOpNorm (formU S τ T' - realU S 𝒬 s E g) ≤ Cf * J ^ (-6 : ℝ)

/-- **(14.34) on one cube**, from the data at `z₀` and at `E`. -/
lemma forms_one {cstar A c₀f Cf J₀f : ℝ} (hFC : FormsHyp cstar A c₀f Cf J₀f) {J E εa r v₀ : ℝ} (hJ₀ : J₀f ≤ J)
    (hJ2 : 2 ≤ J) {Λ : Finset (Fin 3 → ℤ)} {n' : ℕ} (hcube : IsCubeOfSide Λ n') {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {M : ℕ} (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (𝒢 : Finpartition Λ) (hH : H.IsHermitian) (g g₁ : Λ → ℂ) (hEA : |E| ≤ A) (hA : A < 2)
    (hv₀ : v₀ = √(4 - A ^ 2) / 4) (hm₀ : v₀ ≤ (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩).im) (hr0 : 0 ≤ r) (hr : r ≤ εa)
    (hεa96 : εa ≤ 1 / 96) (hεaA : εa ≤ (4 - A ^ 2) / 64) (hεav : εa ≤ v₀ / 16) (hεac : εa ≤ c₀f / 2)
    (hsm : J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ min (v₀ / 2) (c₀f / 4))
    (hτ5 : tauOf J * J ^ (-5 : ℝ) ≤ 1 / 24)
    (hg : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g)
    (hup : IsUpperSolution H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
    (hδ : ∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ))
    (h6 : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g₁ (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) ≤ r)
    (hX : matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ -
      twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ) ≤ J ^ (-5 : ℝ))
    (hconj : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ -
      walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ 5 * εa / 4)
    (hpp : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
      walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ 5 * εa / 4) :
    matOpNorm (comparisonC (pairT (cellAverage 𝒢) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (conj ⟨E, J ^ (-10 : ℝ)⟩)
        (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)) g₁ (fun x => conj (g₁ x)))
        (transfer (walkMatrix c Λ) (tauOf J)
          (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ)) -
        realC (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) +
      matOpNorm (formU (walkMatrix c Λ) (tauOf J) (pairT (cellAverage 𝒢) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩
          (conj ⟨E, J ^ (-10 : ℝ)⟩) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)) g₁
          (fun x => conj (g₁ x))) - realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g) ≤ |Cf| * J ^ (-6 : ℝ) ∧
    ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ 1 / 2 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hs1 : timeOf J < 1 := by have := one_sub_timeOf J; have : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _; linarith
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have h7 : 0 ≤ J ^ (-7 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hvA := (QD.Lib.RealFactors.msc_im_lower hEA hA).1
  have hv0 : 0 < v₀ := by rw [hv₀]; linarith
  have hm0 : 0 < (scStieltjes (⟨E, J ^ (-10 : ℝ)⟩ : ℂ)).im := lt_of_lt_of_le hv0 hm₀
  have hsm1 := hsm.trans (min_le_left _ _)
  have hsm2 := hsm.trans (min_le_right _ _)
  have hμ : 5 * εa / 4 * (16 / (4 - A ^ 2)) ≤ 1 / 2 := by
    have h4A : 0 < 4 - A ^ 2 := by
      by_contra h; push Not at h
      rw [Real.sqrt_eq_zero'.2 h] at hvA; norm_num at hvA
    rw [mul_div_assoc', div_le_iff₀ h4A]; linarith
  obtain ⟨hrmsg, hT⟩ := rms_E 𝒢 hs1 hEA hA hη0 hη1 h7 hr0 h6 (fun x => by rw [norm_sub_rev]; exact hδ x)
    (by rw [← hv₀]; linarith)
  have hT' : ‖pairT (cellAverage 𝒢) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ (conj ⟨E, J ^ (-10 : ℝ)⟩)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)) g₁ (fun x => conj (g₁ x)) - 1‖ ≤ 1 / 2 :=
    (norm_pairT_conj_sub_one_le 𝒢 hs1 hη0.le hm0 g₁ hr0 h6).trans (by rw [div_le_iff₀ hm0]; linarith)
  have hF := hFC J hJ₀ hJ2 Λ n' hcube c hc hdeg M H 𝒢 hH E g g₁ (5 * εa / 4) hEA hg hup hδ
    (fun Q hQ => (hrmsg Q hQ).trans (by linarith)) hX hT hT' (hconj.trans (by linarith)) hτ5 hpp hμ
  exact ⟨last_two hF |>.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hJ0.le _)), hT⟩

/-- **(14.37) on the full cube.** -/
theorem supp_full (hVar : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {A c₀f Cf J₀f Kf : ℝ} (hKf : 0 < Kf)
    (hFC : FormsHyp cstar A c₀f Cf J₀f)
    (hFloor : ∀ (a : Fin 3 → ℤ) (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), Λ = cube a n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ J ρ : ℝ, 1 ≤ J → J ≤ ρ → 8 * ρ ≤ n →
      ∀ T : Matrix Λ Λ ℂ, (∀ x y, (T x y).im = 0) → matOpNorm (T - 1) ≤ 1 / 2 →
      ∀ f : Λ → ℝ, IsSupportedInBox ρ f →
        ∑ x, f x ^ 2 ≤ Kf * (ρ / J) ^ 2 *
          ((fun x => (f x : ℂ)) ⬝ᵥ (formU (walkMatrix c Λ) (tauOf J) T *ᵥ fun x => (f x : ℂ))).re)
    {M : ℕ} {a₀ : Fin 3 → ℤ} {n m : ℕ} [Nonempty (cube a₀ n)] (hk : m ≤ n) (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J Jm E εa εc Ccor Ctl Cfull eB a' v₀ : ℝ} (hJ₀ : J₀f ≤ J) (hJ2 : 2 ≤ J) (hJm : 0 ≤ Jm) (hEA : |E| ≤ A)
    (hA : A < 2) (hv₀ : v₀ = √(4 - A ^ 2) / 4) (hm₀ : v₀ ≤ (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩).im)
    (hεa96 : εa ≤ 1 / 96) (hεaA : εa ≤ (4 - A ^ 2) / 64) (hεav : εa ≤ v₀ / 16) (hεac : εa ≤ c₀f / 2)
    (hεc : εc ≤ εa / 40) (hεc0 : 0 ≤ εc)
    (hsm : J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ min (v₀ / 2) (c₀f / 4))
    (ha' : a' ≤ v₀) (heB : 0 ≤ eB) (he1 : eB + |Ccor| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ)) ≤ 1)
    (hτ5 : tauOf J * J ^ (-5 : ℝ) ≤ 1 / 24) (h8n : 8 * J ^ (1.05 : ℝ) ≤ n) (hℓ : 0 < ellOf J)
    (hℓm : (ellOf Jm : ℝ) ≤ ellOf J) (hCf : |Ccor| + 2 * Kf * (|Ctl| + 2 * |Cf| + 2) + 1 ≤ Cfull)
    (𝒢 : Finpartition (cube a₀ n)) (𝒢s : ∀ x : Fin 3 → ℤ, Finpartition (inwardSubcube a₀ n x m))
    (h𝒢s : ∀ x ∈ cube a₀ n, IsGridOfLevel (ellOf J) _ (𝒢s x))
    (H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (hH : H.IsHermitian) (g g₁ : cube a₀ n → ℂ)
    (Hs V : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (hHs : ∀ x, (Hs x).IsHermitian) (gE g' gt : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hg : IsPositiveBranch H (walkMatrix c (cube a₀ n)) (timeOf J) E g)
    (hup : IsUpperSolution H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
    (st1 : ∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ))
    (h6 : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g₁ (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) ≤ εa)
    (hX₃ : matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ -
      twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ) ≤ J ^ (-5 : ℝ))
    (hconj : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ 5 * εa / 4)
    (hppμ : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g) -
      walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ 5 * εa / 4)
    (hgE : ∀ x, IsPositiveBranch (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) E (gE x))
    (hup' : ∀ x, IsUpperSolution (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
      ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
    (hg'7 : ∀ x y, ‖g' x y - gE x y‖ ≤ J ^ (-7 : ℝ))
    (hrms : ∀ x : cube a₀ n, ∀ Q ∈ (𝒢s x.1).parts,
      rmsDeviation Q (g' x) (scStieltjes ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I)) ≤ 3 * εc)
    (hds : ∀ x : cube a₀ n, matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) (g' x))ᴴ -
      twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))ᴴ) ≤
      J ^ (-5 : ℝ))
    (hXsE : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))ᴴ -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤
        2 * εc)
    (hXppE : ∀ x : cube a₀ n, tauOf J * matOpNorm
      (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x))
        (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x)) -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ 2 * εc)
    (hsh : ∀ x : cube a₀ n,
      matOpNorm (realC (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gE x)
          (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gE x)) -
        realC (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x)
          (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x))) +
        matOpNorm (realU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gE x) -
          realU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x)) ≤
      Ctl * J ^ (-0.35 : ℝ))
    (hrel : ∀ x : cube a₀ n,
      relNorm (realU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x))
        (realC (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x)
          (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x)) -
          realU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x)) ≤
        ENNReal.ofReal (eB + Ccor * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ))))
    (hrmst : ∀ x : cube a₀ n, ∀ Q ⊆ inwardSubcube a₀ n x.1 m, IsBoxWithSidesAtLeast (ellOf Jm) Q →
      rmsDeviation Q (gt x) (mscBoundary E) ≤ a')
    (hagr : let z₀ : ℂ := ⟨E, J ^ (-10 : ℝ)⟩
      let T' := pairT (cellAverage 𝒢) (timeOf J) z₀ (conj z₀) (scStieltjes z₀) (conj (scStieltjes z₀)) g₁
        (fun w => conj (g₁ w))
      let T₂ := fun x : cube a₀ n => pairT (cellAverage (𝒢s x.1)) (timeOf J) z₀ (conj z₀) (scStieltjes z₀)
        (conj (scStieltjes z₀)) (g' x) (fun w => conj (g' x w))
      ∀ x : cube a₀ n,
        Agr (inwardSubcube_subset x.1 hk) x.1 (2 * J ^ (1.05 : ℝ)) (J ^ (-1 : ℝ))
          (comparisonC T' (transfer (walkMatrix c (cube a₀ n)) (tauOf J)
            (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) z₀ g₁)
              (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) z₀ g₁)ᴴ)))
          (comparisonC (T₂ x) (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J)
            (twoRes (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) z₀ (g' x))
              (shiftedResolvent (Hs x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) z₀ (g' x))ᴴ))) ∧
        Agr (inwardSubcube_subset x.1 hk) x.1 (2 * J ^ (1.05 : ℝ)) (J ^ (-1 : ℝ))
          (formU (walkMatrix c (cube a₀ n)) (tauOf J) T')
          (formU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (tauOf J) (T₂ x))) :
    ∀ f : cube a₀ n → ℝ, IsSupportedInBox (J ^ (1.05 : ℝ)) f →
      ‖(fun x => (f x : ℂ)) ⬝ᵥ ((realC (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g
          (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g) -
          realU (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g) *ᵥ fun x => (f x : ℂ))‖ ≤
        (eB + Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ))) *
          ((fun x => (f x : ℂ)) ⬝ᵥ (realU (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g *ᵥ
            fun x => (f x : ℂ))).re := by
  intro f hf
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hs1 : timeOf J < 1 := by have := one_sub_timeOf J; have : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _; linarith
  have hvA := (QD.Lib.RealFactors.msc_im_lower hEA hA).1
  have hv0 : 0 < v₀ := by rw [hv₀]; linarith
  simp only [upper_eq] at hup' hrms hds
  -- (14.34) on the full cube and on every subcube
  have hX₃' : matOpNorm (twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ -
      twoRes (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) (timeOf J) (E : ℂ) g)ᴴ) ≤ J ^ (-5 : ℝ) := by
    rw [QD.Lib.Moment.matOpNorm_eq_norm, norm_sub_rev, ← QD.Lib.Moment.matOpNorm_eq_norm]; exact hX₃
  obtain ⟨hF1, hT⟩ := forms_one hFC hJ₀ hJ2 ⟨a₀, rfl⟩ hc hdeg H 𝒢 hH g g₁ hEA hA hv₀ hm₀ (by linarith) le_rfl
    hεa96 hεaA hεav hεac hsm hτ5 hg hup st1 h6 hX₃' hconj hppμ
  have hF2 := fun x : cube a₀ n => (forms_one hFC hJ₀ hJ2 (isCubeOfSide_inwardSubcube a₀ n x.1 m) hc hdeg (Hs x)
    (𝒢s x.1) (hHs x) (gE x) (g' x) hEA hA hv₀ hm₀ (by linarith) (by linarith) hεa96 hεaA hεav hεac hsm hτ5 (hgE x)
    (hup' x) (hg'7 x) (hrms x) (hds x) ((hXsE x).trans (by linarith)) ((hXppE x).trans (by linarith))).1
  -- the corrected branches
  have hU₂ : ∀ x : cube a₀ n, (realU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E
      (gt x)).PosSemidef := fun x => by
    refine realU_posSemidef hVar hc0 hc1 (QD.Lib.CubeBox.isBox_of_isCubeOfSide (isCubeOfSide_inwardSubcube a₀ n x.1 m) hm1)
      hc hdeg (𝒢s x.1) hs1 (gt x) ?_
    refine (QD.Lib.RealFactors.norm_realT_sub_one_le (𝒢s x.1) hs1 hEA hA (le_max_right a' 0) (fun Q hQ => ?_)).trans ?_
    · obtain ⟨lo, hi, h1, h2, h3⟩ := QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ (h𝒢s x.1 x.2) hQ
      exact (hrmst x Q ((𝒢s x.1).le hQ) ⟨lo, hi, h1, h2, fun i => hℓm.trans (h3 i)⟩).trans (le_max_left _ _)
    · have hv := (QD.Lib.RealFactors.msc_im_lower hEA hA).1
      rw [div_le_iff₀ hv]
      have : max a' 0 ≤ v₀ := max_le ha' hv0.le
      linarith
  have hrel' : ∀ x : cube a₀ n,
      relNorm (realU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x))
        (realC (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x)
          (shiftedResolvent (Hs x - V x) (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (E : ℂ) (gt x)) -
          realU (walkMatrix c (inwardSubcube a₀ n x.1 m)) (cellAverage (𝒢s x.1)) (timeOf J) E (gt x)) ≤
        ENNReal.ofReal (eB + |Ccor| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ))) := fun x =>
    (hrel x).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ) := add_nonneg (Real.rpow_nonneg hJm _) (Real.rpow_nonneg hJ0.le _)
      nlinarith [le_abs_self Ccor]))
  -- the floor
  have hq : (realU (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g).PosSemidef :=
    realU_posSemidef hVar hc0 hc1 (QD.Lib.CubeBox.isBox_of_isCubeOfSide ⟨a₀, rfl⟩ hn1) hc hdeg 𝒢 hs1 g hT
  have eU : realU (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g =
      formU (walkMatrix c (cube a₀ n)) (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g) := by
    rw [realU, one_sub_timeOf]
  have h105 : J ≤ J ^ (1.05 : ℝ) := by
    calc J = J ^ (1 : ℝ) := (Real.rpow_one J).symm
      _ ≤ J ^ (1.05 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hK : ∀ f : cube a₀ n → ℝ, IsSupportedInBox (J ^ (1.05 : ℝ)) f →
      ∑ x, f x ^ 2 ≤ Kf * (J ^ (1.05 : ℝ) / J) ^ 2 * ((fun x => (f x : ℂ)) ⬝ᵥ
        (realU (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g *ᵥ fun x => (f x : ℂ))).re := fun f hf => by
    rw [eU]
    exact hFloor a₀ n (cube a₀ n) rfl c hc hdeg J _ hJ1 h105 h8n _ (QD.Lib.RealFactors.realT_im_eq_zero 𝒢 _ E g)
      (by rw [QD.Lib.Moment.matOpNorm_eq_norm]; exact hT.trans (by norm_num)) f hf
  have heS0 : 0 ≤ eB + |Ccor| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ)) := by
    have : 0 ≤ Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ) := add_nonneg (Real.rpow_nonneg hJm _) (Real.rpow_nonneg hJ0.le _)
    positivity
  have hmain := supp_all (fun x : cube a₀ n => inwardSubcube a₀ n x.1 m) (fun x => inwardSubcube_subset x.1 hk)
    _ _ _ _ _ _ (κ₁ := |Cf| * J ^ (-6 : ℝ)) (κ₂ := |Cf| * J ^ (-6 : ℝ)) (κt := |Ctl| * J ^ (-0.35 : ℝ))
    hF1 hF2
    (fun x => (hsh x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hJ0.le _)))
    (fun x => (hagr x).1) (fun x => (hagr x).2) heS0 (by positivity) hU₂ hrel' hq hK f hf
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact supp_tail hJ2 hJm hKf he1 hCf
  · have h1 := hK f hf
    have h0 : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hKp : 0 < Kf * (J ^ (1.05 : ℝ) / J) ^ 2 := by positivity
    by_contra h
    push Not at h
    have : Kf * (J ^ (1.05 : ℝ) / J) ^ 2 * ((fun x => (f x : ℂ)) ⬝ᵥ
        (realU (walkMatrix c (cube a₀ n)) (cellAverage 𝒢) (timeOf J) E g *ᵥ fun x => (f x : ℂ))).re < 0 :=
      mul_neg_of_pos_of_neg hKp h
    linarith

end QD.M9Full
