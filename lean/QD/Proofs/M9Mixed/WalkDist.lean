module

public import QD.Proofs.M9Mixed.Distance
public import QD.Proofs.M9Mixed.Near
public import QD.Statements.M1.M1Exit
public import QD.Statements.M1.M1Variational
public import QD.Lib.GridBoxCells
public import QD.Lib.ExcessLipschitz
public import QD.Lib.RealFactors
public import QD.Lib.SmoothCompare
public import QD.Lib.Semicircle

/-!
# The distance from the walk at the nearby parameters (Lemma 14.23)

Lemma 5.11 and the form comparison bound `𝒞⁰ - ℰ`; the cell root mean squares of `v - v_*` come from the bound `𝖺` of
the event at `E` and the comparisons `J^{-7}`; Lemma 5.17 turns the bound for `𝒞 - Φ^Δ` into the distance.
-/

public section

open scoped Matrix ENNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Mixed

open QD.Lib QD.Lib.RelNormForms

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The bound `𝒞⁰ - ℰ` from the event's error bounds at `E`. -/
lemma real_form_near (h2 : QD.M1Variational.Stmt) {cstar A : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (hA : A < 2) (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (𝒢 : Finpartition Λ) {J E a e ρ : ℝ} (hJ : 1 < J) (hE : |E| ≤ A) {g : Λ → ℂ} {C₀ : Matrix Λ Λ ℂ}
    (ha : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a) (haρ : a ≤ ρ) (he : e ≤ ρ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 14 / (1 + 1 / (√(4 - A ^ 2) / 2)))
    (hrel : relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)
      (C₀ - realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g) ≤ ENNReal.ofReal e)
    (f w : Λ → ℂ) :
    ‖star f ⬝ᵥ ((C₀ - energyForm (walkMatrix c Λ) (tauOf J) 0) *ᵥ w)‖ ≤
      7 * (1 + 1 / (√(4 - A ^ 2) / 2)) * ρ * formLen (energyForm (walkMatrix c Λ) (tauOf J) 0) f *
        formLen (energyForm (walkMatrix c Λ) (tauOf J) 0) w := by
  have hJ0 : 0 < J := by linarith
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  set κ := √(4 - A ^ 2) / 2 with hκ
  have hκ0 : 0 < κ := (QD.Lib.RealFactors.msc_im_lower hE hA).1
  set S := walkMatrix c Λ with hS
  have hwalk : QD.Lib.Smooth.IsWalk S := QD.Lib.Smooth.isWalk_walkMatrix c hc0 hdeg
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hs : timeOf J < 1 := by
    have e1 : timeOf J = 1 - tauOf J := rfl
    linarith
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel _ _
  set T := realT (cellAverage 𝒢) (timeOf J) E g with hT
  set ε := max (max e (a / κ)) 0 with hε
  have hε0 : 0 ≤ ε := le_max_right _ _
  have hερ : ε ≤ (1 + 1 / κ) * ρ := by
    have h1 : 0 ≤ 1 / κ := by positivity
    have e1 : (1 + 1 / κ) * ρ = ρ + ρ / κ := by ring
    have h2 : a / κ ≤ ρ / κ := div_le_div_of_nonneg_right haρ hκ0.le
    have h3 : 0 ≤ ρ / κ := div_nonneg hρ0 hκ0.le
    rw [e1]
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hε14 : ε ≤ 1 / 14 := by
    refine hερ.trans ?_
    have h1 : 0 < 1 + 1 / κ := by positivity
    rw [mul_comm]
    exact (le_div_iff₀ h1).1 hρ
  have hTn : ‖T - 1‖ ≤ ε := by
    have h := QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 (r := max a 0) (g := g) hs hE hA (le_max_right _ _)
      (fun Q hQ => (ha Q hQ).trans (le_max_left _ _))
    refine h.trans ?_
    rw [← hκ, div_le_iff₀ hκ0]
    have h1 : a / κ ≤ ε := (le_max_right _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ hκ0] at h1
    exact max_le h1 (mul_nonneg hε0 hκ0.le)
  have hTu : IsUnit T := by
    have h := isUnit_one_sub_of_norm_lt_one (x := 1 - T) (by rw [norm_sub_rev]; linarith)
    rwa [sub_sub_cancel] at h
  have hre : ∀ x y, (T x y).im = 0 := QD.Lib.RealFactors.realT_im_eq_zero 𝒢 _ _ _
  obtain ⟨-, h⟩ := h2 cstar hcs hcs' Λ hΛ c hc hdeg (tauOf J) hτ
  obtain ⟨-, hU, -, -, -, -, hup, hlow⟩ := h T hre hTu
  have hUr : realU S (cellAverage 𝒢) (timeOf J) E g = refU S (tauOf J) T := by
    rw [realU, hst]
    exact hU.symm
  have hℰ := QD.Lib.Smooth.energyForm_eq_phi hwalk hJ0
  rw [← hS, hℰ, QD.Lib.BranchRegularity.matOpNorm_eq_norm] at hup hlow
  have hr : relNorm (refU S (tauOf J) T) (C₀ - refU S (tauOf J) T) ≤ ENNReal.ofReal ε := by
    rw [← hUr]
    exact hrel.trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _)))
  rw [hℰ]
  refine (QD.Lib.Smooth.form_bound hwalk J hup hlow hε0 hε14 hTn hr f w).trans ?_
  have h7 : 7 * ε ≤ 7 * (1 + 1 / κ) * ρ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hερ (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 (formLen_nonneg _ _)) (formLen_nonneg _ _)

/-- The cell root mean squares of `v - v_*` at the nearby parameters. -/
lemma cell_rms_near {𝒢 : Finpartition Λ} {ℓ : ℕ} (hℓ : 0 < ℓ) (hgrid : IsGridOfLevel ℓ Λ 𝒢) {a δ : ℝ} (hδ : 0 ≤ δ)
    {g v : Λ → ℂ} {m vs : ℂ} (ha : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ℓ : ℝ) Q → rmsDeviation Q g m ≤ a)
    (hv : ∀ x, ‖v x - vs‖ ≤ ‖g x - m‖ + δ) :
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g m ≤ a) ∧
      ∀ Q ∈ 𝒢.parts, boxMean Q (fun x => ‖v x - vs‖ ^ 2) ≤ (max a 0 + δ) ^ 2 := by
  have hcell : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g m ≤ a := fun Q hQ =>
    ha Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ hgrid hQ)
  refine ⟨hcell, fun Q hQ => ?_⟩
  have h1 : rmsDeviation Q v vs ≤ max a 0 + δ := by
    rw [QD.Lib.ExcessLipschitz.rmsDeviation_eq]
    refine (QD.Lib.ExcessLipschitz.meanNorm_le one_le_two Q hδ (fun x => norm_nonneg _) (fun x => norm_nonneg _)
      hv).trans (add_le_add ?_ le_rfl)
    rw [← QD.Lib.ExcessLipschitz.rmsDeviation_eq]
    exact (hcell Q hQ).trans (le_max_left _ _)
  exact (Real.sqrt_le_left (add_nonneg (le_max_right _ _) hδ)).1 h1

/-- `v - v_*` from the trace fields. -/
lemma norm_traceGap_sub_le {g₁ g₂ g : Λ → ℂ} {m₁ m₂ m : ℂ} {d₁ d₂ : ℝ} (x : Λ) (h₁ : ‖g₁ x - g x‖ ≤ d₁)
    (h₂ : ‖g₂ x - g x‖ ≤ d₁) (k₁ : ‖m₁ - m‖ ≤ d₂) (k₂ : ‖m₂ - m‖ ≤ d₂) :
    ‖traceGap g₁ (fun y => conj (g₂ y)) x - vStarPair m₁ (conj m₂)‖ ≤ ‖g x - m‖ + (d₁ + d₂) := by
  have part : ∀ (f : Λ → ℂ) (n : ℂ), ‖f x - g x‖ ≤ d₁ → ‖n - m‖ ≤ d₂ → ‖f x - n‖ ≤ ‖g x - m‖ + (d₁ + d₂) := by
    intro f n hf hn
    have e : f x - n = (f x - g x) + (g x - m) - (n - m) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith
  have e : traceGap g₁ (fun y => conj (g₂ y)) x - vStarPair m₁ (conj m₂) =
      ((g₁ x - m₁) - conj (g₂ x - m₂)) / (2 * Complex.I) := by
    simp only [traceGap, vStarPair, map_sub]
    ring
  have h2 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [e, norm_div, h2, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  have p1 := part g₁ m₁ h₁ k₁
  have p2 := part g₂ m₂ h₂ k₂
  linarith

/-- The parameter `Δ = (z₁ - \bar z₂)/(2i)` of an opposite pair at the height `η` near `E`. -/
lemma specGap_near {E η δ : ℝ} {z₁ z₂ : ℂ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) (hη : 0 < η) (hηδ : η ≤ δ)
    (r₁ : |z₁.re - E| ≤ δ) (r₂ : |z₂.re - E| ≤ δ) :
    (specGap z₁ (conj z₂)).re = η ∧ 0 < ‖specGap z₁ (conj z₂)‖ ∧ ‖specGap z₁ (conj z₂)‖ ≤ 2 * δ := by
  have e : specGap z₁ (conj z₂) = ⟨η, -(z₁.re - z₂.re) / 2⟩ := by
    have h : (⟨η, -(z₁.re - z₂.re) / 2⟩ : ℂ) * (2 * Complex.I) = z₁ - conj z₂ := by
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im, h₁, h₂]
        ring
    rw [specGap, ← h, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  have hre : (specGap z₁ (conj z₂)).re = η := by rw [e]
  have him : (specGap z₁ (conj z₂)).im = -(z₁.re - z₂.re) / 2 := by rw [e]
  refine ⟨hre, lt_of_lt_of_le (hre ▸ hη) (Complex.re_le_norm _), (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [hre, him, abs_of_pos hη, abs_div, abs_neg, abs_two]
  have h3 : |z₁.re - z₂.re| ≤ 2 * δ := by
    have e1 : z₁.re - z₂.re = (z₁.re - E) - (z₂.re - E) := by ring
    rw [e1]
    exact (abs_sub _ _).trans (by linarith)
  linarith

/-- The powers of `J` entering the distance. -/
lemma dist_powers {J cv c₀ : ℝ} (hJ : 1000 ≤ J) (hcv : 0 < cv) (hJc : 8 / cv ≤ J) (hc₀ : 0 < c₀)
    (hJ₀ : 4 / c₀ ≤ J) :
    J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / cv ≤ J⁻¹ ∧ 2 * J ^ (-10 : ℝ) ≤ tauOf J ∧
      2 * J ^ (-10 : ℝ) / cv ≤ tauOf J / 4 ∧ 4 * (2 * J ^ (-10 : ℝ) / cv) / tauOf J ≤ J⁻¹ ∧
      2 * J ^ (-10 : ℝ) ≤ c₀ * tauOf J := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h10 : J ^ (-10 : ℝ) = (J ^ 10)⁻¹ := by rw [Real.rpow_neg hJ0.le]; norm_cast
  have h7 : J ^ (-7 : ℝ) = (J ^ 7)⁻¹ := by rw [Real.rpow_neg hJ0.le]; norm_cast
  have h2 : tauOf J = (J ^ 2)⁻¹ := by rw [tauOf, Real.rpow_neg hJ0.le, Real.rpow_two]
  have hcvJ : 8 ≤ J * cv := by rwa [div_le_iff₀ hcv] at hJc
  have hc0J : 4 ≤ J * c₀ := by rwa [div_le_iff₀ hc₀] at hJ₀
  have p6 : J ≤ J ^ 6 := le_self_pow₀ hJ1 (by norm_num)
  have p7 : J ≤ J ^ 7 := le_self_pow₀ hJ1 (by norm_num)
  have p8 : J ≤ J ^ 8 := le_self_pow₀ hJ1 (by norm_num)
  have q8 : 8 ≤ J ^ 8 * cv := hcvJ.trans (mul_le_mul_of_nonneg_right p8 hcv.le)
  have r8 : 4 ≤ J ^ 8 * c₀ := hc0J.trans (mul_le_mul_of_nonneg_right p8 hc₀.le)
  rw [h10, h7, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (J ^ 7)⁻¹ + (J ^ 10)⁻¹ / cv = J⁻¹ * ((J ^ 6)⁻¹ + (J ^ 8 * cv)⁻¹ * J⁻¹) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (inv_nonneg.2 hJ0.le) ?_
    have a1 : (J ^ 6)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith)
    have a2 : (J ^ 8 * cv)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith)
    have a3 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1
    have a4 := mul_le_mul a2 a3 (inv_nonneg.2 hJ0.le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  · have e : 2 * (J ^ 10)⁻¹ = (J ^ 2)⁻¹ * (2 / J ^ 8) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg hJ0.le _)) ?_
    rw [div_le_one (pow_pos hJ0 _)]
    linarith
  · have e : 2 * (J ^ 10)⁻¹ / cv = (J ^ 2)⁻¹ / 4 * (8 / (J ^ 8 * cv)) := by
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right (div_nonneg (inv_nonneg.2 (pow_nonneg hJ0.le _)) (by norm_num)) ?_
    rw [div_le_one (mul_pos (pow_pos hJ0 _) hcv)]
    exact q8
  · have e : 4 * (2 * (J ^ 10)⁻¹ / cv) / (J ^ 2)⁻¹ = J⁻¹ * (8 / (J ^ 7 * cv)) := by
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right (inv_nonneg.2 hJ0.le) ?_
    rw [div_le_one (mul_pos (pow_pos hJ0 _) hcv)]
    exact hcvJ.trans (mul_le_mul_of_nonneg_right p7 hcv.le)
  · have e : 2 * (J ^ 10)⁻¹ = c₀ * (J ^ 2)⁻¹ * (2 / (J ^ 8 * c₀)) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg hc₀.le (inv_nonneg.2 (pow_nonneg hJ0.le _))) ?_
    rw [div_le_one (mul_pos (pow_pos hJ0 _) hc₀)]
    linarith

/-- **The distance from the walk at a pair of nearby parameters.** -/
lemma walk_near (h1 : QD.M1Exit.Stmt) (h2 : QD.M1Variational.Stmt) {cstar A : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (h0A : 0 ≤ A) (hA : A < 2) (C₁ : ℝ) :
    ∃ K ρ₀ J₁ : ℝ, 0 < K ∧ 0 < ρ₀ ∧ 1000 ≤ J₁ ∧
      ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (𝒢 : Finpartition Λ) (J ρ : ℝ), J₁ ≤ J → J⁻¹ ≤ ρ → ρ ≤ ρ₀ → IsGridOfLevel (ellOf J) Λ 𝒢 →
      ∀ (E a e η : ℝ), |E| ≤ A → a ≤ ρ → e ≤ ρ → 0 < η → η ≤ J ^ (-10 : ℝ) →
      ∀ (g : Λ → ℂ),
        (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf J : ℝ) Q → rmsDeviation Q g (mscBoundary E) ≤ a) →
      ∀ (z₁ z₂ : ℂ), z₁.im = η → z₂.im = η → |z₁.re| ≤ A → |z₂.re| ≤ A → |z₁.re - E| ≤ J ^ (-10 : ℝ) →
        |z₂.re - E| ≤ J ^ (-10 : ℝ) →
      ∀ (g₁ g₂ : Λ → ℂ), (∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ)) → (∀ x, ‖g₂ x - g x‖ ≤ J ^ (-7 : ℝ)) →
      ∀ (X C₀ : Matrix Λ Λ ℂ),
        WardPair (walkMatrix c Λ) (tauOf J) (specGap z₁ (conj z₂)) (traceGap g₁ (fun x => conj (g₂ x))) X →
        IsUnit (1 + (tauOf J : ℂ) • (X * (1 - cplx (walkMatrix c Λ)))) →
        relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g)
          (C₀ - realU (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) E g) ≤ ENNReal.ofReal e →
        relNorm (energyForm (walkMatrix c Λ) (tauOf J) 0)
          (comparisonC (pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) g₁
              (fun x => conj (g₂ x))) (transfer (walkMatrix c Λ) (tauOf J) X) -
            alphaTau (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
              Matrix.diagonal ((pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂))
                g₁ (fun x => conj (g₂ x)))ᵀ *ᵥ fun _ => 1) - C₀) ≤
          ENNReal.ofReal (C₁ * J ^ (-4 : ℝ)) →
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂))
          g₁ (fun x => conj (g₂ x)) X ≤ ENNReal.ofReal (K * ρ) := by
  obtain ⟨c₀, Cx, hc₀, hCx, hex⟩ := h1 cstar hcs hcs' (-A) A (by linarith) (by linarith) hA
  set κ := √(4 - A ^ 2) / 2 with hκ
  have hκ0 : 0 < κ := div_pos (Real.sqrt_pos.2 (by nlinarith)) two_pos
  have hcv := cv_pos h0A hA
  set K₀ := |C₁| + 7 * (1 + 1 / κ) + 1 + 4 / cv A ^ 2 with hK₀
  have hK₀0 : 0 < K₀ := by
    have := abs_nonneg C₁
    have : 0 ≤ 1 / κ := by positivity
    have : 0 ≤ 4 / cv A ^ 2 := by positivity
    linarith
  have hK : 0 < K₀ + 2 / cv A := add_pos hK₀0 (div_pos two_pos hcv)
  set ρ₀ := min (min (1 / 14 / (1 + 1 / κ)) (c₀ / (K₀ + 2 / cv A))) (cv A / 4) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min (lt_min (by positivity) (div_pos hc₀ hK)) (by positivity)
  refine ⟨Cx * (K₀ + 2 / cv A), ρ₀, max (max 1000 (8 / cv A)) (4 / c₀), mul_pos hCx hK, hρ₀0,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 J ρ hJ hJρ hρ hgrid E a e η hE ha he hη0 hη g hrms z₁ z₂ i₁ i₂ b₁ b₂ r₁ r₂ g₁ g₂ d₁ d₂ X C₀
    hward hunit hreal hcent
  have hJ1000 : 1000 ≤ J := ((le_max_left _ _).trans (le_max_left _ _)).trans hJ
  have hJcv : 8 / cv A ≤ J := ((le_max_right _ _).trans (le_max_left _ _)).trans hJ
  have hJc₀ : 4 / c₀ ≤ J := (le_max_right _ _).trans hJ
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  obtain ⟨w1, w2, w3, w4, w5⟩ := dist_powers hJ1000 hcv hJcv hc₀ hJc₀
  have hρ0 : 0 ≤ ρ := (inv_nonneg.2 hJ0.le).trans hJρ
  have hρ1 : ρ ≤ 1 / 14 / (1 + 1 / κ) := hρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ c₀ / (K₀ + 2 / cv A) := hρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h10 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have h100 : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hz₁ : 0 < z₁.im := i₁ ▸ hη0
  have hz₂ : 0 < z₂.im := i₂ ▸ hη0
  have hz₁1 : z₁.im ≤ 1 := i₁ ▸ hη.trans h10
  have hz₂1 : z₂.im ≤ 1 := i₂ ▸ hη.trans h10
  have n₁ := msc_near hA hE b₁ hz₁ hz₁1
  have n₂ := msc_near hA hE b₂ hz₂ hz₂1
  have k₁ := msc_near_le h0A hA hE b₁ hz₁ hz₁1 r₁ (i₁ ▸ hη)
  have k₂ := msc_near_le h0A hA hE b₂ hz₂ hz₂1 r₂ (i₂ ▸ hη)
  obtain ⟨g1, g2, g3⟩ := specGap_near i₁ i₂ hη0 hη r₁ r₂
  set m₁ := scStieltjes z₁ with hm₁
  set m₂ := scStieltjes z₂ with hm₂
  have hm₂c : scStieltjes (conj z₂) = conj m₂ := QD.Lib.Semicircle.scStieltjes_conj z₂
  rw [hm₂c] at hcent ⊢
  set Δ := specGap z₁ (conj z₂) with hΔ
  set vs := vStarPair m₁ (conj m₂) with hvsdef
  set v := traceGap g₁ (fun x => conj (g₂ x)) with hvdef
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel _ _
  have hpair : pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) m₁ (conj m₂) g₁ (fun x => conj (g₂ x)) =
      transformT (cellAverage 𝒢) (tauOf J) Δ vs v := by
    rw [pairT, hst]
  have hvs : cv A ≤ vs.re := by
    have e1 : vs.re = (m₁.im + m₂.im) / 2 := by
      have e2 : vs = ⟨(m₁.im + m₂.im) / 2, -(m₁.re - m₂.re) / 2⟩ := by
        have h : (⟨(m₁.im + m₂.im) / 2, -(m₁.re - m₂.re) / 2⟩ : ℂ) * (2 * Complex.I) = m₁ - conj m₂ := by
          apply Complex.ext
          · simp [Complex.mul_re]
          · simp [Complex.mul_im]
        rw [hvsdef, vStarPair, ← h, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      rw [e2]
    have a1 := n₁.2.1
    have a2 := n₂.2.1
    linarith
  have hvsn : cv A ≤ ‖vs‖ := hvs.trans (Complex.re_le_norm _)
  have hδn : ‖Δ / vs‖ ≤ 2 * J ^ (-10 : ℝ) / cv A := by
    rw [norm_div]
    exact div_le_div₀ (mul_nonneg zero_le_two h100) g3 hcv hvsn
  -- the cell root mean squares
  have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have h70 : 0 ≤ J ^ (-7 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hsum : 0 ≤ J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / cv A := add_nonneg h70 (div_nonneg h100 hcv.le)
  have hv : ∀ x, ‖v x - vs‖ ≤ ‖g x - mscBoundary E‖ + (J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / cv A) := fun x =>
    norm_traceGap_sub_le x (d₁ x) (d₂ x) k₁ k₂
  obtain ⟨hcellg, hcellv⟩ := cell_rms_near hℓ hgrid hsum hrms hv
  set r := max a 0 + (J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / cv A) with hr
  have hr0 : 0 ≤ r := add_nonneg (le_max_right _ _) hsum
  have hr2 : r ≤ 2 * ρ := by
    have h := max_le ha hρ0
    linarith
  have hreal' := real_form_near h2 hcs hcs' hA hΛ hc hdeg 𝒢 (J := J) (by linarith) hE hcellg ha he hρ0 hρ1 hreal
  rw [hpair] at hcent
  have hL : (1 - cplx (walkMatrix c Λ)).PosSemidef := by
    obtain ⟨-, -, -, -, -, hpsd, -⟩ :=
      QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (fun x j => hcs.le.trans (hc x j)) hdeg
    exact hpsd
  have hmain := relNorm_transfer_sub_mixed_le (S := walkMatrix c Λ) hL 𝒢 (τ := tauOf J) (c := cv A) (r := r)
    (k₁ := |C₁| * J ^ (-4 : ℝ)) (k₂ := 7 * (1 + 1 / κ) * ρ) (Δ := Δ) (vs := vs) (v := v) hτ hcv hr0
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hJ0.le _))
    (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (div_nonneg zero_le_one hκ0.le))) hρ0)
    (g1 ▸ hη0.le) g2 (g3.trans w2) hvs (hδn.trans w3) hcellv (transfer (walkMatrix c Λ) (tauOf J) X) C₀
    (hcent.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg hJ0.le _)))) hreal'
  obtain ⟨hTn, hrel⟩ := hmain
  set T := transformT (cellAverage 𝒢) (tauOf J) Δ vs v with hTdef
  -- the total is at most `K₀ ρ`
  have htot : |C₁| * J ^ (-4 : ℝ) + 7 * (1 + 1 / κ) * ρ + 4 * ‖Δ / vs‖ / tauOf J + 2 * r / cv A ^ 2 ≤ K₀ * ρ := by
    have t1 : J ^ (-4 : ℝ) ≤ ρ := by
      refine le_trans ?_ hJρ
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have t3 : 4 * ‖Δ / vs‖ / tauOf J ≤ ρ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδn (by norm_num)) hτ.le).trans (w4.trans hJρ)
    have t4 : 2 * r / cv A ^ 2 ≤ 4 / cv A ^ 2 * ρ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have t5 := mul_le_mul_of_nonneg_left t1 (abs_nonneg C₁)
    have e1 : K₀ * ρ = |C₁| * ρ + 7 * (1 + 1 / κ) * ρ + ρ + 4 / cv A ^ 2 * ρ := by
      rw [hK₀]
      ring
    rw [e1]
    linarith
  have hrelK := hrel.trans (ENNReal.ofReal_le_ofReal htot)
  have hTn' : matOpNorm (T - 1) ≤ 2 / cv A * ρ := by
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    refine hTn.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hr2 hcv.le
  have hsumle : relNorm (energyForm (walkMatrix c Λ) (tauOf J) ‖Δ‖)
      (comparisonC T (transfer (walkMatrix c Λ) (tauOf J) X) - mixedEnergy (walkMatrix c Λ) (tauOf J) Δ vs) +
        ENNReal.ofReal (matOpNorm (T - 1)) ≤ ENNReal.ofReal ((K₀ + 2 / cv A) * ρ) := by
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hK₀0.le hρ0) (mul_nonneg (div_nonneg two_pos.le hcv.le) hρ0)]
    exact add_le_add hrelK (ENNReal.ofReal_le_ofReal hTn')
  have hc₀le : (K₀ + 2 / cv A) * ρ ≤ c₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).1 hρ2
  have hTu : IsUnit T := by
    have hlt : ‖T - 1‖ < 1 := by
      refine hTn.trans_lt ?_
      rw [div_lt_one hcv]
      have h := hρ.trans (min_le_right _ _)
      linarith
    have h := isUnit_one_sub_of_norm_lt_one (x := 1 - T) (by rw [norm_sub_rev]; exact hlt)
    rwa [sub_sub_cancel] at h
  -- Lemma 5.17
  have hs0 : 0 ≤ timeOf J := by
    have h : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    have e1 : timeOf J = 1 - tauOf J := rfl
    linarith
  have hs1 : timeOf J < 1 := by
    have e1 : timeOf J = 1 - tauOf J := rfl
    linarith
  have hmem : ∀ x : ℝ, |x| ≤ A → x ∈ Set.Icc (-A) A := fun x hx => ⟨(abs_le.1 hx).1, (abs_le.1 hx).2⟩
  obtain ⟨hopp, -⟩ := hex Λ hΛ c hc hdeg 𝒢 (timeOf J) hs0 hs1
  have hx := hopp z₁.re z₂.re η (hmem _ b₁) (hmem _ b₂) hη0.le (hη.trans h10)
  have ez₁ : (⟨z₁.re, η⟩ : ℂ) = z₁ := by
    rw [← i₁]
  have ez₂ : (⟨z₂.re, -η⟩ : ℂ) = conj z₂ := by
    rw [← i₂]
    rfl
  simp only [ez₁, ez₂, ite_eq_left hη0, hm₂c, ← hm₁, hst] at hx
  obtain ⟨-, hx2⟩ := hx v X hward hunit hTu
  obtain ⟨-, -, hdist⟩ := hx2 (g3.trans w5) (hsumle.trans (ENNReal.ofReal_le_ofReal hc₀le))
  rw [distFromWalk, hst, ← hΔ, ← hvsdef, ← hvdef]
  refine hdist.trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul hCx.le]
  exact mul_le_mul_right hsumle _

end QD.M9Mixed
