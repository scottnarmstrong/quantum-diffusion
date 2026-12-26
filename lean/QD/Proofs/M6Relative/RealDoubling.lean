module

public import QD.Proofs.M6Relative.RealInterval
public import QD.Proofs.M6Relative.RealLarge
public import QD.Proofs.M6Relative.RealScales
public import QD.Proofs.M6Relative.MatrixRun
public import QD.Proofs.M6Relative.Start
public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.Transforms

/-!
# Lemma 10.7 at `η = 0`: one doubling interval

`real_doubling`: on the doubling interval `[s_k, s'_k]`, `1 - s_k = 4^{-k}`, `s'_k = min(T, s_k + 3·4^{-k}/4)`, along a stopped
path where a.s. `RealPt` holds at every time `≤ σ` (`real_path`), off an event of probability
`(X^{k'} + 2)·3n³·2n³e^{-u²/2}` (`X = n + M`, `k' = 2bκ + 3`, `u = M^{0.48}`) the clause `realClause` holds with the constant
`(1 + C_m)C_h(4500(2k₁ + 4k₂) + 153493) + (1 + C_m)2C_d14^κ` for every time `s ≤ σ` of the interval. The choices: cells of side
`ℓ = ⌈h₀M^{0.002}⌉`, the middle scale `W = M`, band width `h₀M^{0.001}`, precision `p₁ = 16(2b + 3 + C₂) + 1`; the outer scale
`W = n + M`, band width `M^{2b+2}`, precision `p₂ = 3b + 18`; mesh `δ = X^{-k'}`, `L = M^{2b}` (`real_twoScales`,
`real_interval`, `real_beta`, `real_outer`, `real_final`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path QD.Lib.GridSingleton

/-- The cells of `Λ` are at most its sites. -/
lemma card_cell_le_sites (Λ : Finset (Fin 3 → ℤ)) (ℓ : ℕ) : Fintype.card (Cell Λ ℓ) ≤ Fintype.card Λ := by
  rw [Fintype.card_coe, Fintype.card_coe]
  exact Finset.card_image_le

/-- The final constant of one doubling interval. -/
noncomputable def realFin (Ch Cm Cd κ c₀ K₀ : ℝ) : ℝ :=
  (1 + Cm) * (Ch * (4500 * (2 * realK₁ c₀ K₀ + 4 * realK₂ c₀ K₀) + 153493)) + (1 + Cm) * (2 * Cd * 14 ^ κ)

/-- The scales of a doubling interval `[s₀, s₁]`, `1 - s₀ = ℓ_k`, `s₁ ≤ T`, `(M^b)^{-2} ≤ 1 - T`. -/
lemma doubling_scales {s₀ s₁ : ℝ} {T b ℓk : ℝ} {M : ℕ} (hM0 : (0 : ℝ) < M) (hs₀c : s₀ = 1 - ℓk) (hℓk0 : 0 < ℓk)
    (hℓk1 : ℓk ≤ 1) (hs₀₁ : s₀ ≤ s₁) (hs₁T : s₁ ≤ T) (hT1 : T < 1) (hTM : (((M : ℝ) ^ b) ^ 2)⁻¹ ≤ 1 - T)
    (hlen1 : 4 * (s₁ - s₀) ≤ 3 * (1 - s₀ + 0)) :
    heightLength (1 - s₀) 0 ^ 2 = (1 - s₀)⁻¹ ∧ 1 ≤ heightLength (1 - s₀) 0 ∧
      heightLength (1 - s₀) 0 ≤ (M : ℝ) ^ b ∧
      (∀ t : ℝ, s₀ ≤ t → t ≤ s₁ → heightLength (1 - t) 0 ≤ 2 * heightLength (1 - s₀) 0) ∧
      (1 - s₁)⁻¹ ≤ (M : ℝ) ^ (2 * b) ∧ (s₁ - s₀) * (1 - s₀)⁻¹ ≤ 3 / 4 := by
  have hpos₀ : 0 < 1 - s₀ := by rw [hs₀c]; linarith
  have hsq : heightLength (1 - s₀) 0 ^ 2 = (1 - s₀)⁻¹ := by
    rw [QD.Lib.HeightLength.heightLength_sq (by linarith), add_zero]
  have hh₀0 : 0 < heightLength (1 - s₀) 0 := Real.rpow_pos_of_pos (by linarith) _
  have hMb : 0 < (M : ℝ) ^ b := Real.rpow_pos_of_pos hM0 _
  refine ⟨hsq, ?_, ?_, fun t h0 h1 => ?_, ?_, ?_⟩
  · have h1 : 1 ≤ heightLength (1 - s₀) 0 ^ 2 := by
      rw [hsq]
      exact (one_le_inv₀ hpos₀).2 (by linarith)
    exact (one_le_pow_iff_of_nonneg hh₀0.le two_ne_zero).1 h1
  · have h1 : heightLength (1 - s₀) 0 ^ 2 ≤ ((M : ℝ) ^ b) ^ 2 := by
      rw [hsq]
      exact (inv_le_comm₀ hpos₀ (by positivity)).2 (hTM.trans (show 1 - T ≤ 1 - s₀ by linarith))
    exact (pow_le_pow_iff_left₀ hh₀0.le hMb.le two_ne_zero).1 h1
  · obtain ⟨-, -, h3, -, -, h6⟩ := time_at h0 h1 (by linarith) hlen1
    have h4 : heightLength (1 - t) 0 ^ 2 ≤ (2 * heightLength (1 - s₀) 0) ^ 2 := by
      rw [mul_pow, hsq]
      rw [add_zero] at h3
      linarith
    exact (pow_le_pow_iff_left₀ h6 (by positivity) two_ne_zero).1 h4
  · have e : (M : ℝ) ^ (2 * b) = ((M : ℝ) ^ b) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hM0.le, Real.rpow_two]
    rw [e, inv_le_comm₀ (by linarith) (by positivity)]
    linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ hpos₀]
    linarith

/-- The cells, the widths and the enlargements of a doubling interval. -/
lemma doubling_cells {Cp₁ C₁ Cp₂ C₂ b h₀ : ℝ} {n M : ℕ} (hCp₂ : 0 ≤ Cp₂) (hC₂ : 0 < C₂) (hb : 0 < b)
    (hMo : 9 + 2 * (Cp₂ * 3 ^ C₂) ≤ (M : ℝ)) (hMs : Cp₁ * (1 + Real.log M) ^ C₁ + 1 ≤ (M : ℝ) ^ (0.001 : ℝ))
    (hlogn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) (hh₀1 : 1 ≤ h₀) (hh₀b : h₀ ≤ (M : ℝ) ^ b) :
    let ℓc : ℕ := ⌈h₀ * (M : ℝ) ^ (0.002 : ℝ)⌉₊
    let D₁ : ℕ := ⌈Cp₁ * (h₀ * (M : ℝ) ^ (0.001 : ℝ)) * (1 + Real.log M) ^ C₁⌉₊
    let D₂ : ℕ := max D₁ ⌈Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂⌉₊
    0 < ℓc ∧ 1 ≤ ℓc ∧ h₀ ≤ ℓc ∧ (ℓc : ℝ) ≤ 2 * h₀ * (M : ℝ) ^ (0.002 : ℝ) ∧ D₁ ≤ ℓc ∧ D₁ ≤ D₂ ∧
      (ℓc : ℝ) + 2 * D₂ + 1 ≤ (M : ℝ) ^ (2 * b + 3 + C₂) := by
  intro ℓc D₁ D₂
  have hM9 : (9 : ℝ) ≤ M := by
    have : 0 ≤ Cp₂ * 3 ^ C₂ := by positivity
    linarith
  have hM1r : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM002 : 1 ≤ (M : ℝ) ^ (0.002 : ℝ) := Real.one_le_rpow hM1r (by norm_num)
  have hhM : 1 ≤ h₀ * (M : ℝ) ^ (0.002 : ℝ) := one_le_mul_of_one_le_of_one_le hh₀1 hM002
  have hℓc1 : h₀ * (M : ℝ) ^ (0.002 : ℝ) ≤ ℓc := Nat.le_ceil _
  have hℓc2 : (ℓc : ℝ) ≤ h₀ * (M : ℝ) ^ (0.002 : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hℓ1 : 1 ≤ ℓc := by exact_mod_cast hhM.trans hℓc1
  have hD₁ℓ : D₁ ≤ ℓc := by
    refine Nat.ceil_le.2 (le_trans ?_ hℓc1)
    have h1 : Cp₁ * (1 + Real.log M) ^ C₁ ≤ (M : ℝ) ^ (0.001 : ℝ) := by linarith
    have e : (M : ℝ) ^ (0.002 : ℝ) = (M : ℝ) ^ (0.001 : ℝ) * (M : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hM0]
      norm_num
    rw [e]
    have h2 : 0 ≤ h₀ * (M : ℝ) ^ (0.001 : ℝ) := by positivity
    calc Cp₁ * (h₀ * (M : ℝ) ^ (0.001 : ℝ)) * (1 + Real.log M) ^ C₁ =
        h₀ * (M : ℝ) ^ (0.001 : ℝ) * (Cp₁ * (1 + Real.log M) ^ C₁) := by ring
      _ ≤ h₀ * (M : ℝ) ^ (0.001 : ℝ) * (M : ℝ) ^ (0.001 : ℝ) := mul_le_mul_of_nonneg_left h1 h2
      _ = h₀ * ((M : ℝ) ^ (0.001 : ℝ) * (M : ℝ) ^ (0.001 : ℝ)) := by ring
  refine ⟨hℓ1, hℓ1, le_trans (le_mul_of_one_le_right (by linarith) hM002) hℓc1, by linarith, hD₁ℓ,
    le_max_left _ _, real_outer hCp₂ hC₂ hb hMo hlogn hh₀b hℓc2 hD₁ℓ⟩

/-- The probability of one doubling interval. -/
lemma doubling_prob {n M : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) (ℓ : ℕ) {𝒩 : Finset ℝ} {s₀ s₁ k' : ℝ}
    (hX1 : 1 ≤ (n : ℝ) + M) (hs1 : s₁ - s₀ ≤ 1) (h𝒩c : (𝒩.card : ℝ) ≤ (s₁ - s₀) / ((n : ℝ) + M) ^ (-k') + 2) :
    (𝒩.card : ℝ) * (3 * (Fintype.card (Cell Λ ℓ) * (2 * Fintype.card Λ) * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))) ≤
      (((n : ℝ) + M) ^ k' + 2) * (3 * ((n ^ 3 : ℕ) * (2 * (n ^ 3 : ℕ)) *
        Real.exp (-((((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)))) := by
  have hc1 : (𝒩.card : ℝ) ≤ ((n : ℝ) + M) ^ k' + 2 := by
    refine h𝒩c.trans ?_
    rw [Real.rpow_neg (by linarith), div_inv_eq_mul]
    have h2 : 0 ≤ ((n : ℝ) + M) ^ k' := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul_of_nonneg_right hs1 h2
    linarith
  have hc2 : (Fintype.card (Cell Λ ℓ) : ℝ) * (2 * Fintype.card Λ) ≤ ((n ^ 3 : ℕ) : ℝ) * (2 * ((n ^ 3 : ℕ) : ℝ)) := by
    rw [← QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
    have h1 := Nat.cast_le (α := ℝ) |>.2 (card_cell_le_sites Λ ℓ)
    have h0 : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [neg_div]
  have he : 0 < Real.exp (-((((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) := Real.exp_pos _
  refine mul_le_mul hc1 ?_ (by positivity) (by positivity)
  have := mul_le_mul_of_nonneg_right hc2 he.le
  linarith

/-- The local hypotheses at both scales along the stopped path, from `RealPt` (`real_twoScales`). -/
lemma doubling_pt {cF : ℝ} (hTS : TwoScalesProp cF) {b C K₀ CH Cpos Cpr q q₁ q₂ : ℝ} (hb : 0 < b) (hq₁ : 0 < q₁)
    (hCH : 0 ≤ CH) (hCpos : 0 ≤ Cpos) (hCpr : 0 < Cpr) (hq : 2000 * (max q₁ q₂ + 4 * b + 2) ≤ q) (hq40 : 40 ≤ q)
    {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) {cd : Cond} (hSn : ‖cplx (walkMatrix cd Λ)‖ ≤ 1)
    {M : ℕ} (hM1r : 1 ≤ (M : ℝ)) (hMC : 20 + 4 * C + 1 ≤ (M : ℝ))
    (hMpos : 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ))
    (hMf : 2 * (max q₁ q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M)
    (hlogM : Real.log ((n : ℝ) + 1) ≤ M) {E : ℝ} (hE2 : E ^ 2 ≤ 4) (hc : 0 < (mscOf ⟨E, 0⟩).im)
    (hεc : (M : ℝ) ^ (-0.49 : ℝ) ≤ (mscOf ⟨E, 0⟩).im) (hε256 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 / 256)
    (hv1 : ‖pairStar ⟨E, 0⟩‖ ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (σ : Ω → ℝ≥0) (gs : ℝ≥0 → Ω → Λ → ℂ) {T : ℝ} {s₀ s₁ : ℝ≥0}
    (hs₁1 : (s₁ : ℝ) < 1) (hlen1 : 4 * ((s₁ : ℝ) - s₀) ≤ 3 * (1 - s₀ + 0))
    (hheight : ∀ t : ℝ, (s₀ : ℝ) ≤ t → t ≤ s₁ → heightLength (1 - t) 0 ≤ 2 * heightLength (1 - s₀) 0)
    (hh₀1 : 1 ≤ heightLength (1 - s₀) 0) (hh₀b : heightLength (1 - s₀) 0 ≤ (M : ℝ) ^ b)
    (hae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ σ ω → (u : ℝ) ≤ T ∧
      RealPt cd Λ E u C ((M : ℝ) ^ (-0.49 : ℝ)) K₀ CH Cpos Cpr q (hermitianBM (walkMatrix cd Λ) W u ω) (gs u ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
      RealPt cd Λ E t C ((M : ℝ) ^ (-0.49 : ℝ)) K₀ CH Cpos Cpr q (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
      ∀ s' : ℝ≥0, t ≤ s' → s' ≤ s₁ →
        LocHyps cd Λ M (2 * b + 1) (20 + C) q₁ (heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.001 : ℝ)) E t s'
          (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) ∧
        LocHyps cd Λ ((n : ℝ) + M) (2 * b + 1) (20 + C) q₂ ((M : ℝ) ^ (2 * b + 2)) E t s'
          (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) := by
  have hε0 : (0 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hv : (mscOf ⟨E, 0⟩).im ≤ (pairStar ⟨E, 0⟩).re := by rw [pairStar_eq, Complex.ofReal_re]
  have hX1 : (1 : ℝ) ≤ (n : ℝ) + M := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  filter_upwards [hae] with ω hω t h0 h1 h2
  obtain ⟨-, hp⟩ := hω t h2
  refine ⟨hp, fun s' hts' hs's₁ => ?_⟩
  have ht0 : (s₀ : ℝ) ≤ t := h0
  have ht1 : (t : ℝ) ≤ s₁ := h1
  have hs'1 : (s' : ℝ) ≤ s₁ := hs's₁
  obtain ⟨-, hδt, -, -, -, -⟩ := time_at ht0 ht1 (by linarith : 0 < 1 - (s₁ : ℝ) + 0) hlen1
  rw [add_zero] at hδt
  have hδH : ((s' : ℝ) - t) * (1 - (t : ℝ))⁻¹ ≤ 3 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (by linarith))).trans hδt
  have h := hTS n Λ hΛ cd hSn M E t s' ((M : ℝ) ^ (-0.49 : ℝ)) C (mscOf ⟨E, 0⟩).im CH Cpos Cpr q (max q₁ q₂) b
    (heightLength (1 - s₀) 0) _ _ hp.at' hE2 t.coe_nonneg (NNReal.coe_le_coe.2 hts') (lt_of_le_of_lt hs'1 hs₁1) hδH
    hε256 hε0 hc hεc hv hv1 hCH hCpos hCpr hq40 hb (le_max_of_le_left hq₁.le) hq (hheight t ht0 ht1)
    (by linarith) hh₀b hM1r hMC hMpos hMf hlogM
  exact ⟨h.1.mono (by linarith) (le_max_left _ _), h.2.mono (by linarith) (le_max_right _ _)⟩

/-- **The main case of one doubling interval** `[s₀, s₁]`, `s₀ < s₁`. -/
lemma doubling_main {cstar a b' Ch κ Cd Cm cF : ℝ} (hInt : RealIntervalProp cstar a b' Ch κ Cd Cm)
    (hTS : TwoScalesProp cF) (hCh : 0 < Ch) (hκ : 0 < κ) (hCd : 0 < Cd) (hCm : 0 < Cm)
    {b C K₀ CH Cpos Cpr q p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ} (hb : 0 < b)
    (h₁ : RealLoc cstar a b' (2 * b + 1) (20 + C) p₁ q₁ Cp₁ C₁) (h₂ : RealLoc cstar a b' (2 * b + 1) (20 + C) p₂ q₂ Cp₂ C₂)
    (hp₁ : p₁ = 16 * (2 * b + 3 + C₂) + 1) (hp₂ : p₂ = 3 * b + 18) (hq₁ : 0 < q₁) (hCp₂ : 0 ≤ Cp₂) (hC₂ : 0 < C₂)
    (hK₀ : 1 ≤ K₀) (hCH : 0 ≤ CH) (hCpos : 0 ≤ Cpos) (hCpr : 0 < Cpr) (hq : 2000 * (max q₁ q₂ + 4 * b + 2) ≤ q)
    (hq40 : 40 ≤ q) {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) (hn : 1 ≤ n) {cd : Cond}
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hSn : ‖cplx (walkMatrix cd Λ)‖ ≤ 1) {M : ℕ}
    (hMo : 9 + 2 * (Cp₂ * 3 ^ C₂) ≤ (M : ℝ)) (hMs : Cp₁ * (1 + Real.log M) ^ C₁ + 1 ≤ (M : ℝ) ^ (0.001 : ℝ))
    (hMC : 20 + 4 * C + 1 ≤ (M : ℝ)) (hMpos : 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ))
    (hMf : 2 * (max q₁ q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M)
    (hlogn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) {E : ℝ} (hE : E ∈ Set.Icc a b') (hE2 : E ^ 2 ≤ 4)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀E : c₀ ≤ (mscOf ⟨E, 0⟩).im) (hεc₀ : (M : ℝ) ^ (-0.49 : ℝ) ≤ c₀)
    (hε256 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 / 256) (hv1 : ‖pairStar ⟨E, 0⟩‖ ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ) {T : ℝ} (hT1 : T < 1)
    (hTM : (((M : ℝ) ^ b) ^ 2)⁻¹ ≤ 1 - T)
    (hae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ σ ω → (u : ℝ) ≤ T ∧
      RealPt cd Λ E u C ((M : ℝ) ^ (-0.49 : ℝ)) K₀ CH Cpos Cpr q (hermitianBM (walkMatrix cd Λ) W u ω) (gs u ω))
    {s₀ s₁ : ℝ≥0} {ℓk : ℝ} (hs₀c : (s₀ : ℝ) = 1 - ℓk) (hℓk0 : 0 < ℓk) (hℓk1 : ℓk ≤ 1) (hlt : s₀ < s₁)
    (hs₁T : (s₁ : ℝ) ≤ T) (hlen1 : 4 * ((s₁ : ℝ) - s₀) ≤ 3 * (1 - s₀ + 0)) :
    ∃ Ek : Set Ω, P Ek ≤ ENNReal.ofReal ((((n : ℝ) + M) ^ (2 * b * κ + 3) + 2) *
        (3 * ((n ^ 3 : ℕ) * (2 * (n ^ 3 : ℕ)) * Real.exp (-((((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))))) ∧
      ∀ᵐ ω ∂P, ω ∉ Ek → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) (1 - t) 0)
          (compData cd Λ (M6.singletonGrid Λ) E t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) t -
            compData cd Λ (M6.singletonGrid Λ) E s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) t) ≤
        ENNReal.ofReal (realFin Ch Cm Cd κ c₀ K₀ * (M : ℝ) ^ (-0.516 : ℝ)) := by
  have hM9 : (9 : ℝ) ≤ M := by
    have : 0 ≤ Cp₂ * 3 ^ C₂ := by positivity
    linarith
  have hM1r : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r
  have hc : 0 < (mscOf ⟨E, 0⟩).im := hc₀.trans_le hc₀E
  have hε0 : (0 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg hM0.le _
  have hεc : (M : ℝ) ^ (-0.49 : ℝ) ≤ (mscOf ⟨E, 0⟩).im := hεc₀.trans hc₀E
  have hlogM : Real.log ((n : ℝ) + 1) ≤ M := by
    have := rpow_mono hM1r (show (0.95 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hs₁1 : (s₁ : ℝ) < 1 := hs₁T.trans_lt hT1
  -- the main case: the scales, the cells and the mesh
  have hs₀₁ : (s₀ : ℝ) ≤ s₁ := NNReal.coe_le_coe.2 hlt.le
  obtain ⟨hsq, hh₀1, hh₀b, hheight, hL, hlen⟩ := doubling_scales hM0 hs₀c hℓk0 hℓk1 hs₀₁ hs₁T hT1 hTM hlen1
  obtain ⟨hℓ0, hℓ1, hℓh₀, hℓh, hD₁ℓ, hD, hZ⟩ :=
    doubling_cells (Cp₁ := Cp₁) (C₁ := C₁) (n := n) hCp₂ hC₂ hb hMo hMs hlogn hh₀1 hh₀b
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX1 : (1 : ℝ) ≤ (n : ℝ) + M := by linarith
  have hδ : 0 < ((n : ℝ) + M) ^ (-(2 * b * κ + 3)) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨𝒩, h𝒩, h𝒩c⟩ := exists_horizonMesh hδ hs₀₁
  -- the inputs of `real_interval`
  have hK1 : (1 : ℝ) ≤ 2 * b + 1 := by linarith
  have hM₁ : (M : ℝ) ≤ (M : ℝ) ^ (2 * b + 1) := by
    have := rpow_mono hM1r hK1
    rwa [Real.rpow_one] at this
  have hM₂ : (M : ℝ) ≤ ((n : ℝ) + M) ^ (2 * b + 1) := by
    have := rpow_mono hX1 hK1
    rw [Real.rpow_one] at this
    linarith
  have hw₁ : 1 ≤ heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.001 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hh₀1 (Real.one_le_rpow hM1r (by norm_num))
  have hw₂ : 1 ≤ (M : ℝ) ^ (2 * b + 2) := Real.one_le_rpow hM1r (by linarith)
  have hL₁ : Cp₁ * (heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.001 : ℝ) + M3.gridDiameter (M6.singletonGrid Λ)) *
      (1 + Real.log M) ^ C₁ ≤ (⌈Cp₁ * (heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.001 : ℝ)) *
        (1 + Real.log M) ^ C₁⌉₊ : ℕ) := by
    rw [gridDiameter_singletonGrid, Nat.cast_zero, add_zero]
    exact Nat.le_ceil _
  have hL₂ : Cp₂ * ((M : ℝ) ^ (2 * b + 2) + M3.gridDiameter (M6.singletonGrid Λ)) *
      (1 + Real.log ((n : ℝ) + M)) ^ C₂ ≤ (max ⌈Cp₁ * (heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.001 : ℝ)) *
        (1 + Real.log M) ^ C₁⌉₊ ⌈Cp₂ * (M : ℝ) ^ (2 * b + 2) * (1 + Real.log ((n : ℝ) + M)) ^ C₂⌉₊ : ℕ) := by
    rw [gridDiameter_singletonGrid, Nat.cast_zero, add_zero]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hn₁ : heightLength (1 - s₀) 0 ≤ (⌈heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.002 : ℝ)⌉₊ : ℝ) +
      2 * (⌈Cp₁ * (heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.001 : ℝ)) * (1 + Real.log M) ^ C₁⌉₊ : ℕ) := by
    have := (Nat.cast_nonneg _ : (0 : ℝ) ≤ (⌈Cp₁ * (heightLength (1 - s₀) 0 * (M : ℝ) ^ (0.001 : ℝ)) *
      (1 + Real.log M) ^ C₁⌉₊ : ℕ))
    linarith
  have hu : (0 : ℝ) < (M : ℝ) ^ (0.48 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hB0 : 0 ≤ Ch * (4500 * (2 * realK₁ c₀ K₀ + 4 * realK₂ c₀ K₀) + 153493) := by
    obtain ⟨-, -, h1, h2⟩ := realK_anti hc₀ le_rfl (by linarith : (0 : ℝ) ≤ K₀)
    obtain ⟨h3, h4, -, -⟩ := realK_anti hc₀ le_rfl (by linarith : (0 : ℝ) ≤ K₀)
    positivity
  have hcardΛ : ((Fintype.card Λ : ℕ) : ℝ) ≤ ((n : ℝ) + M) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
    push_cast
    exact pow_le_pow_left₀ hn0 (by linarith) 3
  have hδs : ∀ s' t : ℝ, t ≤ s' → s' ≤ s₁ → (s' - s₀) * heightLength (1 - s₀) 0 ^ 2 ≤ 1 := by
    intro s' t h1 h2
    rw [hsq]
    have : (s' - s₀) * (1 - (s₀ : ℝ))⁻¹ ≤ (s₁ - s₀) * (1 - (s₀ : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (by rw [hs₀c]; linarith))
    linarith
  -- the local hypotheses at both scales
  have hpt := doubling_pt hTS hb hq₁ hCH hCpos hCpr hq hq40 hΛ hSn hM1r hMC hMpos hMf hlogM hE2 hc hεc hε256 hv1 σ gs
    hs₁1 hlen1 hheight hh₀1 hh₀b hae
  obtain ⟨E', hP, hE'⟩ := hInt h₁ h₂ hΛ hn hcd hdeg hM1 hE hW σ hσ gs s₀ s₁ hlt hs₁1 hlen hδ hL h𝒩 hε0 hε256 hεc hK₀
    (hheight s₁ hs₀₁ le_rfl) (by linarith) (by linarith) hM₁ hM₂ hw₁ hw₂ hℓ0 hD hL₁ hL₂ hn₁ hu
    (mul_nonneg hB0 (Real.rpow_nonneg hM0.le _)) (fun s' t h0 h1 h2 =>
      real_beta hCh.le hK₀ hc₀ hc₀E (by linarith) rfl hh₀1 hh₀b hb hℓ1 hℓh hD₁ℓ hZ (by linarith) hp₁.ge hp₂.ge
        (Nat.cast_nonneg _) (Nat.cast_le.2 (card_cell_le_sites Λ _)) hcardΛ s₀.coe_nonneg h0 h1 (hδs s' t h1 h2)) hpt
  refine ⟨E', hP.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact doubling_prob hΛ _ hX1 (by rw [hs₀c]; linarith [hs₁T, hs₀₁]) h𝒩c
  · filter_upwards [hE'] with ω hω hnot t h0 h1 h2
    exact (hω hnot t h0 h1 h2).trans (ENNReal.ofReal_le_ofReal (real_final hCm.le hCd.le hκ hb hB0 hM1r))

/-- **One doubling interval at `η = 0`.** -/
theorem real_doubling (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hCanc : QD.M2Cancellation.Stmt) (hEnt : QD.M2Entries.Stmt)
    (hFl : QD.M1FloorClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hMesh : QD.M2Mesh.Stmt) (hDer : QD.M2Derivatives.Stmt)
    (hward : QD.WardPairClaim.Stmt) (hE7 : QD.M7aExpConjClaim.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) :
    ∃ Ch κ Cd Cm cF : ℝ, 0 < Ch ∧ 0 < κ ∧ 0 < Cd ∧ 0 < Cm ∧ 0 < cF ∧
    ∀ {b C K₀ CH Cpos Cpr q p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ}, 0 < b →
    RealLoc cstar a b' (2 * b + 1) (20 + C) p₁ q₁ Cp₁ C₁ → RealLoc cstar a b' (2 * b + 1) (20 + C) p₂ q₂ Cp₂ C₂ →
    p₁ = 16 * (2 * b + 3 + C₂) + 1 → p₂ = 3 * b + 18 → 0 < q₁ → 0 < q₂ → 0 ≤ Cp₁ → 0 < C₁ → 0 ≤ Cp₂ → 0 < C₂ →
    1 ≤ K₀ → 0 ≤ CH → 0 ≤ Cpos → 0 < Cpr → 2000 * (max q₁ q₂ + 4 * b + 2) ≤ q → 40 ≤ q →
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → 1 ≤ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ}, 9 + 2 * (Cp₂ * 3 ^ C₂) ≤ (M : ℝ) →
    Cp₁ * (1 + Real.log M) ^ C₁ + 1 ≤ (M : ℝ) ^ (0.001 : ℝ) → 20 + 4 * C + 1 ≤ (M : ℝ) →
    54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ (M : ℝ) →
    2 * (max q₁ q₂ + 3 + b) + Real.log (2 * (4 * C + 1)) ≤ cF / (1 + 2 * CH * (4 * C + 1)) * M →
    Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) → ∀ {E : ℝ}, E ∈ Set.Icc a b' → ∀ {c₀ : ℝ}, 0 < c₀ →
    c₀ ≤ (mscOf ⟨E, 0⟩).im → (M : ℝ) ^ (-0.49 : ℝ) ≤ c₀ → (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 / 256 →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ W →
    ∀ (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → ∀ (gs : ℝ≥0 → Ω → Λ → ℂ) {T : ℝ}, T < 1 →
    (((M : ℝ) ^ b) ^ 2)⁻¹ ≤ 1 - T →
    (∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ σ ω → (u : ℝ) ≤ T ∧
      RealPt cd Λ E u C ((M : ℝ) ^ (-0.49 : ℝ)) K₀ CH Cpos Cpr q (hermitianBM (walkMatrix cd Λ) W u ω) (gs u ω)) →
    ∀ k : ℕ, ∃ Ek : Set Ω, P Ek ≤ ENNReal.ofReal ((((n : ℝ) + M) ^ (2 * b * κ + 3) + 2) *
        (3 * ((n ^ 3 : ℕ) * (2 * (n ^ 3 : ℕ)) * Real.exp (-((((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))))) ∧
      ∀ᵐ ω ∂P, ω ∉ Ek → ∀ s sa : ℝ≥0, sa ≤ s → s ≤ σ ω → 1 - (sa : ℝ) = 1 / 4 ^ k →
        heightLength (1 - s) 0 ≤ 2 * heightLength (1 - sa) 0 →
        relNorm (energyForm (walkMatrix cd Λ) (1 - s) 0)
          (compData cd Λ (M6.singletonGrid Λ) E s (hermitianBM (walkMatrix cd Λ) W s ω) (gs s ω) s -
            compData cd Λ (M6.singletonGrid Λ) E sa (hermitianBM (walkMatrix cd Λ) W sa ω) (gs sa ω) s) ≤
        ENNReal.ofReal (realFin Ch Cm Cd κ c₀ K₀ * (M : ℝ) ^ (-0.516 : ℝ)) := by
  obtain ⟨Ch, κ, Cd, Cm, hCh, hκ, hCd, hCm, hInt⟩ :=
    real_interval hIto hCont hFormula hEx hCanc hEnt hFl hMax hMesh hDer hward hcs hcs' ha hab hb'
  obtain ⟨cF, hcF, hTS⟩ := real_twoScales hE7
  refine ⟨Ch, κ, Cd, Cm, cF, hCh, hκ, hCd, hCm, hcF, fun {b C K₀ CH Cpos Cpr q p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂} hb h₁ h₂
    hp₁ hp₂ hq₁ hq₂ hCp₁ hC₁ hCp₂ hC₂ hK₀ hCH hCpos hCpr hq hq40 {n Λ} hΛ hn {cd} hcd hdeg {M} hMo hMs hMC hMpos hMf
    hlogn {E} hE {c₀} hc₀ hc₀E hεc₀ hε256 {Ω mΩ P ℱ W} hW σ hσ gs {T} hT1 hTM hae k => ?_⟩
  -- the basic facts
  have hM9 : (9 : ℝ) ≤ M := by
    have : 0 ≤ Cp₂ * 3 ^ C₂ := by positivity
    linarith
  have hM1r : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r
  have hEabs : |E| < 2 := abs_lt.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hE2 : E ^ 2 ≤ 4 := by nlinarith [abs_nonneg E, sq_abs E]
  have hc : 0 < (mscOf ⟨E, 0⟩).im := hc₀.trans_le hc₀E
  have hε0 : (0 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg hM0.le _
  have hεc : (M : ℝ) ^ (-0.49 : ℝ) ≤ (mscOf ⟨E, 0⟩).im := hεc₀.trans hc₀E
  have hm1 := (mscOf_facts (z := ⟨E, 0⟩) hEabs le_rfl zero_le_one).1
  have hv : (mscOf ⟨E, 0⟩).im ≤ (pairStar ⟨E, 0⟩).re := by rw [pairStar_eq, Complex.ofReal_re]
  have hv1 : ‖pairStar ⟨E, 0⟩‖ ≤ 1 := by
    rw [pairStar_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans hm1
  have hcnn : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hSn : ‖cplx (walkMatrix cd Λ)‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ Lib.Walk.walkMatrix_symm (Lib.Walk.walkMatrix_nonneg hcnn hdeg)
      Lib.Walk.walkMatrix_row_sum
  have hMb1 : 1 ≤ (M : ℝ) ^ b := Real.one_le_rpow hM1r hb.le
  have hlogM : Real.log ((n : ℝ) + 1) ≤ M := by
    have := rpow_mono hM1r (show (0.95 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  -- the doubling interval
  set ℓk : ℝ := 1 / 4 ^ k with hℓk
  have hℓk0 : 0 < ℓk := by positivity
  have hℓk1 : ℓk ≤ 1 := by
    rw [hℓk, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hsa_of : ∀ sa : ℝ≥0, 1 - (sa : ℝ) = 1 / 4 ^ k → (sa : ℝ) = 1 - ℓk := fun sa h => by linarith
  by_cases hkT : 1 - ℓk ≤ T
  swap
  · refine ⟨∅, by rw [measure_empty]; exact zero_le, ?_⟩
    filter_upwards [hae] with ω hω _ s sa hsa hsσ hsa' _
    exfalso
    have h1 := (hω s hsσ).1
    have h2 : (sa : ℝ) ≤ s := hsa
    exact hkT (by linarith [hsa_of sa hsa'])
  have hT0 : 0 ≤ T := by linarith
  set s₀ : ℝ≥0 := (1 - ℓk).toNNReal with hs₀
  have hs₀c : (s₀ : ℝ) = 1 - ℓk := Real.coe_toNNReal _ (by linarith)
  set s₁ : ℝ≥0 := (min T (1 - ℓk + 3 / 4 * ℓk)).toNNReal with hs₁
  have hs₁c : (s₁ : ℝ) = min T (1 - ℓk + 3 / 4 * ℓk) := Real.coe_toNNReal _ (le_min hT0 (by linarith))
  have hs₁T : (s₁ : ℝ) ≤ T := hs₁c ▸ min_le_left _ _
  have hs₁1 : (s₁ : ℝ) < 1 := hs₁T.trans_lt hT1
  have hlen1 : 4 * ((s₁ : ℝ) - s₀) ≤ 3 * (1 - s₀ + 0) := by
    rw [hs₀c, hs₁c]
    have := min_le_right T (1 - ℓk + 3 / 4 * ℓk)
    linarith
  -- the times of the clause
  have hs_of : ∀ s sa : ℝ≥0, sa ≤ s → (s : ℝ) ≤ T → 1 - (sa : ℝ) = 1 / 4 ^ k →
      heightLength (1 - s) 0 ≤ 2 * heightLength (1 - sa) 0 → sa = s₀ ∧ s ≤ s₁ := by
    intro s sa hsa hsT hsa' hh
    have e : sa = s₀ := by
      rw [← NNReal.coe_inj, hs₀c]
      exact hsa_of sa hsa'
    refine ⟨e, ?_⟩
    obtain ⟨-, hd⟩ := doubling_time (NNReal.coe_le_coe.2 hsa) (by linarith : 0 < 1 - (s : ℝ) + 0) hh
    rw [← NNReal.coe_le_coe, hs₁c]
    refine le_min hsT ?_
    have hl : 0 < 1 - (sa : ℝ) + 0 := by rw [hsa_of sa hsa']; linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hl, hsa_of sa hsa'] at hd
    linarith
  by_cases hlt : s₀ < s₁
  swap
  · refine ⟨∅, by rw [measure_empty]; exact zero_le, ?_⟩
    filter_upwards [hae] with ω hω _ s sa hsa hsσ hsa' hh
    obtain ⟨hsa0, hs1⟩ := hs_of s sa hsa (hω s hsσ).1 hsa' hh
    have e : s = sa := le_antisymm (hs1.trans ((not_lt.1 hlt).trans (le_of_eq hsa0.symm))) hsa
    subst e
    rw [sub_self, QD.Lib.Transforms.relNorm_zero]
    exact zero_le
  obtain ⟨Ek, hPk, hEk⟩ := doubling_main hInt hTS hCh hκ hCd hCm hb h₁ h₂ hp₁ hp₂ hq₁ hCp₂ hC₂ hK₀ hCH hCpos hCpr hq
    hq40 hΛ hn hcd hdeg hSn hMo hMs hMC hMpos hMf hlogn hE hE2 hc₀ hc₀E hεc₀ hε256 hv1 hW σ hσ gs hT1 hTM hae hs₀c
    hℓk0 hℓk1 hlt hs₁T hlen1
  refine ⟨Ek, hPk, ?_⟩
  filter_upwards [hEk, hae] with ω hω hω' hnot s sa hsa hsσ hsa' hh
  obtain ⟨hsa0, hs1⟩ := hs_of s sa hsa (hω' s hsσ).1 hsa' hh
  rw [hsa0]
  exact hω hnot s (hsa0 ▸ hsa) hs1 hsσ

end QD.M6Relative
