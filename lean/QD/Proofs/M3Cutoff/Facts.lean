module

public import QD.Lib.HeightLength
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Lib.CutoffMultiplier

/-!
# Lemma 7.13: the bounds at one live time in the units of the start, and the heights

proof of Lemma 7.13. At a live time `h₀ ≤ h ≤ 2h₀` and `υ ≤ υ_*`. The full displaced noise is the cut-off part plus the
complementary noise, so `𝒱 ≤ 2 · 4K²(n'/h₀)^{400} C R^{12} υ_* h₀² + 2β` (`variance_at`); the full displaced drift is at most
`4K(n'/h₀)^{200} C R^{1000} υ_* h₀²` plus the norm of the complementary drift (`drift_at`). "Integrate over time at most `h₀^{-2}`":
`h` increases from `h₀` and `(s_end - s_in) h₀² ≤ 1` (`height_facts`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M3Cutoff

open QD.Lib.CutoffMultiplier

variable {Λ : Finset (Fin 3 → ℤ)}

lemma ratio_pow_le {n' h h₀ : ℝ} (hn : 0 < n') (hh₀ : 0 < h₀) (hh : h₀ ≤ h) (k : ℕ) : (n' / h) ^ k ≤ (n' / h₀) ^ k :=
  pow_le_pow_left₀ (div_nonneg hn.le (hh₀.le.trans hh)) (div_le_div_of_nonneg_left hn.le hh₀ hh) k

/-- **The variance of the full displaced noise at a live time.** -/
lemma variance_at {ι : Type} [Fintype ι] [DecidableEq ι] {χ : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {Cf : ℝ}
    (hK : MultBound χ i Cf) (hCf : 0 ≤ Cf) {n' h h₀ R υ υs Kn β : ℝ} (hn : 0 < n') (hh₀ : 0 < h₀) (hh : h₀ ≤ h)
    (hh2 : h ≤ 2 * h₀) (hυ0 : 0 ≤ υ) (hυ : υ ≤ υs) (hKn : 0 ≤ Kn) (X : ι → Matrix Λ Λ ℂ)
    (hX : familyVariance X ≤ Kn * R ^ 12 * υ * h ^ 6)
    (hβ : familyVariance (fun ι => (((h ^ 202)⁻¹ : ℝ) : ℂ) •
      (siteDisplace (Pi.single i 200) (X ι) - M3.siteCutoff χ n' (siteDisplace (Pi.single i 200) (X ι)))) ≤ β) :
    familyVariance (fun ι => (((h ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (X ι)) ≤
      2 * (4 * Cf ^ 2 * (n' / h₀) ^ 400 * Kn * R ^ 12 * υs * h₀ ^ 2) + 2 * β := by
  have hh0 : 0 < h := hh₀.trans_le hh
  have hυs : 0 ≤ υs := hυ0.trans hυ
  simp only [displace_eq_chiPart_add χ n' h i]
  refine (familyVariance_add_le _ _).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left hβ (by norm_num)))
  refine (familyVariance_chiPart_le hK hCf hn hh0 X).trans ?_
  have hq := ratio_pow_le hn hh₀ hh 200
  have e : (Cf * (n' / h) ^ 200 * (h ^ 2)⁻¹) ^ 2 * (Kn * R ^ 12 * υ * h ^ 6) =
      Cf ^ 2 * ((n' / h) ^ 200) ^ 2 * Kn * R ^ 12 * υ * h ^ 2 := by
    field_simp
  have e' : (n' / h₀) ^ 400 = ((n' / h₀) ^ 200) ^ 2 := by rw [← pow_mul]
  calc (Cf * (n' / h) ^ 200 * (h ^ 2)⁻¹) ^ 2 * familyVariance X
        ≤ (Cf * (n' / h) ^ 200 * (h ^ 2)⁻¹) ^ 2 * (Kn * R ^ 12 * υ * h ^ 6) :=
          mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    _ = Cf ^ 2 * ((n' / h) ^ 200) ^ 2 * Kn * R ^ 12 * υ * h ^ 2 := e
    _ ≤ Cf ^ 2 * ((n' / h₀) ^ 200) ^ 2 * Kn * R ^ 12 * υs * (2 * h₀) ^ 2 := by gcongr
    _ = 4 * Cf ^ 2 * (n' / h₀) ^ 400 * Kn * R ^ 12 * υs * h₀ ^ 2 := by rw [e']; ring

/-- **The norm of the full displaced drift at a live time.** -/
lemma drift_at {χ : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {Cf : ℝ} (hK : MultBound χ i Cf) (hCf : 0 ≤ Cf)
    {n' h h₀ R υ υs Kr : ℝ} (hn : 0 < n') (hh₀ : 0 < h₀) (hh : h₀ ≤ h) (hh2 : h ≤ 2 * h₀) (hR : 0 ≤ R) (hυ0 : 0 ≤ υ)
    (hυ : υ ≤ υs) (hKr : 0 ≤ Kr) (Z : Matrix Λ Λ ℂ) (hZ : ‖Z‖ ≤ Kr * R ^ 1000 * υ * h ^ 4) :
    ‖(((h ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) Z‖ ≤
      4 * Cf * (n' / h₀) ^ 200 * Kr * R ^ 1000 * υs * h₀ ^ 2 +
        ‖(((h ^ 202)⁻¹ : ℝ) : ℂ) • (siteDisplace (Pi.single i 200) Z - M3.siteCutoff χ n' (siteDisplace (Pi.single i 200) Z))‖ := by
  have hh0 : 0 < h := hh₀.trans_le hh
  rw [displace_eq_chiPart_add χ n' h i]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_chiPart_le hK hn hh0 Z).trans ?_
  have hq := ratio_pow_le hn hh₀ hh 200
  set P := Kr * R ^ 1000 with hP
  have hP0 : 0 ≤ P := mul_nonneg hKr (pow_nonneg hR _)
  have a1 : Cf * (n' / h) ^ 200 ≤ Cf * (n' / h₀) ^ 200 := mul_le_mul_of_nonneg_left hq hCf
  have a2 : υ * h ^ 2 ≤ υs * (2 * h₀) ^ 2 :=
    mul_le_mul hυ (pow_le_pow_left₀ hh0.le hh2 2) (sq_nonneg _) (hυ0.trans hυ)
  have e : Cf * (n' / h) ^ 200 * (h ^ 2)⁻¹ * (P * υ * h ^ 4) = Cf * (n' / h) ^ 200 * P * (υ * h ^ 2) := by
    field_simp
  calc Cf * (n' / h) ^ 200 * (h ^ 2)⁻¹ * ‖Z‖ ≤ Cf * (n' / h) ^ 200 * (h ^ 2)⁻¹ * (P * υ * h ^ 4) :=
        mul_le_mul_of_nonneg_left hZ
          (mul_nonneg (mul_nonneg hCf (pow_nonneg (div_nonneg hn.le hh0.le) _)) (inv_nonneg.2 (sq_nonneg _)))
    _ = Cf * (n' / h) ^ 200 * P * (υ * h ^ 2) := e
    _ ≤ Cf * (n' / h₀) ^ 200 * P * (υs * (2 * h₀) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right a1 hP0) a2 (mul_nonneg hυ0 (sq_nonneg _))
          (mul_nonneg (mul_nonneg hCf (pow_nonneg (div_nonneg hn.le hh₀.le) _)) hP0)
    _ = 4 * Cf * (n' / h₀) ^ 200 * Kr * R ^ 1000 * υs * h₀ ^ 2 := by rw [hP]; ring

/-- **The heights on the interval**: before `s_end` the time is before `1 + η`, `h₀ ≤ h ≤ 2h₀` on `[s_in, s_end]`, and the
interval has length at most `h₀^{-2}`. -/
lemma height_facts {η : ℝ} {sIn sEnd : ℝ≥0} (hη0 : 0 ≤ η) (hEnd : (sEnd : ℝ) ≤ 1) (hη : η = 0 → (sEnd : ℝ) < 1)
    (hse : sIn ≤ sEnd) (h2 : heightLength (1 - sEnd) η ≤ 2 * heightLength (1 - sIn) η) :
    (∀ t : ℝ≥0, t ≤ sEnd → 0 < 1 - (t : ℝ) + η) ∧
    (∀ t : ℝ≥0, sIn ≤ t → t ≤ sEnd →
      heightLength (1 - sIn) η ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * heightLength (1 - sIn) η) ∧
    ((sEnd : ℝ) - sIn) * heightLength (1 - sIn) η ^ 2 ≤ 1 := by
  have hpos : ∀ t : ℝ≥0, t ≤ sEnd → 0 < 1 - (t : ℝ) + η := by
    intro t ht
    have ht' : (t : ℝ) ≤ sEnd := NNReal.coe_le_coe.2 ht
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hη h.symm]
  refine ⟨hpos, fun t h1 h3 => ⟨QD.Lib.BranchRegularity.heightLength_mono (hpos t h3) (NNReal.coe_le_coe.2 h1),
    (QD.Lib.BranchRegularity.heightLength_mono (hpos sEnd le_rfl) (NNReal.coe_le_coe.2 h3)).trans h2⟩, ?_⟩
  have hp := hpos sIn hse
  rw [QD.Lib.HeightLength.heightLength_sq (by linarith), ← div_eq_mul_inv, div_le_one hp]
  have := hpos sEnd le_rfl
  linarith

end QD.M3Cutoff
