module

public import QD.Statements.M6.M6NearClaim
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The near interval of a pair of sites (§10.5)
-/

public section

open MeasureTheory Set
open scoped Real

namespace QD.M6NearClaim

/-- The pointwise bounds at a near time: `h ≥ c(1+ℓ)` and `c(1+ℓ)⁻¹ ≤ f ≤ (1+ℓ)⁻¹`. -/
private lemma near_bounds {Cpr q cq h : ℝ} (hC : 1 ≤ Cpr) (hq : 1 ≤ q)
    (hc1 : cq ≤ 1 / (Cpr * q ^ 2 + 2)) (hc2 : cq ≤ (1 + q) ^ (-q)) (hh : 1 ≤ 2 * h) (x y : Fin 3 → ℤ)
    (hn : (supDist x y : ℝ) < Cpr * q ^ 2 * h) :
    cq * (1 + (supDist x y : ℝ)) ≤ h ∧ cq / (1 + (supDist x y : ℝ)) ≤ M6.sqProfile Cpr q h x y ∧
      M6.sqProfile Cpr q h x y ≤ 1 / (1 + (supDist x y : ℝ)) := by
  have hC0 : 0 < Cpr := by linarith
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by linarith
  have hℓ : (0 : ℝ) ≤ supDist x y := by positivity
  have hb : (1 : ℝ) ≤ 1 + (supDist x y : ℝ) / (Cpr * q * h) := by
    have : (0 : ℝ) ≤ (supDist x y : ℝ) / (Cpr * q * h) := by positivity
    linarith
  have hb2 : (supDist x y : ℝ) / (Cpr * q * h) ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 1 + (supDist x y : ℝ) ≤ (Cpr * q ^ 2 + 2) * h := by nlinarith
    calc cq * (1 + (supDist x y : ℝ)) ≤ 1 / (Cpr * q ^ 2 + 2) * ((Cpr * q ^ 2 + 2) * h) :=
          mul_le_mul hc1 h1 (by positivity) (by positivity)
      _ = h := by
          have : Cpr * q ^ 2 + 2 ≠ 0 := by positivity
          field_simp
  · have h1 : cq ≤ (1 + (supDist x y : ℝ) / (Cpr * q * h)) ^ (-q) :=
      hc2.trans (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
    unfold M6.sqProfile
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · unfold M6.sqProfile
    rw [one_div]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith))

/-- `∫_{b-T}^{s₁} (b-s)^r ds ≤ T^{r+1}/(r+1)` for `-1 < r`, when `0 < b - s₁ ≤ T`. -/
private lemma integral_sub_rpow_le {b T s₁ r : ℝ} (hr : -1 < r) (ha : 0 < b - s₁) (haT : b - s₁ ≤ T) :
    IntegrableOn (fun s => (b - s) ^ r) (Icc (b - T) s₁) ∧
      ∫ s in Icc (b - T) s₁, (b - s) ^ r ≤ T ^ (r + 1) / (r + 1) := by
  have hle : b - T ≤ s₁ := by linarith
  have hint : IntervalIntegrable (fun s => (b - s) ^ r) volume (b - T) s₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    refine ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl ?_
    have := hs.2
    exact (by linarith : (0 : ℝ) < b - s).ne'
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 hint, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_left (fun u => u ^ r) b, sub_sub_cancel, integral_rpow (Or.inl hr)]
  have h1 : 0 ≤ (b - s₁) ^ (r + 1) := Real.rpow_nonneg ha.le _
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem proof : QD.M6NearClaim.Stmt := by
  intro Cpr hC q hq
  have hC0 : 0 < Cpr := by linarith
  have hq0 : 0 < q := by linarith
  set cq : ℝ := min (1 / (Cpr * q ^ 2 + 2)) ((1 + q) ^ (-q)) with hcqdef
  have hcq : 0 < cq := lt_min (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨cq, 2 / cq ^ 2 + 4 / cq, hcq, by positivity, ?_⟩
  intro η x y hη hη1 ℓ F
  have hℓ : (0 : ℝ) ≤ ℓ := by positivity
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 - s + η → ¬ M6.IsFarTime Cpr q η x y s →
      cq * (1 + ℓ) ≤ heightLength (1 - s) η ∧ cq / (1 + ℓ) ≤ M6.sqProfile Cpr q (heightLength (1 - s) η) x y ∧
      M6.sqProfile Cpr q (heightLength (1 - s) η) x y ≤ 1 / (1 + ℓ) := by
    intro s hs0 hs1 hτ hfar
    refine near_bounds hC hq (min_le_left _ _) (min_le_right _ _) ?_ x y ?_
    · have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ heightLength (1 - s) η :=
        Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by norm_num)
      have h3 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
      have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
      linarith
    · exact lt_of_not_ge hfar
  refine ⟨key, fun s₁ hs₁ ha => ?_⟩
  intro N
  set b : ℝ := 1 + η with hb
  set T : ℝ := ((cq * (1 + ℓ)) ^ 2)⁻¹ with hT
  have hcl : 0 < cq * (1 + ℓ) := by positivity
  have hT0 : 0 < T := by positivity
  have hmeasF : Measurable F := by
    simp only [F, heightLength, M6.sqProfile]
    fun_prop
  have hmeasN : MeasurableSet N := by
    have : N = Ici 0 ∩ Iic s₁ ∩ {s | Cpr * q ^ 2 * heightLength (1 - s) η ≤ supDist x y}ᶜ := by
      ext s
      simp [N, M6.IsFarTime, and_assoc]
    rw [this]
    refine (measurableSet_Ici.inter measurableSet_Iic).inter (measurableSet_le ?_ measurable_const).compl
    unfold heightLength
    fun_prop
  have hτ : ∀ s ∈ N, b - s₁ ≤ b - s ∧ b - s ≤ T := by
    rintro s ⟨hs0, hs1, hfar⟩
    have hτ0 : 0 < 1 - s + η := by linarith
    refine ⟨by linarith, ?_⟩
    have h1 := (key s hs0 (hs1.trans hs₁) hτ0 hfar).1
    have h2 : (cq * (1 + ℓ)) ^ 2 ≤ (1 - s + η)⁻¹ := by
      have h3 : heightLength (1 - s) η ^ 2 = (1 - s + η)⁻¹ := by
        rw [heightLength, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le, ← Real.rpow_neg_one]
        norm_num
      rw [← h3]
      exact pow_le_pow_left₀ hcl.le h1 2
    have h4 := inv_anti₀ (by positivity) h2
    rw [inv_inv] at h4
    rw [hb, hT]
    linarith
  rcases N.eq_empty_or_nonempty with hN | ⟨s₀, hs₀⟩
  · rw [hN]
    refine ⟨integrableOn_empty, ?_⟩
    rw [setIntegral_empty]
    positivity
  have haT : b - s₁ ≤ T := (hτ s₀ hs₀).1.trans (hτ s₀ hs₀).2
  have ha0 : 0 < b - s₁ := by linarith
  obtain ⟨hi1, hv1⟩ := integral_sub_rpow_le (r := -(1 / 2)) (by norm_num) ha0 haT
  obtain ⟨hi2, hv2⟩ := integral_sub_rpow_le (r := -(3 / 4)) (by norm_num) ha0 haT
  set A : ℝ := (1 + ℓ) / cq with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ → ℝ := fun s => A * (b - s) ^ (-(1 / 2) : ℝ) + √A * (b - s) ^ (-(3 / 4) : ℝ) with hBdef
  have hBint : IntegrableOn B (Icc (b - T) s₁) := (hi1.const_mul A).add (hi2.const_mul (√A))
  have hsub : N ⊆ Icc (b - T) s₁ := fun s hs => ⟨by linarith [(hτ s hs).2], hs.2.1⟩
  have hFB : ∀ s ∈ N, 0 ≤ F s ∧ F s ≤ B s := by
    intro s hs
    obtain ⟨hs0, hs1, hfar⟩ := hs
    have hτ0 : 0 < 1 - s + η := by linarith
    have hbs : b - s = 1 - s + η := by rw [hb]; ring
    have hf := (key s hs0 (hs1.trans hs₁) hτ0 hfar).2.1
    have hfA : A⁻¹ ≤ M6.sqProfile Cpr q (heightLength (1 - s) η) x y := by
      rw [hA, inv_div]
      exact hf
    have hf0 : 0 < M6.sqProfile Cpr q (heightLength (1 - s) η) x y := (inv_pos.2 hA0).trans_le hfA
    have hh0 : 0 ≤ heightLength (1 - s) η := Real.rpow_nonneg hτ0.le _
    have h32 : heightLength (1 - s) η ^ (3 / 2 : ℝ) = (b - s) ^ (-(3 / 4) : ℝ) := by
      rw [heightLength, ← Real.rpow_mul hτ0.le, hbs]
      norm_num
    have h12 : heightLength (1 - s) η = (b - s) ^ (-(1 / 2) : ℝ) := by rw [heightLength, hbs]
    refine ⟨add_nonneg (div_nonneg hh0 hf0.le) (div_nonneg (Real.rpow_nonneg hh0 _) (Real.sqrt_nonneg _)), ?_⟩
    refine add_le_add ?_ ?_
    · rw [← h12, div_eq_mul_inv, mul_comm A]
      exact mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ hA0 hfA) hh0
    · rw [h32, div_eq_mul_inv, mul_comm (√A)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by rw [hbs]; exact hτ0.le) _)
      rw [← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (inv_le_of_inv_le₀ hA0 hfA)
  have hFint : IntegrableOn F N := by
    refine Integrable.mono' (hBint.mono_set hsub) hmeasF.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hmeasN).2 (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_of_nonneg (hFB s hs).1]
    exact (hFB s hs).2
  refine ⟨hFint, ?_⟩
  have hB0 : ∀ s ∈ Icc (b - T) s₁, 0 ≤ B s := by
    intro s hs
    have : 0 ≤ b - s := by linarith [hs.2]
    exact add_nonneg (mul_nonneg hA0.le (Real.rpow_nonneg this _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg this _))
  have hsqT : T ^ (-(1 / 2) + 1 : ℝ) = (cq * (1 + ℓ))⁻¹ := by
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hT, Real.sqrt_inv, Real.sqrt_sq hcl.le]
  have hfoT : T ^ (-(3 / 4) + 1 : ℝ) = (√(cq * (1 + ℓ)))⁻¹ := by
    rw [show (-(3 / 4) + 1 : ℝ) = (1 / 2) * (1 / 2) by norm_num, Real.rpow_mul hT0.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, hT, Real.sqrt_inv, Real.sqrt_sq hcl.le, Real.sqrt_inv]
  have hsA : √A / √(cq * (1 + ℓ)) = cq⁻¹ := by
    rw [← Real.sqrt_div hA0.le, show A / (cq * (1 + ℓ)) = cq⁻¹ ^ 2 by
      rw [hA]
      have : (1 + ℓ) ≠ 0 := by positivity
      field_simp, Real.sqrt_sq (inv_nonneg.2 hcq.le)]
  calc ∫ s in N, F s ≤ ∫ s in N, B s :=
        setIntegral_mono_on hFint (hBint.mono_set hsub) hmeasN fun s hs => (hFB s hs).2
    _ ≤ ∫ s in Icc (b - T) s₁, B s :=
        setIntegral_mono_set hBint ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hB0))
          hsub.eventuallyLE
    _ = A * (∫ s in Icc (b - T) s₁, (b - s) ^ (-(1 / 2) : ℝ)) +
          √A * ∫ s in Icc (b - T) s₁, (b - s) ^ (-(3 / 4) : ℝ) := by
        rw [hBdef, integral_add (hi1.const_mul A) (hi2.const_mul (√A)), integral_const_mul, integral_const_mul]
    _ ≤ A * (T ^ (-(1 / 2) + 1 : ℝ) / (-(1 / 2) + 1)) + √A * (T ^ (-(3 / 4) + 1 : ℝ) / (-(3 / 4) + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hv1 hA0.le) (mul_le_mul_of_nonneg_left hv2 (Real.sqrt_nonneg _))
    _ = 2 / cq ^ 2 + 4 / cq := by
        rw [hsqT, hfoT]
        have h1 : (1 + ℓ) ≠ 0 := by positivity
        have h2 : A * (cq * (1 + ℓ))⁻¹ = (cq ^ 2)⁻¹ := by
          rw [hA]
          field_simp
        have h3 : √A * (√(cq * (1 + ℓ)))⁻¹ = cq⁻¹ := by rw [← div_eq_mul_inv, hsA]
        rw [show A * ((cq * (1 + ℓ))⁻¹ / (-(1 / 2) + 1)) = 2 * (A * (cq * (1 + ℓ))⁻¹) by ring,
          show √A * ((√(cq * (1 + ℓ)))⁻¹ / (-(3 / 4) + 1)) = 4 * (√A * (√(cq * (1 + ℓ)))⁻¹) by ring,
          h2, h3]
        ring

end QD.M6NearClaim
