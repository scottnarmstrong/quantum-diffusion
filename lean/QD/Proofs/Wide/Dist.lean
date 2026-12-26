module

public import QD.Defs.Observables.Laws
public import QD.Lib.FourierCompare
public import QD.Statements.M16.M16Partition
public import QD.Proofs.Wide.Arith

/-!
# Proposition 22.3, Step 5: from characteristic functions to `d_BL`

proof of Proposition 22.2. With the partition `ζ_Q = ζ(R(· - u))` of Lemma 22.5 at `R = r^b`, the test `g = ζ²` is
smooth with compact support; its transform is integrable with all moments, so if the characteristic functions differ by at most
`ε` on `{|q| ≤ T}`, every `|∫ ζ_Q² d(ν₁ - ν₂)|` is at most `ε ‖𝓕g‖₁ + 2 (2πR/T)^N ∫ |ξ|^N |𝓕g|`.
-/

@[expose] public section

open MeasureTheory Complex Real
open scoped FourierTransform ContDiff

namespace QD.Wide

open QD.Lib.FourierCompare

/-- The complex test `ζ²`. -/
noncomputable def sqTest (ζ : R3 → ℝ) (x : R3) : ℂ :=
  ((ζ x ^ 2 : ℝ) : ℂ)

lemma contDiff_sqTest {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (sqTest ζ) :=
  Complex.ofRealCLM.contDiff.comp (hζ.pow 2)

lemma hasCompactSupport_sqTest {ζ : R3 → ℝ} (hζ : HasCompactSupport ζ) : HasCompactSupport (sqTest ζ) :=
  hζ.comp_left (g := fun y : ℝ => ((y ^ 2 : ℝ) : ℂ)) (by simp)

/-- **The comparison of one partition integral.** -/
lemma abs_partition_sub_le {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (ν₁ ν₂ : Measure R3)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {R ε T : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hT : 0 < T)
    (hch : ∀ t : R3, ‖t‖ ≤ T → ‖charFun ν₁ t - charFun ν₂ t‖ ≤ ε) (N : ℕ) (u : R3) :
    |∫ x, ζ (R • (x - u)) ^ 2 ∂ν₁ - ∫ x, ζ (R • (x - u)) ^ 2 ∂ν₂| ≤
      ε * (∫ ξ, ‖𝓕 (sqTest ζ) ξ‖) + 2 * ((2 * π / (T / R)) ^ N * ∫ ξ, ‖ξ‖ ^ N * ‖𝓕 (sqTest ζ) ξ‖) := by
  have hg := contDiff_sqTest hζ
  have hgc := hasCompactSupport_sqTest hζc
  obtain ⟨hFi, hFN⟩ := fourier_integrable_of_contDiff hg hgc N
  have hgi : Integrable (sqTest ζ) := hg.continuous.integrable_of_hasCompactSupport hgc
  have h := norm_integral_comp_sub_le ν₁ ν₂ hg.continuous hgi hFi hR hε hch u
  have e : ∀ ν : Measure R3, ∫ x, sqTest ζ (R • (x - u)) ∂ν = ((∫ x, ζ (R • (x - u)) ^ 2 ∂ν : ℝ) : ℂ) := fun ν => by
    change ∫ x, ((ζ (R • (x - u)) ^ 2 : ℝ) : ℂ) ∂ν = _
    exact integral_ofReal
  rw [e, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans ?_
  simp only [probReal_univ]
  gcongr
  · norm_num
  · exact setIntegral_tail_le N hFN hFi (div_pos hT hR)

/-- Markov: `ν{|x| > A} ≤ ∫ (1 + |x|)^n dν / A` for `A > 0`, `n ≥ 1`. -/
lemma measureReal_norm_gt_le {ν : Measure R3} [IsFiniteMeasure ν] {n : ℕ} (hn : 1 ≤ n) (hi : Integrable (fun x : R3 => (1 + ‖x‖) ^ n) ν)
    {A : ℝ} (hA : 0 < A) : ν.real {x | A < ‖x‖} ≤ (∫ x, (1 + ‖x‖) ^ n ∂ν) / A := by
  rw [le_div_iff₀ hA, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hi A)
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)) hA.le
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have h1 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ n := le_self_pow₀ (by linarith [norm_nonneg x]) (by omega)
  linarith

/-- **Step 5 on the event**: `d_BL(ν₁, ν₂) ≤ K r^{-β/200}`, `R = r^{β/200}`, `T = r^{β/80}`. -/
theorem dBL_event (hP : QD.M16Partition.Stmt) {β : ℝ} (hβ : 0 < β) {A B : ℝ} (hA : 0 ≤ A) :
    ∃ K R₀ : ℝ, 0 ≤ K ∧ ∀ r : ℝ, R₀ ≤ r → ∀ (ν₁ ν₂ : Measure R3), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      (∀ q : R3, ‖q‖ ≤ r ^ (β / 80) → ‖charFun ν₁ q - charFun ν₂ q‖ ≤ A * r ^ (-(β / 16) + β / 10 ^ 6)) →
      Integrable (fun x : R3 => (1 + ‖x‖) ^ 8) ν₂ → ∫ x, (1 + ‖x‖) ^ 8 ∂ν₂ ≤ B →
      dBL ν₁ ν₂ ≤ K * r ^ (-(β / 200)) := by
  obtain ⟨CP, ζ, hζ, hζc, -, hPR⟩ := hP
  obtain ⟨F₁, hF₁d⟩ : ∃ F, F = ∫ ξ, ‖𝓕 (sqTest ζ) ξ‖ := ⟨_, rfl⟩
  obtain ⟨F₇, hF₇d⟩ : ∃ F, F = ∫ ξ, ‖ξ‖ ^ 7 * ‖𝓕 (sqTest ζ) ξ‖ := ⟨_, rfl⟩
  have hF₁ : 0 ≤ F₁ := hF₁d ▸ integral_nonneg fun _ => norm_nonneg _
  have hF₇ : 0 ≤ F₇ := hF₇d ▸ integral_nonneg fun _ => by positivity
  obtain ⟨CP', hCP'⟩ : ∃ c, c = max CP 0 := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ c, c = max B 0 := ⟨_, rfl⟩
  have hCP0 : 0 ≤ CP' := hCP' ▸ le_max_right _ _
  have hB0 : 0 ≤ B' := hB' ▸ le_max_right _ _
  have hK0 : 0 ≤ CP' + B' + CP' * A * F₁ + 2 * CP' * (2 * π) ^ 7 * F₇ := by positivity
  refine ⟨CP' + B' + CP' * A * F₁ + 2 * CP' * (2 * π) ^ 7 * F₇, max 1 (max 2 0 ^ (β / 200)⁻¹), hK0, ?_⟩
  intro r hr ν₁ ν₂ hν₁ hν₂ hch hi hB
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = β / 200 := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = r ^ b := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := by rw [hRd, hb]; exact le_rpow_of_ge (by positivity) hr
  have hR0 : 0 < R := by linarith
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = r ^ (β / 80) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTd]; positivity
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = A * r ^ (-(β / 16) + β / 10 ^ 6) := ⟨_, rfl⟩
  have hε : 0 ≤ ε := by rw [hεd]; positivity
  have hch' : ∀ t : R3, ‖t‖ ≤ T → ‖charFun ν₁ t - charFun ν₂ t‖ ≤ ε := fun t ht => by
    rw [hεd]; exact hch t (hTd ▸ ht)
  obtain ⟨U, -, -, hU⟩ := hPR R hR2
  have hm : ∀ u ∈ U, |∫ x, ζ (R • (x - u)) ^ 2 ∂ν₁ - ∫ x, ζ (R • (x - u)) ^ 2 ∂ν₂| ≤
      ε * F₁ + 2 * ((2 * π / (T / R)) ^ 7 * F₇) := fun u _ => by
    rw [hF₁d, hF₇d]; exact abs_partition_sub_le hζ hζc ν₁ ν₂ hR0 hε hT0 hch' 7 u
  have hd := hU ν₁ ν₂ hν₁ hν₂ _ hm
  have hrb : 0 ≤ r ^ (-b) := by positivity
  -- the tail of `ν₂`
  have htail : 2 * (ν₂ {x | 2 * R < ‖x‖}).toReal ≤ B' * r ^ (-b) := by
    have h := measureReal_norm_gt_le (by norm_num) hi (by positivity : (0 : ℝ) < 2 * R)
    rw [measureReal_def] at h
    have h2 : (∫ x, (1 + ‖x‖) ^ 8 ∂ν₂) / (2 * R) ≤ B' / (2 * R) :=
      div_le_div_of_nonneg_right (hB.trans (hB' ▸ le_max_left _ _)) (by positivity)
    have h3 : r ^ (-b) = R⁻¹ := by rw [hRd]; exact Real.rpow_neg hr0.le b
    rw [h3]
    calc 2 * (ν₂ {x | 2 * R < ‖x‖}).toReal ≤ 2 * (B' / (2 * R)) := by linarith
      _ = B' * R⁻¹ := by field_simp
  have hRinv : CP * R⁻¹ ≤ CP' * r ^ (-b) := by
    rw [hRd, Real.rpow_neg hr0.le]
    exact mul_le_mul_of_nonneg_right (hCP' ▸ le_max_left _ _) (by positivity)
  have hR6 : R ^ 6 = r ^ (6 * b) := by
    rw [hRd, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    ring_nf
  have hpow1 : R ^ 6 * ε ≤ A * r ^ (-b) := by
    rw [hR6, hεd, mul_left_comm, ← Real.rpow_add hr0]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le hr1 (by rw [hb]; linarith)) hA
  have hpow2 : R ^ 6 * (2 * π / (T / R)) ^ 7 ≤ (2 * π) ^ 7 * r ^ (-b) := by
    have e1 : 2 * π / (T / R) = 2 * π * r ^ (b - β / 80) := by
      rw [Real.rpow_sub hr0, hTd, hRd]
      field_simp
    rw [e1, mul_pow, hR6, mul_left_comm, ← Real.rpow_natCast (r ^ (b - β / 80)), ← Real.rpow_mul hr0.le,
      ← Real.rpow_add hr0]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le hr1 (by rw [hb]; push_cast; linarith)) (by positivity)
  have hCP : CP * R ^ 6 ≤ CP' * R ^ 6 := mul_le_mul_of_nonneg_right (hCP' ▸ le_max_left _ _) (by positivity)
  have hm0 : 0 ≤ ε * F₁ + 2 * ((2 * π / (T / R)) ^ 7 * F₇) := by positivity
  have hfin : CP * R⁻¹ + 2 * (ν₂ {x | 2 * R < ‖x‖}).toReal + CP * R ^ 6 * (ε * F₁ + 2 * ((2 * π / (T / R)) ^ 7 * F₇))
      ≤ (CP' + B' + CP' * A * F₁ + 2 * CP' * (2 * π) ^ 7 * F₇) * r ^ (-b) := by
    have h1 : 0 ≤ CP' * F₁ := mul_nonneg hCP0 hF₁
    have h2 : 0 ≤ 2 * CP' * F₇ := by positivity
    calc CP * R⁻¹ + 2 * (ν₂ {x | 2 * R < ‖x‖}).toReal + CP * R ^ 6 * (ε * F₁ + 2 * ((2 * π / (T / R)) ^ 7 * F₇))
        ≤ CP' * r ^ (-b) + B' * r ^ (-b) + CP' * R ^ 6 * (ε * F₁ + 2 * ((2 * π / (T / R)) ^ 7 * F₇)) :=
          add_le_add (add_le_add hRinv htail) (mul_le_mul_of_nonneg_right hCP hm0)
      _ = CP' * r ^ (-b) + B' * r ^ (-b) + CP' * F₁ * (R ^ 6 * ε) +
            2 * CP' * F₇ * (R ^ 6 * (2 * π / (T / R)) ^ 7) := by ring
      _ ≤ CP' * r ^ (-b) + B' * r ^ (-b) + CP' * F₁ * (A * r ^ (-b)) +
            2 * CP' * F₇ * ((2 * π) ^ 7 * r ^ (-b)) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow1 h1)) (mul_le_mul_of_nonneg_left hpow2 h2)
      _ = _ := by ring
  rw [← hb]
  exact hd.trans hfin

end QD.Wide
