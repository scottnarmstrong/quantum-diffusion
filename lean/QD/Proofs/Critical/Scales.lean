module

public import QD.Lib.DMGood
public import QD.Lib.BoundaryLevels
public import QD.Proofs.Critical.Asymptotics
public import QD.Defs.Observables.Laws
public import QD.Defs.M13.Level
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 22.2: the scales of one level, the widths, the diffusion matrix and the moments of `ρ_t`

proof of Proposition 22.2: at the level `J` of `r` the widths `r^{-2} ≤ δ ≤ r^{-2+β}` give `1 ≤ r²δ ≤ J^σ`; the level
grows with `r`; `𝒟_M(E)` is symmetric with `0 ⪯ 𝒟 ⪯ 3` for large `M`; the moments of `ρ_t` of Lemma 22.4 are bounded uniformly in
`|x₀| ≤ C_supp r`, `|t| ≤ T` and the width.
-/

@[expose] public section

open Filter Topology

namespace QD.Critical

lemma one_le_sq_mul {r δ : ℝ} (hr : 0 < r) (h : r ^ (-2 : ℝ) ≤ δ) : 1 ≤ r ^ 2 * δ := by
  have h2 : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  calc (1 : ℝ) = r ^ 2 * r ^ (-2 : ℝ) := h2.symm
    _ ≤ r ^ 2 * δ := by gcongr

lemma sq_mul_le {r δ β : ℝ} (hr : 0 < r) (h : δ ≤ r ^ (-2 + β)) : r ^ 2 * δ ≤ r ^ β := by
  have h2 : r ^ 2 * r ^ (-2 + β) = r ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  calc r ^ 2 * δ ≤ r ^ 2 * r ^ (-2 + β) := by gcongr
    _ = r ^ β := h2

/-- The largest width is at most `δ_max` once `r ≥ 1/δ_max`. -/
lemma rpow_width_le {r β δmax : ℝ} (hr : 1 ≤ r) (hβ : β < 1) (hδ : 0 < δmax) (hrδ : δmax⁻¹ ≤ r) :
    r ^ (-2 + β) ≤ δmax := by
  have hr0 : 0 < r := by linarith
  calc r ^ (-2 + β) ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    _ = r⁻¹ := Real.rpow_neg_one r
    _ ≤ δmax := by
        rw [inv_le_comm₀ hr0 hδ]
        exact hrδ

/-- `r^{-1} ≤ r^{-β/10⁵}`. -/
lemma inv_le_rpow_neg {r β : ℝ} (hr : 1 ≤ r) (hβ : β < 1 / 10) : r⁻¹ ≤ r ^ (-(β / 10 ^ 5)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- The level grows with `r`. -/
lemma le_lengthJ_of_level {M : ℕ} {B r J₁ : ℝ} (hB : 0 < B) (hB1 : 1 ≤ B) {j : ℕ}
    (hj : IsLevelOf M B r j) (hr : J₁ ^ (200 * B) ≤ r) : J₁ ≤ lengthJ M B j := by
  have hJ := (QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1).2 j
  by_contra h
  push Not at h
  have := Real.rpow_lt_rpow (by linarith) h (by positivity : (0 : ℝ) < 200 * B)
  linarith [hj.2]

lemma isLoewnerBetween_of_goodDM {D : Matrix (Fin 3) (Fin 3) ℝ} (h : QD.Lib.DMGood.GoodDM D) :
    D.IsSymm ∧ IsLoewnerBetween 0 3 D :=
  ⟨h.1, fun ξ => ⟨by simpa using (h.2 ξ).1, (h.2 ξ).2⟩⟩

/-- `C M^{-0.38} ≤ 1/2` for large `M`. -/
lemma eventually_rate_le (C : ℝ) : ∃ M₂ : ℕ, ∀ M : ℕ, M₂ ≤ M → C * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ 1 / 2 := by
  have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(0.38 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < 1 / (2 * (|C| + 1)) := by positivity
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨M₂, fun M hM => ?_⟩
  have h1 := hM₂ M hM
  have h0 : 0 ≤ (M : ℝ) ^ (-(0.38 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have h2 : C * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ (|C| + 1) * (M : ℝ) ^ (-(0.38 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) h0
  have h3 : (|C| + 1) * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ (|C| + 1) * (1 / (2 * (|C| + 1))) :=
    mul_le_mul_of_nonneg_left h1.le (by positivity)
  have h4 : (|C| + 1) * (1 / (2 * (|C| + 1))) = 1 / 2 := by
    field_simp
  linarith

/-- The moment bound of Lemma 22.4, uniform in `|x₀| ≤ C_supp r`, `|t| ≤ T` and `r²δ ≥ 1`. -/
lemma moment_bound {I C p Csupp T r t δ : ℝ} (x₀ : Site) (hp : 0 < p) (hr : 0 < r) (hx : Site.norm x₀ ≤ Csupp * r)
    (ht : |t| ≤ T) (hδ : 1 ≤ r ^ 2 * δ)
    (hI : I ≤ C * (‖r⁻¹ • Site.toE x₀‖ ^ p + |t| ^ (p / 2) + (r ^ 2 * δ) ^ (-(p / 2)))) :
    I ≤ max C 0 * (Csupp ^ p + T ^ (p / 2) + 1) := by
  have hn : ‖r⁻¹ • Site.toE x₀‖ ≤ Csupp := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_comm]
    exact hx
  have h1 : ‖r⁻¹ • Site.toE x₀‖ ^ p ≤ Csupp ^ p := Real.rpow_le_rpow (norm_nonneg _) hn hp.le
  have h2 : |t| ^ (p / 2) ≤ T ^ (p / 2) := Real.rpow_le_rpow (abs_nonneg _) ht (by positivity)
  have h3 : (r ^ 2 * δ) ^ (-(p / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hδ (by linarith)
  have hX0 : 0 ≤ ‖r⁻¹ • Site.toE x₀‖ ^ p + |t| ^ (p / 2) + (r ^ 2 * δ) ^ (-(p / 2)) := by positivity
  calc I ≤ C * (‖r⁻¹ • Site.toE x₀‖ ^ p + |t| ^ (p / 2) + (r ^ 2 * δ) ^ (-(p / 2))) := hI
    _ ≤ max C 0 * (‖r⁻¹ • Site.toE x₀‖ ^ p + |t| ^ (p / 2) + (r ^ 2 * δ) ^ (-(p / 2))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
    _ ≤ max C 0 * (Csupp ^ p + T ^ (p / 2) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

end QD.Critical

namespace QD.Critical

/-- `(J^a)^n = J^{an}`. -/
lemma rpow_pow_nat {J : ℝ} (hJ : 0 ≤ J) (a : ℝ) (n : ℕ) : (J ^ a) ^ n = J ^ (a * n) :=
  (Real.rpow_mul_natCast hJ a n).symm

/-- The error of Step 3 is at most `1/2` at a large level. -/
lemma levelError_le_half {σ B β A Cg cV cV' l J r K : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1 / 8000) (hB : 1 < B) (hβ : 0 < β)
    (hβσ : 8000 * B * β ≤ σ) (hA : 0 ≤ A) (hCg : 0 ≤ Cg) (hcV : 0 ≤ cV) (hcV' : cV ≤ cV') (hl : 0 ≤ l) (hJ : 1 ≤ J)
    (hr1 : J ^ (200 : ℝ) ≤ r) (hr2 : r < J ^ (200 * B)) (hK1 : 1 ≤ K) (hK : K ≤ r ^ (β / 10 ^ 7))
    (hbig : 2 * ((1 + A * Cg * (l + 1)) * cV' * (l + 2)) ≤ J ^ (149 * σ)) :
    levelError σ β A Cg cV l J r K ≤ 1 / 2 ∧
      levelError σ β A Cg cV l J r K ≤ (1 + A * Cg * (l + 1)) * cV' * (l + 2) * ((J ^ (σ / 16)) ^ 64)⁻¹ := by
  have hJ0 : 0 < J := by linarith
  have h := levelError_le hσ hσ1 hB hβ hβσ hA hCg hcV hl hJ hr1 hr2 hK1 hK
  set Cε := (1 + A * Cg * (l + 1)) * cV' * (l + 2)
  have hC0 : 0 ≤ (1 + A * Cg * (l + 1)) * (l + 2) := by positivity
  have h' : levelError σ β A Cg cV l J r K ≤ Cε * J ^ (-(149 * σ)) := by
    refine h.trans ?_
    have : (1 + A * Cg * (l + 1)) * cV * (l + 2) ≤ Cε := by
      simp only [Cε]
      nlinarith
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hJ0.le _)
  have hpos : 0 < J ^ (149 * σ) := Real.rpow_pos_of_pos hJ0 _
  refine ⟨h'.trans ?_, h'.trans ?_⟩
  · rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  · have hCε : 0 ≤ Cε := by
      have : 0 ≤ cV' := hcV.trans hcV'
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hCε
    rw [rpow_pow_nat hJ0.le, ← Real.rpow_neg hJ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by push_cast; linarith)

/-- **The final count** at the level `J` of `r`: all the error terms are at most `r^{-σ/(1600B)}`. -/
lemma total_level_le {σ B J r ε Cε C₀ C₂ C₈ τ : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hJ : 1 ≤ J) (hr : 0 < r)
    (hr2 : r < J ^ (200 * B)) (hε : ε ≤ Cε * ((J ^ (σ / 16)) ^ 64)⁻¹) (hτ : τ ≤ ((J ^ (σ / 16)) ^ 4)⁻¹)
    (hCε : 0 ≤ Cε) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hC : 2 * Cε + 5 * C₀ + 5 * C₂ + 10 * C₀ * Cε + 1 + C₈ ≤ (J ^ (σ / 16)) ^ 2) :
    2 * ε + (1 + 4 * (J ^ (σ / 16)) ^ 4) * (C₀ * ((J ^ (σ / 16)) ^ 8)⁻¹ + 2 * (C₂ / (2 * (J ^ (σ / 16)) ^ 8) ^ (2 : ℝ)) +
        C₀ * ((J ^ (σ / 16)) ^ 8) ^ 6 * (2 * ε)) + τ + (J ^ (σ / 16)) ^ (-4 : ℝ) * C₈ ≤ r ^ (-(σ / (1600 * B))) := by
  have hJ0 : 0 < J := by linarith
  have hy : 1 ≤ J ^ (σ / 16) := Real.one_le_rpow hJ (by positivity)
  refine (total_le hy hε hτ hCε hC₀ hC₂ hC).trans ?_
  have h2 : ((J ^ (σ / 16)) ^ 2)⁻¹ = J ^ (-(σ / 8)) := by
    rw [rpow_pow_nat hJ0.le, ← Real.rpow_neg hJ0.le]
    congr 1
    push_cast
    ring
  rw [h2]
  exact rpow_neg_level_le hr hJ hB hσ.le hr2

end QD.Critical
