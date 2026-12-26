module

public import QD.Proofs.Tails.Calc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Proposition 20.1: the profiles and the dependence of the filtered columns on `(E, δ, t)`

The derivatives of the finitely many profiles are bounded; a profile is Lipschitz; the filter `χ((λ - E)/δ)` changes by
`C(|E - E'| + |δ - δ'|)/ρ` when `δ, δ' ≥ ρ`, and the phase `e^{-iτλ}` by `|τ - τ'||λ|` (proof of Proposition 20.1:
"a derivative of the filter in `E` or `δ` gives at most `C/δ`, and the time derivative on its spectral support gives at most
`Cr²`").
-/

@[expose] public section

open scoped ContDiff

namespace QD.Tails

/-- A smooth profile supported in `[-Lb, Lb]` has compact support. -/
lemma hasCompactSupport_of_tsupport {χ : ℝ → ℝ} {Lb : ℝ} (h : tsupport χ ⊆ Set.Icc (-Lb) Lb) : HasCompactSupport χ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) h

/-- The derivatives of a smooth compactly supported profile are bounded. -/
lemma exists_bound_iteratedDeriv {χ : ℝ → ℝ} {Lb : ℝ} (hχ : ContDiff ℝ ∞ χ) (h : tsupport χ ⊆ Set.Icc (-Lb) Lb)
    (i : ℕ) : ∃ K : ℝ, ∀ θ, |iteratedDeriv i χ θ| ≤ K := by
  have hc : HasCompactSupport (iteratedDeriv i χ) := by
    rw [iteratedDeriv_eq_iterate]
    induction i with
    | zero => exact hasCompactSupport_of_tsupport h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.deriv
  obtain ⟨K, hK⟩ := (hχ.continuous_iteratedDeriv i (by exact_mod_cast le_top)).bounded_above_of_compact_support hc
  exact ⟨K, fun θ => by simpa [Real.norm_eq_abs] using hK θ⟩

/-- A common bound of the derivatives up to order `n` of finitely many profiles. -/
lemma exists_bound_list (L : List (ℝ → ℝ)) {Lb : ℝ}
    (hL : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Icc (-Lb) Lb) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ χ ∈ L, ∀ i ≤ n, ∀ θ, |iteratedDeriv i χ θ| ≤ K := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun χ h => by simp at h⟩
  | cons χ L ih =>
    obtain ⟨K₁, hK₁0, hK₁⟩ := ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ)
    have hχ := hL χ List.mem_cons_self
    have hb : ∀ i : Fin (n + 1), ∃ K : ℝ, ∀ θ, |iteratedDeriv i χ θ| ≤ K := fun i =>
      exists_bound_iteratedDeriv hχ.1 hχ.2 i
    choose Kf hKf using hb
    refine ⟨max K₁ (∑ i, |Kf i|), le_max_of_le_left hK₁0, fun ψ hψ i hi θ => ?_⟩
    rcases List.mem_cons.1 hψ with rfl | hψ
    · refine le_max_of_le_right ((hKf ⟨i, Nat.lt_succ_of_le hi⟩ θ).trans ((le_abs_self _).trans ?_))
      exact Finset.single_le_sum (f := fun i => |Kf i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    · exact le_max_of_le_left (hK₁ ψ hψ i hi θ)

/-- A smooth profile with `|χ'| ≤ K₁` is `K₁`-Lipschitz. -/
lemma profile_lipschitz {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {K₁ : ℝ} (hK₁ : ∀ θ, |iteratedDeriv 1 χ θ| ≤ K₁) (a b : ℝ) :
    |χ a - χ b| ≤ K₁ * |a - b| := by
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := χ) (s := Set.univ) (x := b) (y := a) (C := K₁)
    (fun x _ => hd x) (fun x _ => by rw [Real.norm_eq_abs, ← iteratedDeriv_one]; exact hK₁ x) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using h

lemma measurable_filterFn {χ : ℝ → ℝ} (hχ : Continuous χ) (E δ : ℝ) : Measurable (filterFn χ E δ) := by
  unfold filterFn
  exact Complex.continuous_ofReal.measurable.comp (hχ.measurable.comp (by fun_prop))

lemma norm_filterFn_le {χ : ℝ → ℝ} {K : ℝ} (hK : ∀ θ, |χ θ| ≤ K) (E δ s : ℝ) : ‖filterFn χ E δ s‖ ≤ K := by
  rw [filterFn, Complex.norm_real, Real.norm_eq_abs]
  exact hK _

/-- Where an admissible filter is nonzero, the spectral variable lies in `(-2 + margin, 2 - margin)`. -/
lemma mem_of_filterFn_ne {χ : ℝ → ℝ} {margin E δ s : ℝ} (hm : 0 ≤ margin) (hadm : IsAdmissibleCenter margin χ E δ)
    (hδ : 0 < δ) (hs : filterFn χ E δ s ≠ 0) : -2 + margin < s ∧ s < 2 - margin := by
  have hθ : (s - E) / δ ∈ tsupport χ := by
    refine subset_tsupport _ fun h0 => hs ?_
    rw [filterFn, h0, Complex.ofReal_zero]
  have e : E + δ * ((s - E) / δ) = s := by field_simp; ring
  have hup := hadm _ hθ margin (by rw [abs_of_nonneg hm])
  have hlo := hadm _ hθ (-margin) (by rw [abs_neg, abs_of_nonneg hm])
  rw [e] at hup hlo
  constructor <;> linarith [hup.2, hlo.1]

/-- The change of the filter with the centre and the width, for widths at least `ρ`. -/
lemma norm_filterFn_sub_le {χ : ℝ → ℝ} {Lb K₁ : ℝ} (hlip : ∀ a b, |χ a - χ b| ≤ K₁ * |a - b|)
    (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb) (hK₁ : 0 ≤ K₁) (hLb : 0 ≤ Lb) {ρ E E' δ δ' : ℝ} (hρ : 0 < ρ) (hδ : ρ ≤ δ) (hδ' : ρ ≤ δ')
    (s : ℝ) : ‖filterFn χ E δ s - filterFn χ E' δ' s‖ ≤ K₁ * (Lb * |δ - δ'| + |E - E'|) / ρ := by
  have hδ0 : 0 < δ := hρ.trans_le hδ
  have hδ0' : 0 < δ' := hρ.trans_le hδ'
  rw [filterFn, filterFn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set θ := (s - E) / δ with hθ
  set θ' := (s - E') / δ' with hθ'
  -- the difference of the arguments when one of them lies in the support
  have key : ∀ (a a' : ℝ) (e e' d d' : ℝ), 0 < d → 0 < d' → |(s - e) / d| ≤ Lb → ρ ≤ d' →
      |(s - e) / d - (s - e') / d'| ≤ (Lb * |d - d'| + |e - e'|) / ρ := by
    intro _ _ e e' d d' hd hd' hb hρd'
    set X := (s - e) / d with hX
    have hLb : 0 ≤ Lb := (abs_nonneg _).trans hb
    have h1 : X - (s - e') / d' = X * ((d' - d) / d') + (e' - e) / d' := by
      rw [hX]
      field_simp
      ring
    rw [h1]
    calc |X * ((d' - d) / d') + (e' - e) / d'| ≤ |X * ((d' - d) / d')| + |(e' - e) / d'| := abs_add_le _ _
      _ = |X| * |d - d'| / d' + |e - e'| / d' := by
        rw [abs_mul, abs_div (d' - d) d', abs_div (e' - e) d', abs_of_pos hd', abs_sub_comm d' d, abs_sub_comm e' e]
        ring
      _ ≤ Lb * |d - d'| / d' + |e - e'| / d' := by gcongr
      _ = (Lb * |d - d'| + |e - e'|) / d' := by ring
      _ ≤ (Lb * |d - d'| + |e - e'|) / ρ := div_le_div_of_nonneg_left (by positivity) hρ hρd'
  by_cases h1 : χ θ = 0
  · by_cases h2 : χ θ' = 0
    · rw [h1, h2, sub_zero, abs_zero]
      positivity
    · have hb : |θ'| ≤ Lb := abs_le.2 (hsupp (subset_tsupport _ h2))
      have k := key 0 0 E' E δ' δ hδ0' hδ0 hb hδ
      refine (hlip _ _).trans ?_
      rw [abs_sub_comm θ θ', abs_sub_comm δ δ', abs_sub_comm E E']
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left k hK₁
  · have hb : |θ| ≤ Lb := abs_le.2 (hsupp (subset_tsupport _ h1))
    have k := key 0 0 E E' δ δ' hδ0 hδ0' hb hδ'
    refine (hlip _ _).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left k hK₁

/-- The change of the phase `e^{-iτλ}` with `τ`. -/
lemma norm_phase_sub_le (τ τ' s : ℝ) : ‖phase τ s - phase τ' s‖ ≤ |τ - τ'| * |s| := by
  have e : phase τ s - phase τ' s = phase τ' s * (Complex.exp (Complex.I * ((-((τ - τ') * s) : ℝ) : ℂ)) - 1) := by
    unfold phase
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, phase, QD.Lib.PhaseNorm.norm_phase, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul]

/-- The function of the column operator `e^{-iτH} χ((H - E)/δ)`. -/
noncomputable def colFn (χ : ℝ → ℝ) (E δ τ : ℝ) (s : ℝ) : ℂ :=
  phase τ s * filterFn χ E δ s

lemma measurable_colFn {χ : ℝ → ℝ} (hχ : Continuous χ) (E δ τ : ℝ) : Measurable (colFn χ E δ τ) :=
  (measurable_phase τ).mul (measurable_filterFn hχ E δ)

lemma norm_colFn_le {χ : ℝ → ℝ} {K : ℝ} (hK : ∀ θ, |χ θ| ≤ K) (E δ τ s : ℝ) : ‖colFn χ E δ τ s‖ ≤ K := by
  rw [colFn, norm_mul, phase, QD.Lib.PhaseNorm.norm_phase, one_mul]
  exact norm_filterFn_le hK E δ s

/-- The change of the column function between two admissible parameters with widths at least `ρ`. -/
lemma norm_colFn_sub_le {χ : ℝ → ℝ} {Lb K₀ K₁ margin : ℝ} (hK₀ : ∀ θ, |χ θ| ≤ K₀)
    (hlip : ∀ a b, |χ a - χ b| ≤ K₁ * |a - b|) (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb) (hK₁ : 0 ≤ K₁)
    (hLb : 0 ≤ Lb) (hm : 0 ≤ margin) {ρ E E' δ δ' τ τ' : ℝ} (hρ : 0 < ρ) (hδ : ρ ≤ δ) (hδ' : ρ ≤ δ')
    (hadm' : IsAdmissibleCenter margin χ E' δ') (s : ℝ) :
    ‖colFn χ E δ τ s - colFn χ E' δ' τ' s‖ ≤ K₁ * (Lb * |δ - δ'| + |E - E'|) / ρ + 2 * K₀ * |τ - τ'| := by
  have hK₀0 : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ 0)
  have e : colFn χ E δ τ s - colFn χ E' δ' τ' s =
      phase τ s * (filterFn χ E δ s - filterFn χ E' δ' s) + (phase τ s - phase τ' s) * filterFn χ E' δ' s := by
    unfold colFn
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, phase, QD.Lib.PhaseNorm.norm_phase, one_mul]
    exact norm_filterFn_sub_le hlip hsupp hK₁ hLb hρ hδ hδ' s
  · rw [norm_mul]
    by_cases h0 : filterFn χ E' δ' s = 0
    · rw [h0, norm_zero, mul_zero]
      positivity
    · have hs := mem_of_filterFn_ne hm hadm' (hρ.trans_le hδ') h0
      have hs2 : |s| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      calc ‖phase τ s - phase τ' s‖ * ‖filterFn χ E' δ' s‖ ≤ (|τ - τ'| * 2) * K₀ :=
            mul_le_mul ((norm_phase_sub_le τ τ' s).trans (mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)))
              (norm_filterFn_le hK₀ E' δ' s) (norm_nonneg _) (by positivity)
        _ = 2 * K₀ * |τ - τ'| := by ring

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {A : Hil M →ₗ.[ℂ] Hil M}

/-- The column operator is the calculus operator of the column function. -/
lemma colOp_eq (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {K : ℝ} (hK : ∀ θ, |χ θ| ≤ K) (E δ r t : ℝ) :
    colOp Φ χ E δ r t = Φ (colFn χ E δ (r ^ 2 * t)) :=
  evol_comp_calc hAlg hΦ (measurable_filterFn hχ E δ) ⟨K, norm_filterFn_le hK E δ⟩ _

/-- The column operator has norm at most `sup |χ|`. -/
lemma norm_colOp_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {K : ℝ} (hK : ∀ θ, |χ θ| ≤ K) (E δ r t : ℝ) : ‖colOp Φ χ E δ r t‖ ≤ K := by
  rw [colOp_eq hAlg hΦ hχ hK]
  exact norm_calc_le hAlg hΦ (measurable_colFn hχ E δ _) (norm_colFn_le hK E δ _)

/-- The change of the column operator between two admissible parameters with widths at least `ρ`. -/
lemma norm_colOp_sub_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) {χ : ℝ → ℝ} (hχ : Continuous χ) {Lb K₀ K₁ margin : ℝ}
    (hK₀ : ∀ θ, |χ θ| ≤ K₀) (hlip : ∀ a b, |χ a - χ b| ≤ K₁ * |a - b|) (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb)
    (hK₁ : 0 ≤ K₁) (hLb : 0 ≤ Lb) (hm : 0 ≤ margin) {ρ E E' δ δ' r t t' : ℝ} (hρ : 0 < ρ) (hδ : ρ ≤ δ) (hδ' : ρ ≤ δ')
    (hadm' : IsAdmissibleCenter margin χ E' δ') :
    ‖colOp Φ χ E δ r t - colOp Φ χ E' δ' r t'‖ ≤
      K₁ * (Lb * |δ - δ'| + |E - E'|) / ρ + 2 * K₀ * |r ^ 2 * t - r ^ 2 * t'| := by
  rw [colOp_eq hAlg hΦ hχ hK₀, colOp_eq hAlg hΦ hχ hK₀]
  exact norm_calc_sub_le hAlg hΦ (measurable_colFn hχ E δ _) ⟨K₀, norm_colFn_le hK₀ E δ _⟩
    (measurable_colFn hχ E' δ' _) ⟨K₀, norm_colFn_le hK₀ E' δ' _⟩
    (norm_colFn_sub_le hK₀ hlip hsupp hK₁ hLb hm hρ hδ hδ' hadm')

end QD.Tails
