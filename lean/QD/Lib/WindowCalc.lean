module

public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import QD.Lib.CalcResolvent

/-!
# Library: the Borel calculus on windowed functions

proof of Proposition 19.3. A *window* on `[j₁, j₂]` is a bounded Borel function vanishing off `[j₁, j₂]`. Since
`(s - i)⁻¹(H) (H - i) = 1` on the domain (`QD.Lib.CalcResolvent`), `F(H) H v = (F(s) s)(H) v` for bounded Borel `F` with `F(s) s` bounded.
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate

namespace QD.Lib.WindowCalc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- Bounded Borel functions. -/
@[expose] def BddBorel (F : ℝ → ℂ) : Prop :=
  Measurable F ∧ ∃ C : ℝ, ∀ s, ‖F s‖ ≤ C

lemma BddBorel.mul {F G : ℝ → ℂ} (hF : BddBorel F) (hG : BddBorel G) : BddBorel fun s => F s * G s := by
  obtain ⟨CF, hCF⟩ := hF.2
  obtain ⟨CG, hCG⟩ := hG.2
  refine ⟨hF.1.mul hG.1, CF * CG, fun s => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hCF s) (hCG s) (norm_nonneg _) ((norm_nonneg _).trans (hCF s))

lemma BddBorel.conj {F : ℝ → ℂ} (hF : BddBorel F) : BddBorel fun s => starRingEnd ℂ (F s) := by
  obtain ⟨C, hC⟩ := hF.2
  exact ⟨continuous_conj.measurable.comp hF.1, C, fun s => (Complex.norm_conj _).trans_le (hC s)⟩

/-- A bounded Borel function vanishing off `[j₁, j₂]`. -/
@[expose] def Window (j₁ j₂ : ℝ) (F : ℝ → ℂ) : Prop :=
  BddBorel F ∧ ∀ s, s ∉ Set.Icc j₁ j₂ → F s = 0

lemma Window.mul_continuous {j₁ j₂ : ℝ} {F G : ℝ → ℂ} (hF : Window j₁ j₂ F) (hG : Continuous G) :
    Window j₁ j₂ fun s => F s * G s := by
  obtain ⟨CF, hCF⟩ := hF.1.2
  obtain ⟨CG, hCG⟩ := (isCompact_Icc (a := j₁) (b := j₂)).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨⟨hF.1.1.mul hG.measurable, max 0 (CF * CG), fun s => ?_⟩, fun s hs => by simp only [hF.2 s hs, zero_mul]⟩
  by_cases hs : s ∈ Set.Icc j₁ j₂
  · rw [norm_mul]
    exact (mul_le_mul (hCF s) (hCG s hs) (norm_nonneg _) ((norm_nonneg _).trans (hCF s))).trans (le_max_right _ _)
  · simp only [hF.2 s hs, zero_mul, norm_zero]
    exact le_max_left _ _

variable (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ)

include hAlg hΦ

lemma calc_mul {F G : ℝ → ℂ} (hF : BddBorel F) (hG : BddBorel G) (u : E) :
    Φ (fun s => F s * G s) u = Φ F (Φ G u) := by
  have h := ((hAlg E A Φ hΦ).2 F G hF.1 hF.2 hG.1 hG.2).2.2.1
  exact congrArg (fun T : E →L[ℂ] E => T u) h

lemma calc_add {F G : ℝ → ℂ} (hF : BddBorel F) (hG : BddBorel G) (u : E) :
    Φ (fun s => F s + G s) u = Φ F u + Φ G u := by
  have h := ((hAlg E A Φ hΦ).2 F G hF.1 hF.2 hG.1 hG.2).1
  exact congrArg (fun T : E →L[ℂ] E => T u) h

lemma calc_smul {F : ℝ → ℂ} (hF : BddBorel F) (c : ℂ) (u : E) : Φ (fun s => c * F s) u = c • Φ F u := by
  have h := ((hAlg E A Φ hΦ).2 F F hF.1 hF.2 hF.1 hF.2).2.1 c
  exact congrArg (fun T : E →L[ℂ] E => T u) h

lemma calc_adjoint {F : ℝ → ℂ} (hF : BddBorel F) (u v : E) :
    ⟪Φ F u, v⟫_ℂ = ⟪u, Φ (fun s => starRingEnd ℂ (F s)) v⟫_ℂ := by
  have h := ((hAlg E A Φ hΦ).2 F F hF.1 hF.2 hF.1 hF.2).2.2.2.1
  rw [h, ContinuousLinearMap.adjoint_inner_right]

/-- `F(A) A v = (F(s) s)(A) v` for `v` in the domain. -/
lemma calc_apply {F G : ℝ → ℂ} (hF : BddBorel F) (hG : BddBorel G) (hFG : ∀ s : ℝ, G s = F s * s) (v : A.domain) :
    Φ F (A v) = Φ G v := by
  set r : ℝ → ℂ := fun s => ((s : ℂ) - I)⁻¹ with hr
  have hbr : BddBorel r := by
    refine ⟨(Complex.measurable_ofReal.sub_const _).inv, 1, fun s => ?_⟩
    rw [hr, norm_inv]
    refine inv_le_one_of_one_le₀ (le_trans ?_ (Complex.abs_im_le_norm _))
    simp
  set y : E := A v - I • (v : E) with hy
  have hv : Φ r y = v := QD.Lib.CalcResolvent.calculus_sub hΦ (z := I) (by simp) v
  have hIF : BddBorel fun s => I * (F s * r s) := BddBorel.mul ⟨measurable_const, _, fun _ => le_rfl⟩ (hF.mul hbr)
  have hfun : (fun s => G s * r s) = fun s => F s + I * (F s * r s) := by
    funext s
    have h0 : (s : ℂ) - I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
    rw [hFG, hr]
    field_simp
    ring
  have hAv : A v = y + I • (v : E) := by rw [hy, sub_add_cancel]
  calc Φ F (A v) = Φ F y + I • Φ F (Φ r y) := by rw [hv, hAv, map_add, map_smul]
    _ = Φ (fun s => F s + I * (F s * r s)) y := by
      rw [calc_add hAlg hΦ hF hIF, calc_smul hAlg hΦ (hF.mul hbr), calc_mul hAlg hΦ hF hbr]
    _ = Φ G (Φ r y) := by rw [← hfun, calc_mul hAlg hΦ hG hbr]
    _ = Φ G v := by rw [hv]

end QD.Lib.WindowCalc
