module

public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.UnitaryGroup
public import QD.Defs.Observables.Position
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition 20.2: the Borel calculus facts used in the ("by unitarity and the spectral theorem"). From the three
background statements: the
algebra of the calculus on bounded Borel functions, the unitary group `evol Φ t`, the formula `‖g(A)x‖² = ∫ |g|² dμ_x`, and
the **spectral Fubini** identity `∫ ⟪x, k_p(A) y⟫ dp = ⟪x, (∫ k_p dp)(A) y⟫` for a jointly measurable bounded kernel that is
uniformly integrable in `p` (diagonal by Fubini against the spectral measure, then polarization).
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace

namespace QD.Freeze

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E} {g h : ℝ → ℂ}

/-! ### The algebra -/

lemma calc_mul_apply (hA : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (hh : Measurable h) (hhb : ∃ C : ℝ, ∀ s, ‖h s‖ ≤ C) (x : E) :
    Φ (g * h) x = Φ g (Φ h x) := by
  rw [((hA E A Φ hΦ).2 g h hg hgb hh hhb).2.2.1]
  rfl

lemma calc_smul (hA : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (c : ℂ) : Φ (c • g) = c • Φ g :=
  ((hA E A Φ hΦ).2 g g hg hgb hg hgb).2.1 c

lemma calc_sub (hA : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (hh : Measurable h) (hhb : ∃ C : ℝ, ∀ s, ‖h s‖ ≤ C) :
    Φ (g - h) = Φ g - Φ h := by
  obtain ⟨C, hC⟩ := hhb
  have hm : Measurable ((-1 : ℂ) • h) := hh.const_smul _
  have hmb : ∃ C : ℝ, ∀ s, ‖((-1 : ℂ) • h) s‖ ≤ C := ⟨C, fun s => by simpa using hC s⟩
  have hgh : g - h = g + (-1 : ℂ) • h := by
    ext s
    simp [sub_eq_add_neg]
  rw [hgh, ((hA E A Φ hΦ).2 g _ hg hgb hm hmb).1, calc_smul hA hΦ hh ⟨C, hC⟩]
  simp [sub_eq_add_neg]

lemma norm_calc_le (hA : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, ‖g s‖ ≤ C) : ‖Φ g‖ ≤ C :=
  ((hA E A Φ hΦ).2 g g hg ⟨C, hC⟩ hg ⟨C, hC⟩).2.2.2.2 C hC

/-! ### The unitary group -/

lemma evol_mem_unitary (hU : UnitaryGroup.Stmt) (hΦ : IsBorelCalculus A Φ) (t : ℝ) :
    evol Φ t ∈ unitary (E →L[ℂ] E) :=
  (hU E A Φ hΦ).1 t

lemma norm_evol_apply (hU : UnitaryGroup.Stmt) (hΦ : IsBorelCalculus A Φ) (t : ℝ) (x : E) :
    ‖evol Φ t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (evol_mem_unitary hU hΦ t) x

lemma evol_add (hU : UnitaryGroup.Stmt) (hΦ : IsBorelCalculus A Φ) (t u : ℝ) :
    evol Φ (t + u) = evol Φ t * evol Φ u :=
  (hU E A Φ hΦ).2.2.1 t u

lemma continuous_evol (hU : UnitaryGroup.Stmt) (hΦ : IsBorelCalculus A Φ) (x : E) :
    Continuous fun t => evol Φ t x :=
  (hU E A Φ hΦ).2.2.2.1 x

lemma adjoint_evol_neg (hU : UnitaryGroup.Stmt) (hΦ : IsBorelCalculus A Φ) (b : ℝ) :
    ContinuousLinearMap.adjoint (evol Φ (-b)) = evol Φ b := by
  have h0 : evol Φ (-b) * evol Φ b = 1 := by
    rw [← evol_add hU hΦ, neg_add_cancel]
    exact (hU E A Φ hΦ).2.1
  rw [← ContinuousLinearMap.star_eq_adjoint]
  calc star (evol Φ (-b)) = star (evol Φ (-b)) * (evol Φ (-b) * evol Φ b) := by rw [h0, mul_one]
    _ = evol Φ b := by rw [← mul_assoc, (evol_mem_unitary hU hΦ (-b)).1, one_mul]

/-! ### Spectral measures -/

lemma exists_spectral (hΦ : IsBorelCalculus A Φ) (x : E) : ∃ μ : Measure ℝ, IsSpectralMeasure A x μ := by
  obtain ⟨μ, hμ, -⟩ := hΦ.2 x
  exact ⟨μ, hμ⟩

lemma inner_calc (hM : BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) {x : E} {μ : Measure ℝ} (hμ : IsSpectralMeasure A x μ) :
    ⟪x, Φ g x⟫_ℂ = ∫ s, g s ∂μ :=
  ((hM E A Φ hΦ).2.2.2 g hg hgb x μ hμ).1

lemma norm_sq_calc (hM : BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) {x : E} {μ : Measure ℝ} (hμ : IsSpectralMeasure A x μ) :
    ‖Φ g x‖ ^ 2 = ∫ s, ‖g s‖ ^ 2 ∂μ :=
  ((hM E A Φ hΦ).2.2.2 g hg hgb x μ hμ).2.1

/-! ### Spectral Fubini -/

omit [CompleteSpace E] in
/-- Complex polarization, with the operator on the right. -/
lemma inner_eq_polar (T : E →L[ℂ] E) (x y : E) :
    ⟪x, T y⟫_ℂ = (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ - I * ⟪x + I • y, T (x + I • y)⟫_ℂ +
      I * ⟪x - I • y, T (x - I • y)⟫_ℂ) / 4 := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

section Fubini

variable (k : ℝ → ℝ → ℂ) {C C' : ℝ}

lemma measurable_kernel_left (hk : Measurable (uncurry k)) (p : ℝ) : Measurable (k p) :=
  hk.comp measurable_prodMk_left

lemma measurable_kernel_integral (hk : Measurable (uncurry k)) : Measurable fun u => ∫ p, k p u :=
  (hk.stronglyMeasurable.integral_prod_left (μ := volume)).measurable

lemma norm_kernel_integral_le (hC' : ∀ u, ∫ p, ‖k p u‖ ≤ C') (u : ℝ) : ‖∫ p, k p u‖ ≤ C' :=
  (norm_integral_le_integral_norm _).trans (hC' u)

lemma integrable_kernel_prod (hk : Measurable (uncurry k)) (hint : ∀ u, Integrable fun p => k p u)
    (hC' : ∀ u, ∫ p, ‖k p u‖ ≤ C') (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (uncurry k) (volume.prod μ) := by
  rw [integrable_prod_iff' hk.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hint, ?_⟩
  refine Integrable.of_bound ?_ C' (Filter.Eventually.of_forall fun u => ?_)
  · exact (hk.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hC' u

variable (hM : BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ) (hk : Measurable (uncurry k))
  (hC : ∀ p u, ‖k p u‖ ≤ C) (hint : ∀ u, Integrable fun p => k p u) (hC' : ∀ u, ∫ p, ‖k p u‖ ≤ C')
include hM hΦ hk hC hint hC'

lemma diag_integral_calc (v : E) :
    Integrable (fun p => ⟪v, Φ (k p) v⟫_ℂ) ∧ ∫ p, ⟪v, Φ (k p) v⟫_ℂ = ⟪v, Φ (fun u => ∫ p, k p u) v⟫_ℂ := by
  obtain ⟨μ, hμ⟩ := exists_spectral hΦ v
  have : IsFiniteMeasure μ := hμ.1
  have hprod := integrable_kernel_prod k hk hint hC' μ
  have heq : (fun p => ⟪v, Φ (k p) v⟫_ℂ) = fun p => ∫ u, k p u ∂μ :=
    funext fun p => inner_calc hM hΦ (measurable_kernel_left k hk p) ⟨C, hC p⟩ hμ
  rw [heq, inner_calc hM hΦ (measurable_kernel_integral k hk) ⟨C', norm_kernel_integral_le k hC'⟩ hμ]
  exact ⟨hprod.integral_prod_left, integral_integral_swap hprod⟩

/-- **Spectral Fubini**: `∫ ⟪x, k_p(A) y⟫ dp = ⟪x, (∫ k_p dp)(A) y⟫`. -/
lemma integral_inner_calc (x y : E) :
    ∫ p, ⟪x, Φ (k p) y⟫_ℂ = ⟪x, Φ (fun u => ∫ p, k p u) y⟫_ℂ := by
  have hd := diag_integral_calc k hM hΦ hk hC hint hC'
  have hpol : (fun p => ⟪x, Φ (k p) y⟫_ℂ) = fun p =>
      (⟪x + y, Φ (k p) (x + y)⟫_ℂ - ⟪x - y, Φ (k p) (x - y)⟫_ℂ - I * ⟪x + I • y, Φ (k p) (x + I • y)⟫_ℂ +
        I * ⟪x - I • y, Φ (k p) (x - I • y)⟫_ℂ) / 4 :=
    funext fun p => inner_eq_polar _ x y
  have h1 : Integrable fun p => ⟪x + y, Φ (k p) (x + y)⟫_ℂ - ⟪x - y, Φ (k p) (x - y)⟫_ℂ :=
    (hd _).1.sub (hd _).1
  have h2 : Integrable fun p => ⟪x + y, Φ (k p) (x + y)⟫_ℂ - ⟪x - y, Φ (k p) (x - y)⟫_ℂ -
      I * ⟪x + I • y, Φ (k p) (x + I • y)⟫_ℂ :=
    h1.sub ((hd _).1.const_mul I)
  rw [hpol, integral_div, integral_add h2 ((hd _).1.const_mul I), integral_sub h1 ((hd _).1.const_mul I),
    integral_sub (hd _).1 (hd _).1, integral_const_mul, integral_const_mul, (hd _).2, (hd _).2, (hd _).2, (hd _).2]
  exact (inner_eq_polar _ x y).symm

end Fubini

end QD.Freeze
