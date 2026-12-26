module

public import QD.Defs.M15.Upsilon
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import QD.Lib.PhaseNorm

/-!
# Proposition 20.1: consequences of the algebra of the Borel calculus

From `UnboundedSpectral.BorelCalculusAlgebra.Stmt`: `Φ 0 = 0`, differences of calculus operators are bounded by the supremum
of the difference of the functions, the column operator `e^{-ir²tH} F(H)` is one calculus operator, and
`Υ_q(t) = δ⁻¹ A₁^* 𝗆_q A₂` with `A_j = e^{-ir²tH} F_j(H)` (§20).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace QD.Tails

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The calculus at the zero function is zero. -/
lemma calc_zero (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) :
    Φ 0 = 0 := by
  have h := ((hAlg E A Φ hΦ).2 0 0 measurable_const ⟨0, fun _ => by simp⟩ measurable_const
    ⟨0, fun _ => by simp⟩).2.1 0
  rwa [zero_smul, zero_smul] at h

/-- The difference of two calculus operators is the calculus operator of the difference. -/
lemma calc_sub_eq (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {f g : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : Φ (f - g) = Φ f - Φ g := by
  obtain ⟨Cg, hCg⟩ := hgb
  have hng : Measurable ((-1 : ℂ) • g) := hg.const_smul _
  have hngb : ∃ C : ℝ, ∀ s, ‖((-1 : ℂ) • g) s‖ ≤ C := ⟨Cg, fun s => by simpa using hCg s⟩
  have h1 := ((hAlg E A Φ hΦ).2 f ((-1 : ℂ) • g) hf hfb hng hngb).1
  have h2 := ((hAlg E A Φ hΦ).2 g g hg ⟨Cg, hCg⟩ hg ⟨Cg, hCg⟩).2.1 (-1)
  have e : f - g = f + (-1 : ℂ) • g := by
    ext s
    simp [sub_eq_add_neg]
  rw [e, h1, h2, neg_one_smul, sub_eq_add_neg]

/-- A difference of calculus operators is bounded by a bound of the difference of the functions. -/
lemma norm_calc_sub_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) {f g : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C)
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) {C : ℝ} (hC : ∀ s, ‖f s - g s‖ ≤ C) :
    ‖Φ f - Φ g‖ ≤ C := by
  rw [← calc_sub_eq hAlg hΦ hf hfb hg hgb]
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hb : ∃ C : ℝ, ∀ s, ‖(f - g) s‖ ≤ C := ⟨Cf + Cg, fun s => (norm_sub_le _ _).trans (add_le_add (hCf s) (hCg s))⟩
  exact ((hAlg E A Φ hΦ).2 (f - g) (f - g) (hf.sub hg) hb (hf.sub hg) hb).2.2.2.2 C hC

/-- A calculus operator is bounded by a bound of the function. -/
lemma norm_calc_le (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ s, ‖f s‖ ≤ C) : ‖Φ f‖ ≤ C :=
  ((hAlg E A Φ hΦ).2 f f hf ⟨C, hC⟩ hf ⟨C, hC⟩).2.2.2.2 C hC

/-- The phase `s ↦ e^{-iτs}` of the evolution. -/
noncomputable def phase (τ : ℝ) (s : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (τ : ℂ) * (s : ℂ)))

lemma measurable_phase (τ : ℝ) : Measurable (phase τ) := by
  unfold phase
  fun_prop

lemma conj_phase (τ s : ℝ) : conj (phase τ s) = phase (-τ) s := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- `e^{-iτH} F(H)` is the calculus operator of `s ↦ e^{-iτs} F(s)`. -/
lemma evol_comp_calc (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {F : ℝ → ℂ} (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ s, ‖F s‖ ≤ C) (τ : ℝ) :
    evol Φ τ ∘L Φ F = Φ (fun s => phase τ s * F s) := by
  have h := ((hAlg E A Φ hΦ).2 (phase τ) F (measurable_phase τ) ⟨1, fun s => (QD.Lib.PhaseNorm.norm_phase τ s).le⟩ hF hFb).2.2.1
  exact h.symm

/-- The adjoint of a calculus operator is the calculus operator of the conjugate function. -/
lemma adjoint_calc (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {F : ℝ → ℂ} (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ s, ‖F s‖ ≤ C) :
    ContinuousLinearMap.adjoint (Φ F) = Φ (fun s => conj (F s)) :=
  ((hAlg E A Φ hΦ).2 F F hF hFb hF hFb).2.2.2.1.symm

/-- The adjoint of `e^{-iτH}` is `e^{iτH}`. -/
lemma adjoint_evol (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    (τ : ℝ) : ContinuousLinearMap.adjoint (evol Φ τ) = evol Φ (-τ) := by
  have h := adjoint_calc hAlg hΦ (measurable_phase τ) ⟨1, fun s => (QD.Lib.PhaseNorm.norm_phase τ s).le⟩
  change ContinuousLinearMap.adjoint (Φ (phase τ)) = Φ (phase (-τ))
  rw [h]
  congr 1
  funext s
  exact conj_phase τ s

end QD.Tails

namespace QD.Tails

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {A : Hil M →ₗ.[ℂ] Hil M}

/-- The column operator `e^{-ir²tH} χ((H - E)/δ)`. -/
noncomputable def colOp (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (E δ r t : ℝ) : Hil M →L[ℂ] Hil M :=
  evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ E δ)

/-- `Υ_q(t) = δ⁻¹ A₁^* 𝗆_q A₂` with the column operators `A_j`. -/
lemma upsilonOp_eq (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) (χ₁ χ₂ : ℝ → ℝ) (E δ r : ℝ) (q : R3) (t : ℝ) :
    upsilonOp Φ χ₁ χ₂ E δ r q t =
      ((δ : ℂ)⁻¹) • (ContinuousLinearMap.adjoint (colOp Φ χ₁ E δ r t) ∘L phaseMultiplier M q r ∘L
        colOp Φ χ₂ E δ r t) := by
  rw [upsilonOp, colOp, colOp, ContinuousLinearMap.adjoint_comp, adjoint_evol hAlg hΦ]
  simp only [ContinuousLinearMap.comp_assoc]

/-- The matrix elements of `Υ_q(t)`. -/
lemma inner_upsilonOp (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) (χ₁ χ₂ : ℝ → ℝ) (E δ r : ℝ) (q : R3) (t : ℝ)
    (u v : Hil M) :
    ⟪u, upsilonOp Φ χ₁ χ₂ E δ r q t v⟫_ℂ =
      ((δ : ℂ)⁻¹) * ⟪colOp Φ χ₁ E δ r t u, phaseMultiplier M q r (colOp Φ χ₂ E δ r t v)⟫_ℂ := by
  rw [upsilonOp_eq hAlg hΦ, smul_apply, inner_smul_right]
  congr 1
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

end QD.Tails
