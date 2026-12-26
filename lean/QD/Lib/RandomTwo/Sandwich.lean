module

public import QD.Defs.Observables.Position
public import UnboundedSpectral.Statements.BorelCalculusAlgebra

/-!
# The operator of Proposition 3.7 as a quadratic form of the evolved state

proof of Theorem 1: `⟪u, F(H) e^{i r²t H} K e^{-i r²t H} F(H) u⟫ = ⟪φ, K φ⟫` with
`φ = e^{-i r²t H} F(H) u`, for real bounded Borel `F` (`BorelCalculusAlgebra`: products and adjoints).
-/

@[expose] public section

open UnboundedSpectral
open scoped InnerProductSpace

namespace QD.Lib.RandomTwo

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem measurable_expPhase (τ : ℝ) : Measurable fun s : ℝ => Complex.exp (-(Complex.I * (τ : ℂ) * (s : ℂ))) :=
  (Complex.measurable_exp.comp ((measurable_const.mul Complex.measurable_ofReal).neg))

theorem norm_expPhase_le (τ s : ℝ) : ‖Complex.exp (-(Complex.I * (τ : ℂ) * (s : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp

/-- `evol Φ τ` has adjoint `evol Φ (-τ)`. -/
theorem adjoint_evol (hAlg : BorelCalculusAlgebra.Stmt) {T : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E}
    (hΦ : IsBorelCalculus T Φ) (τ : ℝ) : ContinuousLinearMap.adjoint (evol Φ τ) = evol Φ (-τ) := by
  obtain ⟨-, h⟩ := hAlg E T Φ hΦ
  have := (h _ _ (measurable_expPhase τ) ⟨1, norm_expPhase_le τ⟩ (measurable_expPhase τ)
    ⟨1, norm_expPhase_le τ⟩).2.2.2.1
  rw [evol, ← this, evol]
  congr 1
  funext s
  rw [← Complex.exp_conj]
  congr 1
  simp [map_neg, map_mul, Complex.conj_ofReal]

/-- `Φ F` is self-adjoint for real bounded Borel `F`. -/
theorem adjoint_real (hAlg : BorelCalculusAlgebra.Stmt) {T : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E}
    (hΦ : IsBorelCalculus T Φ) {F : ℝ → ℝ} (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ s, |F s| ≤ C) :
    ContinuousLinearMap.adjoint (Φ fun s => (F s : ℂ)) = Φ fun s => (F s : ℂ) := by
  obtain ⟨C, hC⟩ := hFb
  have hm : Measurable fun s => (F s : ℂ) := Complex.measurable_ofReal.comp hFm
  have hb : ∃ C : ℝ, ∀ s, ‖(F s : ℂ)‖ ≤ C := ⟨C, fun s => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC s⟩
  obtain ⟨-, h⟩ := hAlg E T Φ hΦ
  rw [← (h _ _ hm hb hm hb).2.2.2.1]
  congr 1
  funext s
  exact Complex.conj_ofReal _

/-- `⟪u, F(H) e^{iτH} K e^{-iτH} F(H) u⟫ = ⟪φ, K φ⟫`, `φ = e^{-iτH} F(H) u`, for real bounded Borel `F`. -/
theorem inner_sandwich (hAlg : BorelCalculusAlgebra.Stmt) {T : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E}
    (hΦ : IsBorelCalculus T Φ) {F : ℝ → ℝ} (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ s, |F s| ≤ C) (τ : ℝ)
    (K : E →L[ℂ] E) (u : E) :
    ⟪u, ((Φ fun s => (F s : ℂ)) * evol Φ (-τ) * K * evol Φ τ * Φ fun s => (F s : ℂ)) u⟫_ℂ =
      ⟪evol Φ τ ((Φ fun s => (F s : ℂ)) u), K (evol Φ τ ((Φ fun s => (F s : ℂ)) u))⟫_ℂ := by
  set A : E →L[ℂ] E := Φ fun s => (F s : ℂ)
  have hA : ContinuousLinearMap.adjoint A = A := adjoint_real hAlg hΦ hFm hFb
  calc ⟪u, (A * evol Φ (-τ) * K * evol Φ τ * A) u⟫_ℂ
      = ⟪u, ContinuousLinearMap.adjoint A
          (ContinuousLinearMap.adjoint (evol Φ τ) (K (evol Φ τ (A u))))⟫_ℂ := by
        rw [hA, adjoint_evol hAlg hΦ τ]
        rfl
    _ = ⟪evol Φ τ (A u), K (evol Φ τ (A u))⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

end QD.Lib.RandomTwo
