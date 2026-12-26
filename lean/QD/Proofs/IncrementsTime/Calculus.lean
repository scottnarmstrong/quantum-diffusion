module

public import QD.Lib.MatrixCalculus
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusUnique

/-!
# Lemma 20.4: the algebra of the calculus of a matrix

  uses the functions of `H` as random operators. `QD.Lib.MatrixCalculus.psi h` is one Borel
calculus for every matrix `h`; here are its norm bound, products, sums and multiples at bounded Borel functions.
-/

@[expose] public section

open UnboundedSpectral

namespace QD.IncrementsTime

open QD.Lib.MatrixCalculus

variable {M : ℕ} {h : Mat M} {f : ℝ → ℂ}

/-- A bounded Borel function. -/
def Bdd (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C

lemma bdd_of_compact (hf : Continuous f) (hc : HasCompactSupport f) : Bdd f :=
  ⟨hf.measurable, hc.exists_bound_of_continuous hf⟩

/-! ### The algebra of `psi` -/

lemma psi_norm (hA : BorelCalculusAlgebra.Stmt) (hf : Measurable f) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s, ‖f s‖ ≤ C)
    (h : Mat M) : ‖psi h f‖ ≤ C := by
  by_cases g : QD.Lib.ResolventLimit.Good h
  · exact (((hA (Hil M) _ _ (psi_calc g)).2 f f hf ⟨C, hC⟩ hf ⟨C, hC⟩).2.2.2.2) C hC
  · rw [psi_bad g, norm_zero]
    exact hC0

lemma psi_mul (hA : BorelCalculusAlgebra.Stmt) {f₁ f₂ : ℝ → ℂ} (h₁ : Bdd f₁) (h₂ : Bdd f₂) (h : Mat M) :
    psi h f₁ ∘L psi h f₂ = psi h (f₁ * f₂) := by
  by_cases g : QD.Lib.ResolventLimit.Good h
  · exact ((hA (Hil M) _ _ (psi_calc g)).2 f₁ f₂ h₁.1 h₁.2 h₂.1 h₂.2).2.2.1.symm
  · simp only [psi_bad g, ContinuousLinearMap.zero_comp]

lemma psi_add (hA : BorelCalculusAlgebra.Stmt) {f₁ f₂ : ℝ → ℂ} (h₁ : Bdd f₁) (h₂ : Bdd f₂) (h : Mat M) :
    psi h (f₁ + f₂) = psi h f₁ + psi h f₂ := by
  by_cases g : QD.Lib.ResolventLimit.Good h
  · exact ((hA (Hil M) _ _ (psi_calc g)).2 f₁ f₂ h₁.1 h₁.2 h₂.1 h₂.2).1
  · simp only [psi_bad g, add_zero]

lemma psi_smul (hA : BorelCalculusAlgebra.Stmt) (hf : Bdd f) (c : ℂ) (h : Mat M) : psi h (c • f) = c • psi h f := by
  by_cases g : QD.Lib.ResolventLimit.Good h
  · exact ((hA (Hil M) _ _ (psi_calc g)).2 f f hf.1 hf.2 hf.1 hf.2).2.1 c
  · simp only [psi_bad g]
    exact (smul_zero (A := Hil M →L[ℂ] Hil M) c).symm

end QD.IncrementsTime
