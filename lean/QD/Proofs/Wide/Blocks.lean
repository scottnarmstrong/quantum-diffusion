module

public import QD.Lib.BlockForm
public import QD.Lib.FilterExpansion
public import QD.Defs.M15.Upsilon
public import QD.Defs.M16.Spread
public import QD.Defs.M14.Shells
public import QD.Lib.CalcEvol
public import QD.Lib.ShellExpansion
public import QD.Proofs.Wide.Form

/-!
# Proposition 22.3: the quadratic form `⟨φ_t, 𝗆_q φ_t⟩` as a sum of site blocks of `Υ`

proof of Proposition 22.2: with `φ_t = ∑_k e^{-ir²tH} F_k(H) w_k` (Proposition 19.3 (a), `QD.Lib.ShellExpansion`),
`⟨φ_t, 𝗆_q φ_t⟩ = ∑_{k,k'} ∑_{x,y ∈ 𝖢⁺} ⟨P_x w_k, δ Υ^{kk'}_q(t)_{xy} P_y w_{k'}⟩`, written with the matrix `QD.Lib.BlockForm.blockMat S T` of the
site blocks of an operator `T` between the orbitals of a finite set `S`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace Matrix ComplexConjugate

namespace QD.Wide

open QD.Lib.WindowCalc QD.Lib.CubeVec QD.Lib.ShellExpansion

variable {M : ℕ}

variable {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- `⟪e^{-isH}F₁(H)u, 𝗆 e^{-isH}F₂(H)v⟫ = ⟪u, δΥ v⟫`. -/
lemma inner_evol_upsilon (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) {A : Hil M →ₗ.[ℂ] Hil M}
    (hΦ : IsBorelCalculus A Φ) (χ₁ χ₂ : ℝ → ℝ) {E δ : ℝ} (hδ : δ ≠ 0) (r : ℝ) (q : R3) (t : ℝ) (u v : Hil M) :
    ⟪evol Φ (r ^ 2 * t) (Φ (filterFn χ₁ E δ) u),
        phaseMultiplier M q r (evol Φ (r ^ 2 * t) (Φ (filterFn χ₂ E δ) v))⟫_ℂ =
      ⟪u, ((δ : ℂ) • upsilonOp Φ χ₁ χ₂ E δ r q t) v⟫_ℂ := by
  rw [upsilonOp, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hδ), one_smul]
  change _ = ⟪u, ContinuousLinearMap.adjoint (Φ (filterFn χ₁ E δ)) (evol Φ (-(r ^ 2 * t))
    (phaseMultiplier M q r (evol Φ (r ^ 2 * t) (Φ (filterFn χ₂ E δ) v))))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right (Φ (filterFn χ₁ E δ)) u,
    ← ContinuousLinearMap.adjoint_inner_left (evol Φ (-(r ^ 2 * t))), QD.Lib.CalcEvol.adjoint_evol hAlg hΦ, neg_neg]

variable {H : Mat M} {x₀ : Site} {l : ℕ}

/-- `χ((H - E)/δ)ψ = ∑_k χ_k((H - E)/δ) w_k` (proof of Proposition 22.2). -/
lemma filter_expansion (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {χ : ℝ → ℝ} {E δ j₁ j₂ : ℝ} (hwin : Window j₁ j₂ (filterFn χ E δ)) {ψ : Hil M}
    (hψ : ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k)))) :
    Φ (filterFn χ E δ) ψ = ∑ k ∈ Finset.range (l + 2),
      Φ (filterFn (monomialProfile k χ) E δ) (extendCubeVec (shellCoeff H x₀ l E δ ψ k)) := by
  rw [calc_expansion hAlg hΦ hH hwin (fun k => shellCoeff H x₀ l E δ ψ k) hψ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [QD.Lib.FilterExpansion.filterFn_monomial k]

/-- **The block expansion** of `⟨φ_t, 𝗆_q φ_t⟩` (proof of Proposition 22.2). -/
lemma form_expansion (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {χ : ℝ → ℝ} {E δ j₁ j₂ : ℝ} (hδ : δ ≠ 0) (hwin : Window j₁ j₂ (filterFn χ E δ))
    {ψ : Hil M}
    (hψ : ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k))))
    (r : ℝ) (q : R3) (t : ℝ) :
    ⟪filteredState Φ χ E δ r t ψ, phaseMultiplier M q r (filteredState Φ χ E δ r t ψ)⟫_ℂ =
      ∑ k ∈ Finset.range (l + 2), ∑ k' ∈ Finset.range (l + 2),
        star (shellCoeff H x₀ l E δ ψ k) ⬝ᵥ (QD.Lib.BlockForm.blockMat (shellBall x₀ (l + 1))
          ((δ : ℂ) • upsilonOp Φ (monomialProfile k χ) (monomialProfile k' χ) E δ r q t) *ᵥ
            shellCoeff H x₀ l E δ ψ k') := by
  rw [filteredState, filter_expansion hAlg hΦ hH hwin hψ, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [inner_evol_upsilon hAlg hΦ _ _ hδ, QD.Lib.BlockForm.inner_extend_blockMat]

end QD.Wide
