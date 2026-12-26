module

public import Mathlib.Topology.Instances.Matrix
public import QD.Lib.TransformLine
public import QD.Proofs.M6Relative.CentredState

/-!
# Lemma 10.7 at `η = 0`, Step 1: Itô's formula for `𝒞_{τ'}` of the state

"For each of `h₀⁻²𝒴`, `C°_{τ'}` and, at `η = 0`, `𝒞_{τ'}`, let `B_ι` be its noise coefficients and `D_𝒜` its drifts from the
individual groups." The map `𝒞_{τ'} = Tᵗ(1 - (1 + τ'𝒴(1 - S))⁻¹τ'𝒴)T` of the state `(v, 𝒴)` (`M7.comparisonMap`) is smooth on the
open set `transferDomain` where `1 + τ'𝒴(1 - S)` is invertible (the inverse of (10.28)). Along the stopped path from `s₀` to
the horizon `s'`, wherever that inverse exists, `state_ito` gives `𝒞_{τ'}(p_t) = 𝒞_{τ'}(p_{s₀}) + N_t + ∫ ∑_𝒜 D_𝒜` with noise
`M7.comparisonNoise` and root drifts `M7.comparisonRootDrift` (`comparison_ito`). On the branch, `𝒞_{τ'}(p_t)` is the comparison
matrix of the data `(Im g_t, X_t)` continued to the horizon (`comparisonMap_contPoint`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Relative

open QD.Lib.M6Path QD.Lib.TransformLine

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The states at which the transfer factor `1 + τ𝒴(1 - S)` is invertible. -/
def transferDomain (S : Matrix Λ Λ ℝ) (τ : ℝ) : Set ((Λ → ℂ) × (Λ → Λ → ℂ)) :=
  {p | IsUnit (facM S τ p)}

lemma isOpen_transferDomain (S : Matrix Λ Λ ℝ) (τ : ℝ) : IsOpen (transferDomain S τ) := by
  have hY : Continuous fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => (Matrix.of p.2 : Matrix Λ Λ ℂ) := continuous_snd
  have hc : Continuous fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => (facM S τ p).det :=
    (continuous_const.add ((hY.matrix_mul continuous_const).const_smul (τ : ℂ))).matrix_det
  have e : transferDomain S τ = (fun p => (facM S τ p).det) ⁻¹' {0}ᶜ := by
    ext p
    simp only [transferDomain, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [e]
  exact isOpen_compl_singleton.preimage hc

lemma contDiffOn_comparisonMap (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vS : ℂ) :
    ContDiffOn ℝ 2 (M7.comparisonMap S 𝒬 τ Δ vS) (transferDomain S τ) := fun _ hp =>
  (contDiffAt_comparisonMap S 𝒬 τ Δ vS (m := 2) hp).contDiffWithinAt

/-- **Itô's formula for `𝒞_{τ'}`** (`τ' = 1 - s'`) of the state on `[s₀, s' ∧ σ]`, wherever the inverse of (10.28) exists. -/
theorem comparison_ito (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j)
    (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (z : ℂ) (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im)
    (hη1 : z.im ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s' : ℝ≥0) (hs : s₀ ≤ s')
    (hs' : (s' : ℝ) ≤ 1) (𝒬 : Matrix Λ Λ ℂ) (Δ vS : ℂ)
    (hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation (walkMatrix cd Λ) (s' - t)
        (twoRes (pathG (walkMatrix cd Λ) W z gs t ω) (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ) *
          (1 - cplx (walkMatrix cd Λ))))) :
    ∃ (B : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)) (N : ℝ≥0 → Ω → (Λ → Λ → ℂ)),
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) B N ∧
      (∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s' ∧ t ≤ σ ω then
          Matrix.of.symm (M7.comparisonNoise (walkMatrix cd Λ) 𝒬 Δ vS t s' (pathG (walkMatrix cd Λ) W z gs t ω)
            (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ ι) else 0) ∧
      ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        M7.comparisonMap (walkMatrix cd Λ) 𝒬 (1 - s') Δ vS
            (M7.contPoint (walkMatrix cd Λ) t s' (pathG (walkMatrix cd Λ) W z gs t ω)
              (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ) =
          M7.comparisonMap (walkMatrix cd Λ) 𝒬 (1 - s') Δ vS
            (M7.contPoint (walkMatrix cd Λ) s₀ s' (pathG (walkMatrix cd Λ) W z gs s₀ ω)
              (pathG (walkMatrix cd Λ) W z gs s₀ ω)ᴴ) + N t ω +
          timeIntegral (fun s => ∑ r : Root Λ, Matrix.of.symm (M7.comparisonRootDrift (walkMatrix cd Λ) 𝒬 Δ vS s s'
            (pathG (walkMatrix cd Λ) W z gs s ω) (pathG (walkMatrix cd Λ) W z gs s ω)ᴴ r)) s₀ t := by
  have hgood' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ))) ∧
      M7.contPoint (walkMatrix cd Λ) t s' (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ ∈ transferDomain (walkMatrix cd Λ) (1 - s') := by
    filter_upwards [hgood] with ω hω t h1 h2 h3
    obtain ⟨k1, k2, k3, k4⟩ := hω t h1 h2 h3
    exact ⟨k1, k2, k3, k4⟩
  obtain ⟨B, N, hI, hB, hN⟩ := state_ito hIto hCont hFormula hEx hcs hcs' ha hab hb' hΛ cd hcd hdeg hM z hzre hη0 hη1
    hW σ hσ gs s₀ s' hs hs' (isOpen_transferDomain _ _) (M7.comparisonMap (walkMatrix cd Λ) 𝒬 (1 - s') Δ vS)
    (contDiffOn_comparisonMap _ _ _ _ _) hgood'
  exact ⟨B, N, hI, hB, hN⟩

end QD.M6Relative
