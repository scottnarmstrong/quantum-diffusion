module

public import QD.Proofs.M6Relative.GenericRun
public import QD.Proofs.M6Relative.CentredCirc

/-!
# Lemma 10.7, Steps 2–4 for `C°_{τ'}` on one horizon

"For each box `Λ'` let `Y_{Λ'}` be the increment obtained by integrating only the coefficients assigned to that box … For each
tail entry, (10.22) and integration of the drift give at most `CM^{0.48}` times the coefficient error of Step 3 times the
number of groups in the box."

`circ_run`: `horizon_run` for `Φ = circAt` with the box increments of `circ_boxes` (`B₀ = noiseAt`, `D = boxDrift`). The cut
part of its `hco` comes from `circ_local` (`CentredLocal.lean`) through `GenericLoc.cuts_of_near`/`cell_cuts`; the uncut part
from `circ_box_scaled` and `box_var_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Steps 2–4 for `C°_{τ'}` on one horizon `s'`**: `horizon_run` for `Φ = circAt` with the box increments of `circ_boxes`.
Hypotheses as `circ_boxes` (`hgood`, `hzero`, `hint`) and the coefficient bounds `hco` of `horizon_run` for `B₀ = noiseAt`,
`D = boxDrift`. -/
theorem circ_run (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) {cstar e₁ e₂ : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (he : -2 < e₁)
    (he₁₂ : e₁ ≤ e₂) (he₂ : e₂ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (β : Type) [Fintype β] [DecidableEq β] (box : Root Λ → β) (U₁ U₂ : β → Finset (Fin 3 → ℤ)) (o : β → Λ)
      (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
      (∀ b, U₁ b ⊆ U₂ b ∧ (o b).1 ∈ U₁ b) →
      (∀ b, IsBoxWithSidesAtMost n₁ (U₁ b) ∧ IsBoxWithSidesAtMost n₂ (U₂ b)) →
      HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → h₀ ≤ n₁ → n₁ ≤ n₂ →
    ∀ N₂ : ℝ, (∀ b, ((Finset.univ.filter fun x : Λ => x.1 ∈ U₂ b).card : ℝ) ≤ N₂) →
    ∀ (M : ℕ), 1 ≤ M → ∀ (𝒢 : Finpartition Λ) (z : ℂ), z.re ∈ Set.Icc e₁ e₂ → 0 ≤ z.im → z.im ≤ 1 →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ W →
    ∀ (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → ∀ (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s' : ℝ≥0),
      s₀ ≤ s' → (s' : ℝ) ≤ 1 →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
          else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
          (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
        IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
          (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ)))) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        (∀ ι, HasZeroSums (Matrix.of (noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω))) ∧
        ∀ r, HasZeroSums (Matrix.of (rootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r t ω))) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ r : Root Λ, IntervalIntegrable
        (fun u : ℝ => rootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r u.toNNReal ω) volume s₀ t) →
    ∀ a d a₁ d₁ a₂ d₂ u : ℝ, 0 < a → 0 ≤ d → 0 < a₁ → 0 ≤ d₁ → 0 < a₂ → 0 < u →
      (∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ b,
        familyVariance (fun ι => (Matrix.of (if box ι.root = b then
          noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω else 0) : Matrix Λ Λ ℂ)) ≤ a ∧
        ‖(Matrix.of (boxDrift (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs box b t ω) : Matrix Λ Λ ℂ)‖ ≤ d ∧
        familyVariance (fun ι => (Matrix.of (midCut (U₁ b) (U₂ b) (if box ι.root = b then
          noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω else 0)) : Matrix Λ Λ ℂ)) ≤ a₁ ∧
        ‖(Matrix.of (midCut (U₁ b) (U₂ b) (boxDrift (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs box b t ω)) :
          Matrix Λ Λ ℂ)‖ ≤ d₁ ∧
        familyVariance (fun ι => (Matrix.of (outCut (U₂ b) (if box ι.root = b then
          noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω else 0)) : Matrix Λ Λ ℂ)) ≤ a₂ ∧
        ‖(Matrix.of (outCut (U₂ b) (boxDrift (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs box b t ω)) :
          Matrix Λ Λ ℂ)‖ ≤ d₂) →
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (3 * (Fintype.card β * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2))) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) τ η) (Matrix.of (circAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs t ω -
            circAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs s₀ ω)) ≤
          ENNReal.ofReal (C * m₁ * (n₁ / h₀) ^ 2 * ((u * √(((s' : ℝ) - s₀) * a) + d * ((t : ℝ) - s₀)) +
              N₂ ^ 2 * (u * √(((s' : ℝ) - s₀) * a₁) + d₁ * ((t : ℝ) - s₀)) +
              Fintype.card β * Fintype.card Λ ^ 2 * (u * √(((s' : ℝ) - s₀) * a₂) + d₂ * ((t : ℝ) - s₀))) +
            C * m₂ * (n₂ / h₀) ^ 2 * (N₂ ^ 2 * (u * √(((s' : ℝ) - s₀) * a₁) + d₁ * ((t : ℝ) - s₀))) +
            C * (1 + τ * n ^ 2) *
              (Fintype.card β * Fintype.card Λ ^ 2 * (u * √(((s' : ℝ) - s₀) * a₂) + d₂ * ((t : ℝ) - s₀)))) := by
  obtain ⟨C, hC, hrun⟩ := horizon_run hEnt hFl hMax hcs hcs'
  refine ⟨C, hC, fun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h β _ _ box U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr
    hn₁₂ N₂ hN M hM 𝒢 z hzre hη0 hη1 Ω mΩ P ℱ W hW σ hσ gs s₀ s' hs hs' hgood hzero hint a d a₁ d₁ a₂ d₂ u
    ha hd ha₁ hd₁ ha₂ hu hco => ?_⟩
  obtain ⟨B, J, hJ, hB, hdec⟩ := circ_boxes hIto hCont hFormula hEx hcs hcs' he he₁₂ he₂ hΛ cd hcd hdeg hM 𝒢 z hzre hη0
    hη1 hW σ hσ gs s₀ s' hs hs' box hgood hzero hint
  have hWc := QD.Lib.ItoTools.brownian_subfamily hW (QD.Lib.toLattice_injective (Λ := Λ) (M := M))
  refine hrun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h β box U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr hn₁₂ N₂ hN
    M hWc B _ J _ _ σ s₀ s' hs hJ hB hdec ?_ a d a₁ d₁ a₂ d₂ u ha hd ha₁ hd₁ ha₂ hu hco
  filter_upwards [hint] with ω hi t h1 h2 h3 b
  have h := IntervalIntegrable.sum (Finset.univ.filter (fun r => box r = b)) (fun r _ => hi t h1 h2 h3 r)
  rw [Finset.sum_fn] at h
  exact h

end QD.M6Relative
