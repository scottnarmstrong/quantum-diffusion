module

public import QD.Proofs.M8Tail.Step4Point
public import QD.Proofs.M8Tail.Step4Grid
public import QD.Proofs.M8Tail.Step2Hyp
public import QD.Proofs.M8Tail.Delta

/-!
# The events of Step 4 along one path (proof of Lemma 13.9)

For one path (`Ĥ`, `Ỹ'`, `g₀`) and the constants of the setting:
* `xAt H S t z g = 𝒳(G, G^*)`, `G` the shifted resolvent of the upper solution `g` of the input `H` at `t`;
* `rad ℓ_in t = ⌊h̃(t)ℓ_in^{10^{-8}}⌋`, the lattice radius of the test at a mesh point;
* `RowBadRight … s₁ s' tr j f`: the condition of the event of `RowBound` at the right side of `s'` (the side used at mesh points);
* `OscBadAt … t_k δ tr j f`: the condition of the event of `OscBound`;
* `DetOne`, `DetZero`: the two clauses of `DetTail` along the path;
* `continuation_zero` (`𝒴₀(X) = X`, the case `s₁ = s'`) is `Delta.continuation_zero`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `𝒳(G, G^*)` at the upper solution `g` of the input `H` at `t`. -/
noncomputable def xAt (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (t : ℝ) (z : ℂ) (g : Λ → ℂ) :
    Matrix Λ Λ ℂ :=
  twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g)ᴴ

/-- The lattice radius `⌊h̃(t)ℓ_in^{10^{-8}}⌋` of the test at a mesh point `t`. -/
noncomputable def rad (ℓin t : ℝ) : ℕ :=
  ⌊heightLength (1 - t) 0 * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))⌋₊

variable (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (qpol qStar : ℕ)
  (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ)

/-- The event of `RowBound` at the right side of `s'`, along one path. -/
def RowBadRight (s₁ s' : ℝ) (tr : Bool) (j : ℕ) (f : Λ → ℂ) : Prop :=
  M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ s' ∧ ∃ g₁ g : Λ → ℂ,
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde s₁) S s₁ (M8.param E ℓ j) g₁ ∧
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde s') S s' (M8.param E ℓ j) g ∧
    ∃ x : Λ, ℓin ^ (-0.015 : ℝ) * heightLength (1 - s') (M8.eta ℓ j) ^ 2 <
      ‖(orient tr (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde s') S s' (M8.param E ℓ j) g -
        continuation S (s' - s₁) (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde s₁) S s₁ (M8.param E ℓ j) g₁)) *ᵥ f) x‖

/-- The event of `OscBound` after the mesh point `t_k`, along one path. -/
def OscBadAt (tk δ : ℝ) (tr : Bool) (j : ℕ) (f : Λ → ℂ) : Prop :=
  ∃ t : ℝ, tk < t ∧ t ≤ tk + δ ∧ t ≤ M8.finTime ℓ ∧ (∀ u, tk < u → u < t → ¬ M8.IsCorrectionTime ℓ ℓin u) ∧
    M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ t ∧ ∃ gk g : Λ → ℂ,
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde tk) S tk (M8.param E ℓ j) gk ∧
    IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g ∧
    ∃ x : Λ, ℓin ^ (-0.015 : ℝ) * heightLength (1 - tk) (M8.eta ℓ j) ^ 2 <
      ‖(orient tr (xAt (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g -
        xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde tk) S tk (M8.param E ℓ j) gk) *ᵥ f) x‖

/-- The first clause of `DetTail` along one path (Steps 2–3 at `s' ≥ s₀`). -/
def DetOne : Prop :=
  ∀ (s' : ℝ) (j : ℕ) (tr : Bool) (y : Λ), M8.startTime ℓin ≤ s' → s' ≤ M8.finTime ℓ → j ≤ M8.jFin ℓ ℓin →
    heightLength (1 - s') 0 ≤ heightLength (1 - s') (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) →
    M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ (stepStart ℓin (M8.eta ℓ j) s') →
    (stepStart ℓin (M8.eta ℓ j) s' < s' →
      M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qStar Hhat Ytilde g₀ (stepStart ℓin (M8.eta ℓ j) s')) →
    ∀ g₁ : Λ → ℂ, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s')) S
      (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁ →
    (heightLength (1 - s') (M8.eta ℓ j) ^ 2)⁻¹ *
        wMass (orient tr (continuation S (s' - stepStart ℓin (M8.eta ℓ j) s')
          (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde (stepStart ℓin (M8.eta ℓ j) s')) S
            (stepStart ℓin (M8.eta ℓ j) s') (M8.param E ℓ j) g₁))) (fun _ => 1) y (farSet y.1 (rad ℓin s')) ≤
      ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))

/-- The second clause of `DetTail` along one path (the initial data, left side of `s₀`). -/
def DetZero : Prop :=
  ∀ (j : ℕ) (tr : Bool) (y : Λ), j ≤ M8.jFin ℓ ℓin →
    heightLength (1 - M8.startTime ℓin) 0 ≤
      heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) →
    M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ (M8.startTime ℓin) →
    ∀ g : Λ → ℂ, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) S (M8.startTime ℓin)
      (M8.param E ℓ j) g →
    (heightLength (1 - M8.startTime ℓin) (M8.eta ℓ j) ^ 2)⁻¹ *
        wMass (orient tr (xAt (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) S (M8.startTime ℓin)
          (M8.param E ℓ j) g)) (fun _ => 1) y (farSet y.1 (rad ℓin (M8.startTime ℓin))) ≤
      ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))

end QD.M8Tail
