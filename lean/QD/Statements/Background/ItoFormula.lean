module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Itô's formula for a `C²` function on an open set, up to a stopping time, from a deterministic starting time
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.ItoFormula

/-- **Itô's formula** (multidimensional, localized). Let `W = (Wᵢ)_{i ∈ κ}` be a finite Brownian family for `ℱ`, `E`, `F`
finite-dimensional real normed spaces, `U ⊆ E` open and `φ : E → F` of class `C²` on `U`. Let `X` be a progressive `E`-valued
process which, from a deterministic time `s₀` up to a stopping time `τ`, is an Itô process
`X_t = X_{s₀} + ∑ᵢ ∫_{s₀}^t σᵢ dWᵢ + ∫_{s₀}^t D ds` and stays in `U` (at `τ` included, when finite). Then, almost surely, for all
`t ∈ [s₀, τ]`,
`φ(X_t) = φ(X_{s₀}) + ∑ᵢ ∫_{s₀}^t Dφ(X_s)σᵢ(s) dWᵢ + ∫_{s₀}^t (Dφ(X_s)D_s + ½ ∑ᵢ D²φ(X_s)(σᵢ(s), σᵢ(s))) ds`.

Source: Revuz–Yor, Ch. IV, Thm. (3.3) and Remark after it (open sets, up to the exit time); Karatzas–Shreve, Thm. 3.3.6;
Protter, Thm. II.32. The covariance of `W` is the identity, so `d⟨Wᵢ, Wⱼ⟩ = δᵢⱼ ds`.

Clause map (textbook clause; Lean form; difference and reason):
* "`W` a `d`-dimensional Brownian motion for `(ℱ_t)`": `IsBrownianFamily P ℱ W`, `κ` finite.
* "`f ∈ C²(U)`, `U` open": `IsOpen U`, `ContDiffOn ℝ 2 φ U`; derivatives are `fderiv ℝ φ` and `fderiv ℝ (fderiv ℝ φ)` at points
  of `U` (where they are the true derivatives because `U` is open). **Time dependence** `f(s, x)` is the case of the state
  `(s, x) ∈ ℝ × E` with drift `1` and noise `0` in the first coordinate (so `C²` in `(s, x)` is asked; the paper's functions of
  `s` are smooth). Vector- and matrix-valued `φ` (the paper's `G`, `X`, `𝒴`, `Tr exp(λY)`, `(F_q + ε)^{1/q}`) are `F`-valued.
* "`X` a continuous semimartingale `X₀ + M + A`": `X` progressive, `σᵢ` the noise coefficients with `N = ∑ᵢ ∫ σᵢ dWᵢ`
  (`IsItoIntegral P ℱ W σ N`), `D` the drift with `∫ |D| ds < ∞` on bounded intervals a.s.; the decomposition
  `X_t = X_{s₀} + (N_t - N_{s₀}) + ∫_{s₀}^t D` is asked only on `[s₀, τ]`. The paper's processes are of this form: smooth functions
  of the input `H'`, of the time, and of adapted absolutely continuous terms (Lemma 6.1 ).
* "up to the exit time of `U`": the stopping time `τ` (any `ℱ`-stopping time) with `X_t ∈ U` for `t ∈ [s₀, τ]`. The paper stops
  where a closed bound first fails, inside the open domain where the inverses exist (§6.1, §10.2 "The solution
  cannot cease to exist before the stopping time").
* "from time `s₀`": the deterministic starting time of a Brownian interval; finitely many corrections at times
  fixed in advance (proof of Proposition 8.11) are handled by restarting at each correction time.
* Conclusion: `∃ Nφ`, the Itô integral of `1_{s₀ ≤ s ≤ τ} Dφ(X_s)σᵢ(s)` (`QD.IsItoIntegral`; it vanishes at `s₀`), and the formula
  for all `t ∈ [s₀, τ]` almost surely, with the drift as a `QD.timeIntegral` from `s₀` to `t`.

Uses: (6.1) and Lemma 6.1 (§6-87: "the inverse rule", "the drift of `G` is …" with the quadratic term
`∑_ι G V'_ι G V'_ι G`); Lemma 6.2 (product rule for `X` and second-order expansion of `𝒴`); the
generator computations of the proof of Lemma 6.3; Lemma 6.6 (Itô for `Tr exp(λY)`); Lemma 6.7
(Itô for `(F_q + ε)^{1/q}`); the integrating factor (§6.5, proof of Proposition 8.11); the tests
(proof of Lemma 8.17, proof of Lemma 8.18, proof of Lemma 8.19); §10.3, proof of Lemma 10.5; Lemma 7.9; proof of Lemma 13.9, proof
of Lemma 13.10; proof of Lemma 18.5, proof of Lemma 18.6; Föllmer's energy
(`QD.FollmerDrift.Stmt`, Itô on `log h`). -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set E) (φ : E → F), IsOpen U → ContDiffOn ℝ 2 φ U →
  ∀ (s₀ : ℝ≥0) (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
  ∀ (X : ℝ≥0 → Ω → E) (σ : κ → ℝ≥0 → Ω → E) (N : ℝ≥0 → Ω → E) (D : ℝ≥0 → Ω → E),
    IsStronglyProgressive ℱ X → IsItoIntegral P ℱ W σ N →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume s₀ t) →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => D s ω) s₀ t ∧ X t ω ∈ U) →
    ∃ Nφ : ℝ≥0 → Ω → F,
      IsItoIntegral P ℱ W
        (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
          (fun ω' => fderiv ℝ φ (X s ω') (σ i s ω')) ω) Nφ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
        φ (X t ω) = φ (X s₀ ω) + Nφ t ω +
          timeIntegral (fun s => fderiv ℝ φ (X s ω) (D s ω) +
            (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ φ) (X s ω) (σ i s ω) (σ i s ω)) s₀ t

/-- The smoothness hypothesis is satisfiable (e.g. by a continuous linear map on the whole space). -/
example (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    IsOpen (Set.univ : Set E) ∧ ContDiffOn ℝ 2 L Set.univ :=
  ⟨isOpen_univ, L.contDiff.contDiffOn⟩

end QD.ItoFormula
