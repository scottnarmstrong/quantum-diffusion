module

public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M2.Directions
public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Lemma 6.7 (Itô inequality for the Schatten norm): the exact statement

Matrices are differentiated as elements of the Pi type `m → n → ℂ` (a finite-dimensional real normed space with the sup norm;
all norms are equivalent and differentiability does not depend on the choice), read back as matrices with `Matrix.of`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M2Schatten

/-- `F(Z) = ‖Z‖²_{2q}` on `m → n → ℂ`. -/
noncomputable abbrev sqSchatten {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (q : ℕ) (Z : m → n → ℂ) : ℝ :=
  schattenNorm (2 * q) (Matrix.of Z) ^ 2

/-- **Lemma 6.7**.

Clause map (paper clause; Lean form; difference and reason). `F = ‖·‖²_{2q}` with `q = q_pol` (`sqSchatten q`).

* "Let `q_pol ≥ 1` be an integer and `dZ = ∑_ι B_ι dW_ι + D_Z ds` a rectangular matrix differential": `q : ℕ`, `1 ≤ q`; matrices
  `m × n` with `m, n` finite.
* "with an absolute constant": `∃ C > 0` first, before `q`.
* "The gradient below is taken for the real inner product `Re Tr Z^*Z'`" (§6.5): the gradient at `Z` is the matrix `Γ` with
  `DF(Z)[Z'] = Re Tr(Γ^*Z')`.
* (i) "The gradient of `‖Z‖²_{2q}` has dual Schatten norm `2‖Z‖_{2q}` and nuclear norm at most `2 rank(Z)^{1/(2q)}‖Z‖_{2q}`": for
  every `Z`, `F` is differentiable at `Z` (asserted; at `Z = 0` too, with gradient `0`, proof of Lemma 6.7) with gradient `Γ`,
  `‖Γ‖_{2q/(2q-1)} = 2‖Z‖_{2q}` (`QD.schattenNorm`) and `‖Γ‖₁ ≤ 2 rank(Z)^{1/(2q)} ‖Z‖_{2q}` (`Matrix.rank`).
* (ii) "At `Z ≠ 0` the drift from second derivatives is bounded above by `Cq max(‖∑B_ι^*B_ι‖_q, ‖∑B_ιB_ι^*‖_q)`": for every finite
  family `B` and `Z ≠ 0`: `F` is `C²` near `Z` (`ContDiffAt ℝ 2`, asserted so that the second derivative is not junk) and
  `½ ∑_ι D²F(Z)[B_ι, B_ι] ≤ Cq max(…)` (the Itô drift of the second-order term is `½∑ D²F[B_ι, B_ι]`).
* (iii) "The integrated upper inequality, with the gradient paired against `dZ` and (6.23) integrated in time, holds
  also through zeros of `Z`": the probability setting of Lemma 6.6 (Brownian family `W` for `ℱ`), a stopping time `σ`, a
  progressive `Z` with `Z_t = Z_{s₀} + (N_t - N_{s₀}) + ∫_{s₀}^t D_Z` for `s₀ ≤ t ≤ σ` (almost surely), `N` the Itô integral of
  `B` and `D_Z` almost surely locally integrable (the hypotheses of the background `ItoFormula`). Conclusion: the time integrand
  `Cq max(…)` is almost surely locally integrable and so is `DF(Z_s)[D_Z(s)]` up to `σ` (both asserted), and there is
  the Itô integral `N_F` of the gradient
  paired with `B` (restricted to `[s₀, σ]`) with, almost surely for `s₀ ≤ t ≤ σ`,
  `F(Z_t) ≤ F(Z_{s₀}) + N_F(t) + ∫_{s₀}^t (DF(Z_s)[D_Z(s)] + Cq max(…)) ds`.

Satisfiable and not vacuous: (i), (ii) are for every matrix; (iii) for `Z = 0`, `B = 0`, `D_Z = 0`, `N = 0` (the zero integral).

Uses: Lemma 10.9, Lemma 8.18 (§8, the Schatten norm propagated), `l.M8.*` (fourth-moment inequalities).

Words of the paper's proof: `F_q = Tr|Z|^{2q} = ½Tr𝒟(Z)^{2q}` (`M2DilationClaim`); gradient `2F_q^{1/q-1}Z|Z|^{2q-2}`; Hölder over
singular values; divided differences of `λ^{2q-1}` bounded by `Cq²(|λᵢ|^{2q-2} + |λⱼ|^{2q-2})`; trace Hölder; concavity of the
outer power; regularization `(F_q + ε)^{1/q}`, Itô isometry and maximal inequality to pass `ε → 0`, removing the localization. -/
def Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
  ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n],
    let F : (m → n → ℂ) → ℝ := sqSchatten q
    let bound : ∀ {κ : Type} [Fintype κ], (κ → Matrix m n ℂ) → ℝ := fun B =>
      C * q * max (schattenNorm q (∑ i, (B i)ᴴ * B i)) (schattenNorm q (∑ i, B i * (B i)ᴴ))
    -- (i)
    (∀ Z : m → n → ℂ, ∃ (L : (m → n → ℂ) →L[ℝ] ℝ) (Γ : Matrix m n ℂ),
      HasFDerivAt F L Z ∧ (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm ((2 * q) / (2 * q - 1)) Γ = 2 * schattenNorm (2 * q) (Matrix.of Z) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * q : ℝ)) * schattenNorm (2 * q) (Matrix.of Z)) ∧
    -- (ii)
    (∀ (κ : Type) [Fintype κ] (B : κ → Matrix m n ℂ) (Z : m → n → ℂ), Z ≠ 0 →
      ContDiffAt ℝ 2 F Z ∧
      (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ F) Z (B i : m → n → ℂ) (B i : m → n → ℂ) ≤ bound B) ∧
    -- (iii)
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
      (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (s₀ : ℝ≥0) (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ →
    ∀ (Z N DZ : ℝ≥0 → Ω → (m → n → ℂ)) (B : κ → ℝ≥0 → Ω → Matrix m n ℂ),
      IsStronglyProgressive ℱ Z → IsItoIntegral P ℱ W (fun i t ω => (B i t ω : m → n → ℂ)) N →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume s₀ t) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
        Z t ω = Z s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => DZ s ω) s₀ t) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => bound (fun i => B i s.toNNReal ω)) volume s₀ t) ∧
      ∃ NF : ℝ≥0 → Ω → ℝ,
        IsItoIntegral P ℱ W
          (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
            (fun ω' => fderiv ℝ F (Z s ω') (B i s ω' : m → n → ℂ)) ω) NF ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
          IntervalIntegrable (fun s : ℝ => fderiv ℝ F (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀ t ∧
          F (Z t ω) ≤ F (Z s₀ ω) + NF t ω +
            timeIntegral (fun s => fderiv ℝ F (Z s ω) (DZ s ω) + bound (fun i => B i s ω)) s₀ t

end QD.M2Schatten
