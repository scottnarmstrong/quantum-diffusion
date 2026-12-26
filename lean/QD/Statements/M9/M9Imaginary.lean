module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar
public import QD.Defs.M6.Initial
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Lemma 14.7 (low-rank change of the imaginary part): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Imaginary

/-- **Lemma 14.7**.

Clause map (paper clause; Lean form; difference and reason):

* Prefix Σ; `∀ C_cnt > 0` (`Θ = C_cnt log J`); the lemma's constant `∃ C` (rank bound); `∃ M₀`
  (implicit: `Θ ≫ 1`, "`J_-` sufficiently large"). No induction hypothesis; the probability `> 1/4`
  is a hypothesis.
* The scalar shift of the count: level `j ≥ 1`, `E ∈ I_j`, `E_* = Re QD.normalizedShift J E`.
* "`J_- ≥ Θ^{b₀}`, `h_* = J_-^{b₄}`, `h_*^{20} ≤ n`, `n^{-2} ≤ η₂ ≤ η₁ ≤ h_*^{-10}`": a length `J_- ≥ Θ^{b₀}` (not necessarily a
  level), the cube `Λ` of side `n`.
* "Suppose Lemma 14.6 applies with `u = Θ` to the two single parameters `E_* + iη_i`": the hypotheses of
  Lemma 14.6: `J_-^{90} ≤ n`, `M, log(n + M) ≤ J_-^{ν₀}`, `u = Θ ≤ J_-`, the setup of Definition 10.2
  (`QD.M6.IsInitialSetup`), and for each `i` the strict family of Lemma 14.6 at the proof of Lemma 14.8 (crude constant
  `J_-^{0.8ν₀}`,
  excesses and both distances `≤ M^{-0.40}`, displacement `≤ 1/5`; Definition 10.2 written out as in `QD.M9Selection.Stmt` with
  `Us = [[E_* + iη₁], [E_* + iη₂]]`, `Es = []`) on a grid of level `ℓ_{J_-}` (`QD.IsGridOfLevel`) holds for both parameters
  jointly with probability greater than `1/4` (one correction serves both parameters; the
  joint probability, which Lemma 14.8 supplies "by addition of the two marginal exceptions"; `Strict z₁ ∧ Strict z₂` is
  exactly the strict `Est` of `QD.M9Selection.Stmt` for these lists, at `σ = ρ = μ = M^{-0.40}`, `δ = 1/5`).
  This is exactly the input of Lemma 14.6 with its `J_-^{-90}` margins (Lemma 14.8
  supplies it ). The optional box and antisymmetry estimates are not included (not needed here).
* "For a box `Q` of side at most `2Θ^{1.05}`": `IsBox Q`, `Q ⊆ Λ`, `|x - y|_∞ ≤ 2Θ^{1.05}` on `Q`.
* "outside probability `e^{-3Θ}` the time-one inverses on the original cube have the decomposition into Hermitian terms with
  `rank Y'' ≤ C⌈Θ/log h_*⌉`, `[Im G₁(E_* + iη₂) - Im G₁(E_* + iη₁)]_{QQ} = Y' + Y''`, `‖Y'‖ ≤ h_*^{-0.1}`": `G₁(z) =
  QD.matResolvent H^Λ_1 z`; the compression to `Q` is `P_Q · P_Q` (`QD.orbProjSet`); `Y', Y''` Hermitian.

Not vacuous: hypotheses satisfiable (the probability hypothesis holds on the event of Lemma 14.3).

Uses: Lemma 14.8 (proof: the low-rank changes of the imaginary part along the comparison). Words of the proof:
Lemma 14.6 with `u = Θ`; continuation of the corrected matrix from `J_-` to time one; resolvent identity; rank of the
correction `|𝒜|M`; Schatten bound. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ Ccnt : ℝ, 0 < Ccnt →
  ∃ Crk : ℝ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    let J := lengthJ M p.B j
    let Θ := countTheta Ccnt J
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
    let Es := (normalizedShift J E).re
  ∀ Jm : ℝ, Θ ^ p.b₀ ≤ Jm → Θ ≤ Jm →
    let hs := Jm ^ p.b₄
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → hs ^ (20 : ℝ) ≤ n → Jm ^ (90 : ℝ) ≤ n →
    (M : ℝ) ≤ Jm ^ p.ν₀ → Real.log ((n : ℝ) + M) ≤ Jm ^ p.ν₀ → M6.IsInitialSetup p.ν₀ Jm n M →
  ∀ η₁ η₂ : ℝ, (n : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ η₁ → η₁ ≤ hs ^ (-10 : ℝ) →
  ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf Jm) Λ 𝒢 →
    let S := walkMatrix c Λ
    let s := timeOf Jm
    let τ := tauOf Jm
    let μs : ℝ := (M : ℝ) ^ (-0.40 : ℝ)
    -- the strict family of Lemma 14.6 at the proof of Lemma 14.8 for the single parameter `z`
    let Strict : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun z H' =>
      H'.IsHermitian ∧ IsRangeOne H' ∧ ∃ g : Λ → ℂ, IsUpperSolution H' S s z g ∧
        CrudeBoundsCore Cpr p.q₀ Jm (Jm ^ (0.8 * p.ν₀)) H' (shiftedResolvent H' S s z g) ∧
        (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast Jm Q → ExcessesAtMost Cemp μs Q (shiftedResolvent H' S s z g) g) ∧
        distFromWalk S (cellAverage 𝒢) s z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
            (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ) ≤ ENNReal.ofReal μs ∧
        distSame τ z.im (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g))
            (walkKernel S s (scStieltjes z) (scStieltjes z)) ≤ μs ∧
        ∀ i, displacementError τ z.im i (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ)
            (walkKernel S s (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 5
    1 / 4 < P {ω | Strict ⟨Es, η₁⟩ (hermitianBM S W s.toNNReal ω) ∧ Strict ⟨Es, η₂⟩ (hermitianBM S W s.toNNReal ω)} →
  ∀ Q : Finset (Fin 3 → ℤ), IsBox Q → Q ⊆ Λ → (∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ)) →
    let H₁ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM (walkMatrix c Λ) W 1 ω
    let PQ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q
    P {ω | ¬ ∃ Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧
        (Y₂.rank : ℝ) ≤ Crk * ⌈Θ / Real.log hs⌉ ∧ matOpNorm Y₁ ≤ hs ^ (-0.1 : ℝ) ∧
        PQ * (matImPart (matResolvent (H₁ ω) ⟨Es, η₂⟩) - matImPart (matResolvent (H₁ ω) ⟨Es, η₁⟩)) * PQ = Y₁ + Y₂} ≤
      ENNReal.ofReal (Real.exp (-3 * Θ))

end QD.M9Imaginary
