module

public import QD.Defs.M3.Increments

/-!
# Claim `ExistDampedMoment` (the damped moment equation has a unique solution from zero): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.ExistDampedMoment

/-- **Claim `ExistDampedMoment`**, §7.6: "Up to a stopping time assume (7.46) … Let `Δᵢ` be
the supremum on the stopped interval of the norm of the solution starting from zero of (7.47)
`dYᵢ = -101h²Yᵢ ds + h^{-202}(∑_ι (X'_ι)^{[200eᵢ]} dW_ι + X_res^{[200eᵢ]} ds)`, with all roots included." The definite article
claims existence and uniqueness (up to indistinguishability) of the solution, which `QD.M3.IsDampedMoment` characterizes.

Clause map (paper clause; Lean form; difference and reason):
* the Brownian directions: `W ι = W' ι.toLattice` for a lattice family `W'` with `QD.IsBrownianFamily P ℱ W'` (as in every
  statement of §7).
* the coefficient processes: any processes `G₁, G₂` (the paper's are the shifted resolvents of the pair `X = 𝒳(G₁, G₂)`), any
  walk matrix `S`, height `η`, coordinate `i`, start `s_in` and end of the stopped interval `σ ≥ s_in` (the statement's stopping
  time capped at `s'`). The paper's standing facts on the stopped interval enter only through what the equation reads, and are
  asserted in that form (Lean bookkeeping: measurability and integrability the paper leaves implicit):
  - `h = (1 - u + η)^{-1/2}` is finite there: `0 < 1 - u + η` for `u ∈ [s_in, σ]` (the paper has `1 ≤ h ≤ 2h₀`);
  - the noise integrand `1_{s_in < u ≤ σ} h^{-202}(X'_ι)^{[200eᵢ]}` is progressive and, almost surely, locally square integrable
    in every entry (it is continuous and adapted when `G₁, G₂` are, `σ` being a stopping time);
* "the solution starting from zero": (1) `∃ Y, QD.M3.IsDampedMoment … Y` (existence, with no hypothesis on the residual drift:
  where an entry of the integrand is not integrable, `QD.M3.matTimeIntegral` is `0` and the equation is still solvable); (2) if the
  residual drift term `1_{u ≤ σ} h^{-202} X_res^{[200eᵢ]}` is, almost surely, interval integrable in every
  entry on every `[s_in, t]` (it is continuous on the stopped interval when the paths of `G₁, G₂` are), any two solutions agree
  almost surely at every time `t ≥ s_in` (uniqueness up to indistinguishability). Before `s_in` the equation says nothing.

Not vacuous: the hypotheses hold for the zero processes (`G₁ = G₂ = 0`, so both integrands vanish) and for the paper's
resolvents on the stopped interval; a Brownian family exists (`QD.Background.BrownianFamilyExists.Stmt`).

Uses: Lemma 7.12, `M3MomentconsClaim`, Lemma 7.13 (each bounds every solution: `∀ Yᵢ, IsDampedMoment … Yᵢ → …`), Proposition 5.9
(`QD.FContinuation.Stmt`, a family of solutions on the doubling intervals given before the event): to apply them, their users
need a solution (existence); "`Δᵢ` of the solution" is one quantity up to null sets (uniqueness).

Words of the justification: the Itô integral exists and is unique up to indistinguishability
(`QD.Background.ItoIntegralExists.Stmt`); entrywise, for each sample, the linear equation `Y = N - ∫ 1_{u≤σ} 101h²Y du` with the
forcing `N` (martingale part plus the drift integral) is solved by variation of constants. -/
def Stmt : Prop :=
  ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W' : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W' →
  ∀ (S : Matrix Λ Λ ℝ) (η : ℝ) (i : Fin 3) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    let W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W' ι.toLattice
    let h : ℝ≥0 → ℝ := fun u => heightLength (1 - u) η
    let noise : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun ι t ω =>
      if sIn < t ∧ t ≤ σ ω then
        (((h t ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G₁ t ω) (G₂ t ω) ι)
      else 0
    let drift : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun u ω =>
      if u ≤ σ ω then
        (((h u ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (M3.residualDrift S u (G₁ u ω) (G₂ u ω) Finset.univ)
      else 0
    (∀ ω, sIn ≤ σ ω) →
    (∀ ω (u : ℝ≥0), sIn ≤ u → u ≤ σ ω → 0 < 1 - (u : ℝ) + η) →
    (∀ ι, MeasureTheory.IsStronglyProgressive ℱ (noise ι)) →
    (∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0) (p q : Λ), IntervalIntegrable (fun s : ℝ => ‖noise ι s.toNNReal ω p q‖ ^ 2) volume 0 t) →
    -- (1) existence
    (∃ Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsDampedMoment P ℱ W S η i sIn σ G₁ G₂ Y) ∧
    -- (2) uniqueness up to indistinguishability
    ((∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (p q : Λ), IntervalIntegrable (fun s : ℝ => drift s.toNNReal ω p q) volume sIn t) →
    ∀ Y Y' : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsDampedMoment P ℱ W S η i sIn σ G₁ G₂ Y →
      M3.IsDampedMoment P ℱ W S η i sIn σ G₁ G₂ Y' → ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → Y t ω = Y' t ω)

end QD.ExistDampedMoment
