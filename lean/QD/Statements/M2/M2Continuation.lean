module

public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Shifted

/-!
# Lemma 6.2 (Differential of the continuation): the exact statement

Matrix-valued time integrals are taken entrywise: a matrix process is read in the Pi type with `Matrix.of.symm`, integrated with
`QD.timeIntegral`, and read back with `Matrix.of`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexConjugate

namespace QD.M2Continuation

/-- **Lemma 6.2** (setting §6.1 ).

Clause map (paper clause; Lean form; difference and reason):

* "Under the hypotheses of Lemma 6.1 for both parameters, on the Brownian interval": everything of `QD.M2Ito.Stmt`
  (standing assumptions, Brownian interval `[s_in, s_fin] ⊂ [0, 1]` with input drift `H'_dr`, stopping time `σ`) for two
  parameters. Each is given by its upper representative `zᵢ` (`Im zᵢ ≥ 0`, `Re zᵢ ∈ I`) with its branch `gᵢ` and invertible
  `Id - τX⁺⁺S`, and a sign `lᵢ : Bool` ("with either choice of signs" ): `Gᵢ` is the upper resolvent
  `QD.shiftedResolvent H' S t zᵢ gᵢ`, or, if `lᵢ`, the lower one `QD.shiftedResolvent H' S t z̄ᵢ ḡᵢ` (`= G^*`).
  "their imaginary parts have common absolute value `η`" (§6): `Im z₁ = Im z₂`.
* "`X = 𝒳(G_s(z₁), G_s(z₂))`" (`QD.twoRes`); `N_ι = QD.pairNoise S t G₁ G₂ ι`, `Ψ_b = QD.pairRootDrift S t G₁ G₂ b` ("All
  coefficients are evaluated at the spectral parameter of their place" : the Defs evaluate each coefficient at its own
  resolvent, which for a lower parameter is the adjoint coefficient, as Lemma 6.1 prescribes).
* ((6.8)) "`dX = ∑_ι N_ι dW_ι + ∑_b (XS_bX + Ψ_b) ds`" with, for the input drift, "the derivative of `X` given by
  (6.6) in each place": `𝒳(-G₁(H'_dr - τdiag(Sf_dr))G₁, G₂) + 𝒳(G₁, …)` (`QD.inputDrift` at each resolvent).
  Itô integral `N^X` of `N_ι` (restricted by an indicator to the live times), drift integrable (asserted).
* "Fix a deterministic horizon `s' ≥ s`", "`𝓡 = (Id - (s'-s)XS)^{-1}`, `𝓡' = (Id - (s'-s)SX)^{-1}`, `𝒴 = 𝓡X`" ((6.7)):
  `s_fin ≤ s' ≤ 1`, `QD.contFactorLeft`, `QD.contFactorRight`, `QD.continuation` with `δ = s' - t`.
* ((6.9)) "Wherever the inverses in (6.7) exist,
  `d𝒴 = ∑_ι 𝓡N_ι𝓡' dW_ι + ∑_b 𝓡(Ψ_b + (s'-s)∑_{ι∈b} N_ιS𝓡N_ι)𝓡' ds`", and for the input drift "the same derivative multiplied
  on the left by `𝓡` and on the right by `𝓡'`": if `IsUnit (1 - (s' - t)X_tS)` at all live times, the Itô integral `N^𝒴` of
  `𝓡N_ι𝓡'` exists and `𝒴` has this decomposition (drift integrable, asserted). The inverses are required at all live times (a
  stopping time can make this so; that is the paper's use).

As in `QD.M2Ito.Stmt`:
- The hypotheses on the input, on the branch and on the factors are asked only almost surely.
- The Itô integrands are evaluated at strongly progressive versions `H₀`, `g₁₀`, `g₂₀`, almost surely equal to `H'`, `g₁`,
  `g₂` at all live times. This is needed because `W` is only adapted with almost surely continuous paths, so `H'` need not be
  progressive.
- The decompositions are for `X` and `𝒴` themselves, almost surely.
- Exit times (Definition 8.10, §8.2) are stopping times for `ℱ.rightCont`. Users instantiate `ℱ` with it, by
  `QD.Background.BrownianRightCont`.

Satisfiable and not vacuous: as for Lemma 6.1 (the branch exists by Proposition 5.1); `𝓡` exists at `s' = t`.

Uses: Lemma 6.3, Lemma 7.10, Lemma 7.7, Lemma 7.8, Lemma 7.12; §10, §11.

Words of the paper's proof: product rule for `X_{xy}`; `∑_{ι∈b} V_ιG(z₁)P_yG(z₂)V_ι = diag(S_bXe_y)` ((6.2)) gives
`XS_bX`; the expansion `𝓡Z𝓡' + (s'-s)𝓡ZS𝓡Z𝓡' + O(‖Z‖³)`; `∂_s 𝒴 = -𝓡XSX𝓡'` cancels `∑_b 𝓡XS_bX𝓡'`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M → ∀ (z₁ z₂ : ℂ) (l₁ l₂ : Bool),
    z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b → 0 ≤ z₁.im → z₁.im ≤ 1 → z₂.im = z₁.im →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sIn sFin : ℝ≥0) (σ : Ω → WithTop ℝ≥0), sIn ≤ sFin → (sFin : ℝ) ≤ 1 → IsStoppingTime ℱ σ →
  ∀ (H Hdr : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ),
    let S := walkMatrix c Λ
    let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
    let Gup : ℂ → (ℝ≥0 → Ω → Λ → ℂ) → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun z g t ω => shiftedResolvent (H t ω) S t z (g t ω)
    let Gv : (ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) → Bool → ℂ → (ℝ≥0 → Ω → Λ → ℂ) → ℝ≥0 → Ω →
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun Hh l z g t ω =>
      if l then shiftedResolvent (Hh t ω) S t (conj z) (fun x => conj (g t ω x)) else shiftedResolvent (Hh t ω) S t z (g t ω)
    let G₁ := Gv H l₁ z₁ g₁
    let G₂ := Gv H l₂ z₂ g₂
    let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω
    Measurable[ℱ sIn] (H sIn) → (∀ᵐ ω ∂P, (H sIn ω).IsHermitian) →
    IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (Hdr t ω)) → (∀ t ω, (Hdr t ω).IsHermitian) →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Hdr s.toNNReal ω)) volume sIn t) →
    (∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin →
      H t ω = H sIn ω + ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm (Hdr s ω)) sIn t)) →
    (∀ᵐ ω ∂P, ∀ t, live t ω → ∀ zg ∈ [(z₁, g₁), (z₂, g₂)],
      (if 0 < zg.1.im then IsUpperSolution (H t ω) S t zg.1 (zg.2 t ω)
        else IsPositiveBranch (H t ω) S t zg.1.re (zg.2 t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (Gup zg.1 zg.2 t ω) (Gup zg.1 zg.2 t ω) * cplx S))) →
    let X : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => twoRes (G₁ t ω) (G₂ t ω)
    let Nι : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun ι s ω => pairNoise S s (G₁ s ω) (G₂ s ω) ι
    let Ψ : Root Λ → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun r s ω => pairRootDrift S s (G₁ s ω) (G₂ s ω) r
    let inX : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω =>
      twoRes (inputDrift S s (G₁ s ω) (Hdr s ω)) (G₂ s ω) + twoRes (G₁ s ω) (inputDrift S s (G₂ s ω) (Hdr s ω))
    let Xdrift : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω =>
      ∑ r : Root Λ, (X s ω * cplx (rootMatrix S r) * X s ω + Ψ r s ω) + inX s ω
    -- progressive versions of the input and the trace fields on the live times
    ∃ (H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁₀ g₂₀ : ℝ≥0 → Ω → Λ → ℂ),
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω)) ∧ IsStronglyProgressive ℱ g₁₀ ∧
      IsStronglyProgressive ℱ g₂₀ ∧
      (∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = H t ω ∧ g₁₀ t ω = g₁ t ω ∧ g₂₀ t ω = g₂ t ω) ∧
    let G₁₀ := Gv H₀ l₁ z₁ g₁₀
    let G₂₀ := Gv H₀ l₂ z₂ g₂₀
    let X₀ : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => twoRes (G₁₀ t ω) (G₂₀ t ω)
    let Nι₀ : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun ι s ω => pairNoise S s (G₁₀ s ω) (G₂₀ s ω) ι
    -- (6.8)
    (∃ NX : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      IsItoIntegral P ℱ Wc (fun ι s ω => {ω' | live s ω'}.indicator (fun ω' => Nι₀ ι s ω') ω) NX ∧
      ∀ᵐ ω ∂P, ∀ t, live t ω →
        IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Xdrift s.toNNReal ω)) volume sIn t ∧
        X t ω = X sIn ω + (NX t ω - NX sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Xdrift s ω)) sIn t)) ∧
    -- (6.9)
    ∀ s' : ℝ≥0, sFin ≤ s' → (s' : ℝ) ≤ 1 →
      (∀ᵐ ω ∂P, ∀ t, live t ω → IsUnit (1 - ((s' - t : ℝ) : ℂ) • (X t ω * cplx S))) →
      let R : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorLeft S (s' - s) (X s ω)
      let R' : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorRight S (s' - s) (X s ω)
      let Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => continuation S (s' - s) (X s ω)
      let R₀ : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorLeft S (s' - s) (X₀ s ω)
      let R₀' : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorRight S (s' - s) (X₀ s ω)
      let Ydrift : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω =>
        ∑ r : Root Λ, R s ω * (Ψ r s ω + ((s' - s : ℝ) : ℂ) •
            ∑ ι : CubeDirection Λ M with ι.root = r, Nι ι s ω * cplx S * R s ω * Nι ι s ω) * R' s ω +
          R s ω * inX s ω * R' s ω
      ∃ NY : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        IsItoIntegral P ℱ Wc
          (fun ι s ω => {ω' | live s ω'}.indicator (fun ω' => R₀ s ω' * Nι₀ ι s ω' * R₀' s ω') ω) NY ∧
        ∀ᵐ ω ∂P, ∀ t, live t ω →
          IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Ydrift s.toNNReal ω)) volume sIn t ∧
          Y t ω = Y sIn ω + (NY t ω - NY sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Ydrift s ω)) sIn t)

end QD.M2Continuation
