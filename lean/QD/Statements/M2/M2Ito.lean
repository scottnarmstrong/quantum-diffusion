module

public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Shifted

/-!
# Lemma 6.1 (Differential of the shifted resolvent): the exact statement

Matrix-valued time integrals are taken entrywise: a matrix process is read in the Pi type with `Matrix.of.symm` (a real normed
space), integrated with `QD.timeIntegral`, and read back with `Matrix.of`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexConjugate

namespace QD.M2Ito

/-- **Lemma 6.1** (setting §6 to §6.1 ).

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions: (C3) for the field (`c_* ∈ (0, 1/12]`), a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`,
  `M ≥ 1`; the real part of `z` in a bulk interval `I = [a, b] ⊂ (-2, 2)`, `η = |Im z| ≤ 1`; "the branch of Proposition 5.1, with
  upper and lower limits at `η = 0` only for `τ > 0`": for the upper parameter (`Im z ≥ 0`), at each time `t` the trace field
  `g_t` is `QD.IsUpperSolution` if `Im z > 0` and `QD.IsPositiveBranch` at `E = Re z` if `Im z = 0` (which includes `t < 1`).
  The lower parameter is `z̄`, with `G_t(z̄) = G_t(z)^*`; its clause is the last conclusion.
* Probability setting (§6.1): `(Ω, P, ℱ)`, the lattice Brownian family `W` (`QD.IsBrownianFamily P ℱ W`); the cube's family is
  `W_ι = W ι.toLattice`, `ι : QD.CubeDirection Λ M`.
* "On a Brownian interval": deterministic `0 ≤ s_in ≤ s_fin ≤ 1`; the input `H'_{s_in}` Hermitian and `ℱ_{s_in}`-measurable;
  `H'_t = H'_{s_in} + ∑_ι V_ι (W_ι(t) - W_ι(s_in)) + ∫_{s_in}^t H'_dr` for `t ∈ [s_in, s_fin]` (this is `QD.IsBrownianInterval`
  with the input drift added; `V_ι = QD.direction S ι`). "The formulas apply up to a stopping time": a stopping time `σ`, all
  conclusions for `t ≤ σ`. ("separately between finitely many adapted corrections inserted at times fixed in advance": each
  piece is a Brownian interval, the statement applied to each.)
* "For an adapted locally integrable Hermitian process `H'_{dr,s}`, an additional input drift": `H'_dr` progressive, Hermitian,
  almost surely locally integrable; `H'_dr = 0` is the lemma's main case.
* "on which (6.3) is defined": almost surely, for `t ∈ [s_in, s_fin]` with `t ≤ σ(ω)`: `g_t(ω)` on the branch and
  `IsUnit (1 - τX⁺⁺S)` (`X⁺⁺ = 𝒳(G, G)`, `τ = 1 - t`). `G_t = QD.shiftedResolvent (H'_t) S t z (g_t)`.
* The input relation, the integrability of `H'_dr`, the
  Hermiticity at `s_in` and the branch are asked only almost surely; the paper leaves null sets implicit. `QD.IsBrownianFamily`
  gives `W` adapted with almost surely continuous paths, not progressive. So the integrands are written with progressive
  versions: there are `H₀` and `g₀`, strongly progressive and almost surely equal to `H'` and `g` at all live times, and
  `G₀ = QD.shiftedResolvent (H₀) S t z (g₀)` is used in the Itô integrands. The decompositions are for `G`, `g` themselves,
  almost surely. No progressive hypothesis is put on `H'`. The users read `G`, `g` almost surely, and they apply the background
  `ItoFormula` to `G₀`, which needs only the version. Stopping times: the exit times of Definition 8.10, §8.2 are stopping times
  for
  `ℱ.rightCont`. Users instantiate `ℱ` with `ℱ.rightCont`, for which `W` is still a Brownian family
  (`QD.Background.BrownianRightCont`).
* ((6.5)) "`dG = -∑_ι GV'_ιG dW_ι + 𝒲 ds`" and "`dg = ∑_ι f_ι dW_ι + ∑_b f^dr_b ds`", plus (6.6) for the input
  drift:
  there are Itô integrals `N^G` of `QD.resolventNoise S t G_t ι = -G V'_ι G` and `N^g` of `f_ι = QD.traceCoeff S t G_t V_ι`
  (evaluated at the progressive version `G₀`)
  (integrands restricted to `[s_in, s_fin] ∩ [0, σ]` by an indicator, as in the background `ItoFormula`), the drifts are
  almost surely integrable (asserted), and almost surely, for `t ∈ [s_in, s_fin]`, `t ≤ σ`:
  `G_t = G_{s_in} + (N^G_t - N^G_{s_in}) + ∫ (𝒲 + (-G(H'_dr - τdiag(Sf_dr))G))` (`QD.resolventDrift`, `QD.inputDrift`) and
  `g_t = g_{s_in} + (N^g_t - N^g_{s_in}) + ∫ (∑_b f^dr_b + f_dr)` (`QD.rootTraceDrift`, `QD.inputTraceDrift`).
* "For the lower parameter take adjoints and conjugate the trace coefficients": `G'_t = QD.shiftedResolvent (H'_t) S t z̄ (ḡ_t)`
  (the resolvent at the lower parameter with the conjugate trace field) satisfies, almost surely on the same times,
  `G'_t = G'_{s_in} + (N^G_t - N^G_{s_in})^* + ∫ (drifts)^*`, and the conjugate trace field the conjugate equation.

Satisfiable and not vacuous: the branch exists (Proposition 5.1), `H'_dr = 0`, `σ = s_in`; the stopping time and the interval
restrict only where the conclusions are asserted. Every inverse read is assumed invertible (`IsUnit`), and the Itô integrals and
integrability are asserted.

Uses: Lemma 6.2, Lemma 6.3, Lemma 7.10; Lemma 7.3, Lemma 7.5, Lemma 7.8; Lemma 10.5,
Lemma 10.6, Lemma 10.7, Lemma 10.8, Lemma 10.10; Lemma 8.20, Lemma 8.17, Lemma 8.18; Lemma 11.3,
Lemma 11.4. The users at `η = 0` (§7.1) need the positive-branch case, included.

Words of the paper's proof: implicit function theorem at `Id - τX⁺⁺S` (`⟨G diag(f) G⟩ = X⁺⁺f`); the inverse rule applied to
(6.1); (6.2) cancels the unmodified quadratic product against `-G diag(S_b g) G`; tracing gives the drift of
`g`; the input drift enters the first derivative. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M → ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 ≤ z.im → z.im ≤ 1 →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sIn sFin : ℝ≥0) (σ : Ω → WithTop ℝ≥0), sIn ≤ sFin → (sFin : ℝ) ≤ 1 → IsStoppingTime ℱ σ →
  ∀ (H Hdr : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ),
    let S := walkMatrix c Λ
    let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H t ω) S t z (g t ω)
    let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω
    Measurable[ℱ sIn] (H sIn) → (∀ᵐ ω ∂P, (H sIn ω).IsHermitian) →
    IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (Hdr t ω)) → (∀ t ω, (Hdr t ω).IsHermitian) →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Hdr s.toNNReal ω)) volume sIn t) →
    (∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin →
      H t ω = H sIn ω + ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm (Hdr s ω)) sIn t)) →
    (∀ᵐ ω ∂P, ∀ t, live t ω →
      (if 0 < z.im then IsUpperSolution (H t ω) S t z (g t ω) else IsPositiveBranch (H t ω) S t z.re (g t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (G t ω) (G t ω) * cplx S))) →
    let Gdrift : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω =>
      resolventDrift S s (G s ω) + inputDrift S s (G s ω) (Hdr s ω)
    let gdrift : ℝ≥0 → Ω → Λ → ℂ := fun s ω =>
      ∑ r : Root Λ, rootTraceDrift S s (G s ω) r + inputTraceDrift S s (G s ω) (Hdr s ω)
    -- progressive versions of the input and the trace field on the live times
    ∃ (H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℝ≥0 → Ω → Λ → ℂ),
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω)) ∧ IsStronglyProgressive ℱ g₀ ∧
      (∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = H t ω ∧ g₀ t ω = g t ω) ∧
    let G₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H₀ t ω) S t z (g₀ t ω)
    ∃ (NG : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Ng : ℝ≥0 → Ω → Λ → ℂ),
      IsItoIntegral P ℱ Wc
        (fun ι s ω => {ω' | live s ω'}.indicator (fun ω' => resolventNoise S s (G₀ s ω') ι) ω) NG ∧
      IsItoIntegral P ℱ Wc
        (fun ι s ω => {ω' | live s ω'}.indicator (fun ω' => traceCoeff S s (G₀ s ω') (direction S ι)) ω) Ng ∧
      ∀ᵐ ω ∂P, ∀ t, live t ω →
        IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Gdrift s.toNNReal ω)) volume sIn t ∧
        IntervalIntegrable (fun s : ℝ => gdrift s.toNNReal ω) volume sIn t ∧
        G t ω = G sIn ω + (NG t ω - NG sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Gdrift s ω)) sIn t) ∧
        g t ω = g sIn ω + (Ng t ω - Ng sIn ω) + timeIntegral (fun s => gdrift s ω) sIn t ∧
        -- the lower parameter
        shiftedResolvent (H t ω) S t (conj z) (fun x => conj (g t ω x)) =
          shiftedResolvent (H sIn ω) S sIn (conj z) (fun x => conj (g sIn ω x)) + (NG t ω - NG sIn ω)ᴴ +
            (Matrix.of (timeIntegral (fun s => Matrix.of.symm (Gdrift s ω)) sIn t))ᴴ ∧
        (fun x => conj (g t ω x)) = (fun x => conj (g sIn ω x)) + (fun x => conj (Ng t ω x - Ng sIn ω x)) +
          fun x => conj (timeIntegral (fun s => gdrift s ω) sIn t x)

end QD.M2Ito
