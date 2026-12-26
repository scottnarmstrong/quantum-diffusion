module

public import QD.Defs.M9.Event
public import QD.Defs.M4.Setting

/-!
# Claim `M9FullextraClaim` (the facts the proof of Lemma 14.20 establishes beyond its statement): the exact statement

Source: proof of Lemma 14.20 (Step 2 of the
proof of Lemma 14.20), used at §14.15 (the event at the new length). 
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate

namespace QD.M9FullextraClaim

/-- **Claim `M9FullextraClaim`**, proof of Lemma 14.20: "Thus the normalized conjugate error in operator
norm and the displacement errors are `o_M(1)` … Lemma 14.19 on the whole cube now permits a return to `E` and a change to
the prescribed nearby parameters. This gives the real branch and the claimed block, empirical and displacement bounds with their
stated margins. In particular `CJ^{γ₁}p_J` at the middle order is below `J^{ν₀/2}p_J` at order `q₀`". The event at the new length
(§14.15) requires "the small normalized conjugate error in operator norm, … and the middle profiles used in their proofs", and
"the comparisons of … Lemma 14.19 for the nearby parameters, with the two tails".

Clause map (paper clause; Lean form; difference and reason):

* Prefix: byte-identical to `QD.M9Full.Stmt` (interval, `c_*`, structural parameters through `C_emp` as in `QD.Induction.Stmt`;
  `∃ N₀ ∀ N ≥ N₀`; `∃ Cfull`; `∀ C_G`; `∃ D₀min ∀ D₀ ≥ D₀min`; `∃ Draw₀ ∀ D_raw ≥ Draw₀`; `∀ C_𝖺 C_𝖾` with `0 ≤ C_𝖾`;
  `∀ ε > 0`, `∀ δ > 0`, `∃ M₀`; the field, the Brownian family, `j ≥ 1` with `IH(j)`, and a datum at level `j` with `Z = []`), so
  the claim is applied with the constants of Lemma 14.20. Reason: these facts are proved in the same proof, on the same event,
  under the same hypotheses; no hypothesis is added.
* "outside probability `o(n^{-D_raw})`" (the probability of Lemma 14.20, whose proof establishes these facts on its event):
  `P {¬ …} ≤ δ n^{-D_raw}`, as in `QD.M9Full.Stmt`.
* "the real branch": `∃ g, IsPositiveBranch H S s_J E g`, `H = H^Λ_{s_J}`. Difference: the witness is not tied to that of
  `QD.M9Full.Stmt`; consumers identify the two by the uniqueness clause of Proposition 5.1 (`QD.Stability.Stmt`, positive branch).
* "the normalized conjugate error in operator norm … `o_M(1)`" (at `E + iJ^{-10}` in Step 2, carried back to `E` by
  Lemma 14.19; at `E` it is the `τ‖X⁺ - K⁺‖ = o_M(1)` of §14.15): `τ ‖twoRes G Gᴴ - walkKernel S s m m̄‖ ≤ ε` with
  `G = G_{s_J}(E)`, `m = msc(E)` (boundary value), `τ = J^{-2}`. `o_M(1)`: the `∀ ε > 0` before `M₀` of the prefix, as for the
  displacement errors of Lemma 14.20.
* "a change to the prescribed nearby parameters … the claimed block … bounds" and "`CJ^{γ₁}p_J` at the middle order": for every
  `z` with `Im z ≥ 0`, `‖z - E‖ ≤ 2J^{-10}`, real only at `z = E`, and every stability branch `gz` at `z` (`M4.IsStabilityBranch`:
  an upper solution, or the positive branch at `z = E`), `‖(G_z)_{xy}‖ ≤ Cfull J^{γ₁} p_J(x, y)` at order `q_mid`.
  Difference: the parameters are quantified directly instead of through the list `Z` of a datum. Reason: the parameters of `Z`
  are within `J^{-10}` of `E` in real part with height `≤ J^{-10}` (`IsDatum`), hence within `2J^{-10}`, and Lemma 14.19
  allows `CJ^{-10}` for any fixed `C`; quantifying them directly keeps the datum `Z = []` of Lemma 14.20. Case `z = E`,
  `gz = g`: the middle profile at `E` used in the proof (proof of Lemma 14.20 ).
* "with the two tails": both absolute block sums of `G_z` beyond `J^{1+γ₄/4}` at most `n^{-N}`, for the same `z, gz`
  (Lemma 14.19, the pair `(J^{1+γ₄/5}, J^{1+γ₄/4})`; the tails of Lemma 14.20 at `E` are the case `z = E`).

Source lines: statement of Lemma 14.20; proof §14.15, these facts; their use.

Not vacuous: the hypotheses are those of `QD.M9Full.Stmt` (satisfiable as for `QD.Induction.Stmt`; at `j = 1`, `IH(1)` is level
zero only). The conclusion is not junk: it asserts a positive branch (an invertible Jacobian and a solution), and the profile and
tail bounds at every upper solution near `E`, which exist (Proposition 5.1).

Uses: `M9EventClaim` (`QD.M9EventClaim.Stmt`, level `j ≥ 1`: the conjugate error, the middle profile at `E`, the middle profile
and the tails of `G_z` at the parameters of `Z`). Words of the proof: as Lemma 14.20 (Lemma 14.9, Lemma 14.16,
Lemma 14.17, Lemma 14.18, Lemma 14.19, Lemma 6.17, Lemma 14.2). -/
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
  ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∃ Cfull : ℝ,
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∃ Draw₀ : ℝ, ∀ Draw : ℝ, Draw₀ ≤ Draw →
  ∀ Ca Ce : ℝ, 0 ≤ Ce → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 [] →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B j
    let s := timeOf J
    let τ := tauOf J
    let m := mscBoundary E
    P {ω | ¬ ∃ g : Λ → ℂ, IsPositiveBranch (hermitianBM S W (timeOf J).toNNReal ω) S s E g ∧
        let H := hermitianBM S W (timeOf J).toNNReal ω
        let G := shiftedResolvent H S s (E : ℂ) g
        τ * matOpNorm (twoRes G Gᴴ - walkKernel S s m (conj m)) ≤ ε ∧
        ∀ (z : ℂ) (gz : Λ → ℂ), 0 ≤ z.im → ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) → (z.im = 0 → z = E) →
          M4.IsStabilityBranch H S s z gz →
          (∀ x y : Λ, matOpNorm (block (shiftedResolvent H S s z gz) x y) ≤
              Cfull * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
          BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N)) (shiftedResolvent H S s z gz)} ≤
      ENNReal.ofReal (δ * (n : ℝ) ^ (-Draw))

end QD.M9FullextraClaim
