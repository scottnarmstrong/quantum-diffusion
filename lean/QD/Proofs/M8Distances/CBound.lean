module

public import QD.Statements.M8.M8Distances
public import QD.Proofs.M8Distances.Start
public import QD.Lib.M8LawSetting

/-!
# Lemma 13.8: the per-interval bound of Step 3 (Step 3 ), as a proposition

"On each correction interval and for each `j` and each mesh horizon, outside an event of probability `≤ ε/(5K_corr(j_fin + 1)|mesh|)`,
the stopped block increments are `≤ ℓ_in^{-0.02}/(2K_corr)` and the distance increments are `≤ ℓ_in^{-0.014}/K_corr`."

**Block bound per interval: `ℓ_in^{-0.02}/(2K_corr)`, not `ℓ_in^{-0.02}/2`**. With `/2`, summed over
the `K_corr` intervals that gives `K_corr ℓ_in^{-0.02}/2`, which exceeds the lemma's `ℓ_in^{-0.02}` once `K_corr ≥ 2`. The paper's
per-interval change `CR^{200}υ(1 + ℓ_in^{0.0005}) ≤ ℓ_in^{-0.039}` (proof of Lemma 13.8, `υ = ℓ_in^{-0.04}`) is below
`ℓ_in^{-0.02}/(2K_corr)`
since `K_corr = O(log ℓ)` and `ℓ ≤ ℓ_in^{C_vol}`, so Step 3 proves this form equally.

* `kCorr ℓ ℓ_in`: the number `K_corr` of correction times (`M8.IsCorrectionTime`, §13.2).
* `meshHorizons ℓ ℓ_in C_m`: the horizons of the comparisons, the polynomial mesh `s₀ + iℓ_in^{-C_m} ≤ s_fin` and the
  correction times; `|mesh|` is its cardinality.
* `IsCorrectionInterval ℓ ℓ_in c c'`: `c < c'` are consecutive correction times.

The constants come in the order of the target: `μ_max` after `c_*, I, C_pr, c₁, C₁`; `q*₀` after `C_vol`,
`q_pol` and the mesh exponent `C_m`; `M₀` after `ε`. The setting is that of `QD.M8Distances.Stmt` (all its hypotheses, verbatim),
with `μ₀ < μ`. For every distance bound `K` and every correction interval `[c, c')`, `j ≤ j_fin` and horizon `s' ≥ c`, the event is
the set of samples with a time `t ∈ [c, c')` whose left side is reached (`M8.IsReachedLeft`: every side of `[s₀, t)` unstopped,
i.e. `M8.StopClausesAt` there), at every side of `[s₀, t)` the bounds `Good … K` hold for every `j'` and every upper solution,
and for some upper solutions `g'` at `c` and `g` at `t` (right values of the path; `G' = G_c(z_j)`, `G = G_t(z_j)`) one of these
fails: (i) `‖(G - G')_{xy}‖ ≤ ℓ_in^{-0.02}/(2K_corr)` for all blocks; (ii) if `t ≤ s'`, the distance at the horizon `s'` between the
continued data, `dist_{1-s'}(cont_{s'-c}X_c, cont_{s'-t}X_t) ≤ ℓ_in^{-0.014}/K_corr`, for the conjugate pair (`distOpp`, data
`v_c`, `v_t`, `X = 𝒳(G, G^*)`) and (`distSame`) for the repeated pair (`X = 𝒳(G, G)`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The number `K_corr` of correction times (§13.2). -/
noncomputable def kCorr (ℓ ℓin : ℝ) : ℕ :=
  Set.ncard {s : ℝ | M8.IsCorrectionTime ℓ ℓin s}

/-- The horizons of the comparisons (proof of Lemma 13.8): the polynomial mesh `s₀ + iℓ_in^{-C_m}` (`i ∈ ℕ`) up to `s_fin`,
and the
correction times. -/
def meshHorizons (ℓ ℓin : ℝ) (Cm : ℕ) : Set ℝ :=
  {s : ℝ | (∃ i : ℕ, s = M8.startTime ℓin + i * ℓin ^ (-(Cm : ℝ))) ∧ s ≤ M8.finTime ℓ ∨ M8.IsCorrectionTime ℓ ℓin s}

/-- `c < c'` are consecutive correction times: the correction interval `[c, c')`. -/
def IsCorrectionInterval (ℓ ℓin c c' : ℝ) : Prop :=
  M8.IsCorrectionTime ℓ ℓin c ∧ M8.IsCorrectionTime ℓ ℓin c' ∧ c < c' ∧
    ∀ s, M8.IsCorrectionTime ℓ ℓin s → ¬ (c < s ∧ s < c')

/-- The conclusion of Step 3 at one time `t` of the interval `[c, c')`, for `z = z_j`, the right values `H'` at `c` and `H` at
`t`, and the horizon `s'`: for all upper solutions, (i) the block increments and (ii) for `t ≤ s'` the distance increments at the
horizon. -/
def IntervalConcl (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (ℓin Kc : ℝ) (z : ℂ) (c t s' : ℝ)
    (H' H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ g' : Λ → ℂ, IsUpperSolution H' S c z g' → ∀ g : Λ → ℂ, IsUpperSolution H S t z g →
    let G' := shiftedResolvent H' S c z g'
    let G := shiftedResolvent H S t z g
    (∀ x y : Λ, matOpNorm (block (G - G') x y) ≤ ℓin ^ (-0.02 : ℝ) / (2 * Kc)) ∧
    (t ≤ s' →
      distOpp S 𝒬 (1 - s') (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (traceGap g' (fun x => conj (g' x))) (continuation S (s' - c) (twoRes G' G'ᴴ))
          (traceGap g (fun x => conj (g x))) (continuation S (s' - t) (twoRes G Gᴴ)) ≤
        ENNReal.ofReal (ℓin ^ (-0.014 : ℝ) / Kc) ∧
      distSame (1 - s') z.im (continuation S (s' - c) (twoRes G' G')) (continuation S (s' - t) (twoRes G G)) ≤
        ℓin ^ (-0.014 : ℝ) / Kc)

/-- **The per-interval bound of Step 3** (Step 3, proof of Lemma 13.8). -/
def CIntervalBound : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax → ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ < μ →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol → ∀ Cm : ℕ,
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid → ∀ ε : ℝ, 0 < ε →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    let jfin := M8.jFin ℓ ℓin
    QD.Lib.M8LawSetting.ForallLawSample S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁ sFin
      fun Ω _ P _ _ _ F _ What _ g₀ Ytilde =>
    let P' := P[|F]
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let Reached : Ω → ℝ → Bool → Prop := fun ω t side => if side = true then RR ω t else RL ω t
    let Hside : Ω → ℝ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω t side =>
      if side = true then M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t else M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t
    let G0 : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω j =>
      shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)
    ∀ K : ℝ, ∀ c' c'' : ℝ, IsCorrectionInterval ℓ ℓin c' c'' → ∀ j, j ≤ jfin →
    ∀ s' ∈ meshHorizons ℓ ℓin Cm, c' ≤ s' →
    P' {ω | ∃ t : ℝ, c' ≤ t ∧ t < c'' ∧ RL ω t ∧
        (∀ u, s₀ ≤ u → u < t → ∀ side : Bool, Reached ω u side → ∀ j', j' ≤ jfin → ∀ g : Λ → ℂ,
          IsUpperSolution (Hside ω u side) S u (M8.param E ℓ j') g →
          Good S 𝒬 E ℓ ℓin K (G0 ω j') (Hside ω u side) u j' g) ∧
        ¬ IntervalConcl S 𝒬 ℓin (kCorr ℓ ℓin) (M8.param E ℓ j) c' t s'
          (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) c') (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t)} ≤
      ENNReal.ofReal (ε / (5 * kCorr ℓ ℓin * (jfin + 1) * (meshHorizons ℓ ℓin Cm).ncard))

end QD.M8Distances
