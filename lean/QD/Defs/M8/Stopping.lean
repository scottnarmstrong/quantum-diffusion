module

public import QD.Defs.M8.Setup
public import QD.Defs.M8.Insertion
public import QD.Defs.M4.Bounds
public import Mathlib.Data.Set.Card

/-!
# The stopping rule of §13, reached times, and the rule of the inserted corrections

Source: §13.2 (the correction times, `Y'`, the comparison path) ("With `m` corrections
remaining let `q_max = q_* + 3m`. Just before an insertion we count the imminent correction.") (the stopping rule):

"On successful initialization stop at the first time, including either side of a correction, at which one of the following bounds
reaches its threshold or is violated, at one of the parameters (13.2). (i) The two distances in Definition 13.1 are at most `μ` and
every block of `G_s` has changed by at most `ℓ_in^{-0.01}` from its initial value. (ii) While
`h̃ ≤ 2h`, the three normalized pure displacement errors are at most one. (iii) The tests (8.2) with (7.16) and the
inequality (8.11) in its stated range hold in both orientations. We call a time reached if the initial estimate holds and the path
has not been stopped strictly earlier, distinguishing left and right limits. After failure of initialization or after stopping, take
every subsequent correction zero …"

**Readings.**
* "reaches its threshold or is violated": a time-side is unstopped when every quantity is *strictly* below its threshold. The
  tests are taken pointwise (every site, unit vector, multi-index, box): `QD.M8.JumpTestsStrict`, `QD.M8.JumpWeightedStrict` are
  `QD.M4.JumpTests 1`, `QD.M4.JumpWeightedHyp` with `<`. (The maxima over the unit spheres are attained, §11.2, Definition 8.10,
  so this is "the maximum is below the threshold".)
* Left and right limits. The comparison path `QD.M8.comparisonPath` includes the correction at `s` (right value); its left limit
  `QD.M8.comparisonPathLeft` omits it. The top order is `q_* + 3m` with `m` the corrections strictly after `s` on the right side,
  and the corrections at or after `s` on the left side ("just before an insertion we count the imminent correction").
* The shifted resolvent at each `z_j` is recomputed from the path (§13.2): the clauses ask for an upper solution `g` of the
  input at that time-side (`∃`; it is unique by Proposition 5.1). The initial data `G_{s₀}, g_{s₀}` come from `Ĥ_{s₀}`:
  the argument `g₀ j` is the upper solution of `Ĥ_{s₀}` at `z_j`, which `QD.M8.IsReachedLeft` requires.
* The times checked are `[s₀, t)` on both sides, and `s₀⁻` (the initial data) is one of them.
* An insertion at the correction time `s'` is made when `s'⁺` is reached, i.e. the path is reached and unstopped at `s'⁻`. A stop
  at `s'⁻` makes the correction at `s'` subsequent to it, so it is zero (`QD.M8.IsCorrectionRule`).

Side conditions (statements assert them): `ℓ_in > 1` (finitely many correction times, `s₀ > 0`: `Set.ncard`, `∑ᶠ` and `sSup`
are then the paper's), `ℓ > 0` (`QD.M8.jFin`), `Ḣ` interval-integrable (`QD.M8.driftIncrement`), and the inserted corrections
adapted. The rule `QD.M8.IsCorrectionRule` lets the admissible choice of boxes depend on the sample; measurability is the
statements' business.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Strict tests ((8.2) with (7.16), (8.11)) -/

/-- The orbital tests at one time with strict inequalities (Definition 8.5; the strict form of
`QD.M4.OrbitalTestsAt 1`): in both orientations (`G`, `G^*`), at every site `x₀` and unit vector `ψ` the fourth-power test with
threshold `w(U(ψ))` and, for every tested pair `(γ, k) ∈ 𝒯`, the column test; the block test at every pair of sites and the
Schatten test on every box `Λ' ∈ 𝒦`; each quantity strictly below its threshold. -/
def OrbitalTestsStrictAt (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (h b f : ℝ)
    (w : ℝ → ℝ) (qpol : ℕ) (𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))) (𝒦 : Set (Finset (Fin 3 → ℤ))) : Prop :=
  ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, QD.M3.IsUnitVec ψ →
      ∑ x, QD.M3.columnWeight G' x₀ ψ x ^ 2 < w (QD.M4.testU G₀ x₀ ψ) ∧
        ∀ p ∈ 𝒯, ∑ x, QD.M4.weightField S g₀ x * QD.M3.columnWeight (orbDisplaceNorm p.1 p.2 G') x₀ ψ x <
          h ^ 2 * QD.M4.testU G₀ x₀ ψ) ∧
    ∀ p ∈ 𝒯, (∀ x y, matOpNorm (block (orbDisplaceNorm p.1 p.2 G') x y) < b) ∧
      ∀ Λ' ∈ 𝒦,
        max (schattenNorm (2 * qpol) (orbProjSet M Λ' * QD.M4.weightedDisplaced S g₀ p.1 p.2 G'))
            (schattenNorm (2 * qpol) (QD.M4.weightedDisplaced S g₀ p.1 p.2 G' * orbProjSet M Λ')) < f * h ^ 2

/-- The tests with jumps at time `s` with strict inequalities (the strict form of `QD.M4.JumpTests 1`): `h = (1 - s + η)^{-1/2}`,
`h̃ = (1 - s)^{-1/2}`, thresholds `𝗐 = L^{-0.08}h²`, `𝖻 = L^{-0.01}`, `𝖿 = L^{10⁻⁴}`, the tested pairs `q_* ≤ |k| ≤ q_max` with the
denominators (7.16), the box `Λ`. -/
def JumpTestsStrict (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (L η s : ℝ)
    (qpol qstar qmax : ℕ) : Prop :=
  OrbitalTestsStrictAt S g₀ G₀ G (heightLength (1 - s) η) (QD.M4.bJump L) (QD.M4.fJump L)
    (fun _ => QD.M4.wJump L (heightLength (1 - s) η)) qpol
    (QD.M4.jumpTested L (heightLength (1 - s) 0) qstar qmax) {Λ}

/-- The inequality (8.11) in its stated range with a strict inequality (the strict form of `QD.M4.JumpWeightedHyp`,
Definition 8.9): if `h̃ ≤ h L^{10⁻⁸}`, then for `0 < |k| < q_*` and every site `y`,
`∑ₓ (S Im g_{s₀})ₓ |(x - y)^k|²/γ_{|k|}² ((X⁺)_{xy} + (X⁺)_{yx}) < 3^{-2q_*}/100 · (h̃²)^{1-|k|/q_*}(h²)^{|k|/q_*} Im g_{s₀,y}`,
with `X⁺ = 𝒳(G, G^*)`. -/
def JumpWeightedStrict (S : Matrix Λ Λ ℝ) (L s η : ℝ) (qstar : ℕ) (g₀ : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Prop :=
  heightLength (1 - s) 0 ≤ heightLength (1 - s) η * L ^ (1 / 10 ^ 8 : ℝ) →
    ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < qstar → ∀ y : Λ,
      ∑ x, QD.M4.weightField S g₀ x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 /
          QD.M3.jumpDenominators L (heightLength (1 - s) 0) qstar (multiIndexAbs k) ^ 2) *
        (twoRes G Gᴴ x y + twoRes G Gᴴ y x).re <
      (3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100 *
        ((heightLength (1 - s) 0 ^ 2) ^ (1 - (multiIndexAbs k : ℝ) / qstar) *
          (heightLength (1 - s) η ^ 2) ^ ((multiIndexAbs k : ℝ) / qstar)) * (g₀ y).im

/-! ### The clauses of the stopping rule at one time-side (§13.2) -/

/-- The clauses (i)-(iii) of the stopping rule hold strictly at the time `t` for the input `H` (the left or right value of the
comparison path at `t`) with the top order `q_max`: at every parameter `z_j` (`j ≤ j_fin`) there is an upper solution `g` of `H`,
with `G = G_t(z_j)`, and, with the initial data `G₀ = G_{s₀}(z_j)` of `H₀ = Ĥ_{s₀}` and its trace field `g₀ j`,
(i) the distance from the walk of the conjugate pair `(z_j, z̄_j)` (on the grid with averaging matrix `𝒬`) and the distance
`(τ + η_j)‖X⁺⁺ - K⁺⁺‖` of the repeated pair are `< μ`, and `‖(G - G₀)_{xy}‖ < ℓ_in^{-0.01}` for all sites;
(ii) if `h̃ ≤ 2h`, the three displacement errors are `< 1`;
(iii) the tests with jumps (`L = ℓ_in`, (7.16)) hold strictly, and (8.11) holds strictly in its range for `G` and `G^*`. -/
def StopClausesAt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar : ℕ)
    (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (qmax : ℕ) : Prop :=
  ∀ j ≤ jFin ℓ ℓin, ∃ g : Λ → ℂ, IsUpperSolution H S t (param E ℓ j) g ∧
    let z := param E ℓ j
    let G := shiftedResolvent H S t z g
    let G₀ := shiftedResolvent H₀ S (startTime ℓin) z (g₀ j)
    distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) (twoRes G Gᴴ) <
        ENNReal.ofReal μ ∧
      distSame (1 - t) z.im (twoRes G G) (walkKernel S t (scStieltjes z) (scStieltjes z)) < μ ∧
      (∀ x y : Λ, matOpNorm (block (G - G₀) x y) < ℓin ^ (-0.01 : ℝ)) ∧
      (heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
        ∀ i : Fin 3, displacementError (1 - t) z.im i (twoRes G Gᴴ)
          (walkKernel S t (scStieltjes z) (scStieltjes (conj z))) < 1) ∧
      JumpTestsStrict S (g₀ j) G₀ G ℓin z.im t qpol qstar qmax ∧
      JumpWeightedStrict S ℓin t z.im qstar (g₀ j) G ∧ JumpWeightedStrict S ℓin t z.im qstar (g₀ j) Gᴴ

/-! ### Left limits and the count of the remaining corrections -/

/-- The left limit of the comparison path at `s`, `Ĥ_s + ∑_{s' < s} Ỹ'_{s'}` (the value just before a correction at `s`). -/
noncomputable def comparisonPathLeft (ℓ ℓin : ℝ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s : ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Hhat s + ∑ᶠ (s' : ℝ) (_ : IsCorrectionTime ℓ ℓin s' ∧ s' < s), Ytilde s'

/-- The number of correction times strictly after `s` (the corrections remaining at the right side of `s`). -/
noncomputable def correctionsAfter (ℓ ℓin s : ℝ) : ℕ :=
  Set.ncard {s' : ℝ | IsCorrectionTime ℓ ℓin s' ∧ s < s'}

/-- The number of correction times at or after `s` (the corrections remaining at the left side of `s`, counting an imminent
correction at `s`, §13.2). -/
noncomputable def correctionsFrom (ℓ ℓin s : ℝ) : ℕ :=
  Set.ncard {s' : ℝ | IsCorrectionTime ℓ ℓin s' ∧ s ≤ s'}

/-- The preceding correction time before `s`, or `0` if there is none (§13.2: `Y'` is the integral of `Ḣ` "since the
preceding time, starting at zero for the first integral"). -/
noncomputable def prevCorrectionTime (ℓ ℓin s : ℝ) : ℝ :=
  sSup ({0} ∪ {s' : ℝ | IsCorrectionTime ℓ ℓin s' ∧ s' < s})

/-! ### Unstopped and reached time-sides (§13.2) -/

/-- The clauses of the stopping rule hold strictly at the right side of `t` (the comparison path with the correction at `t`, top
order `q_* + 3·#{corrections after t}`). -/
def UnstoppedRight (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar : ℕ)
    (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (t : ℝ) : Prop :=
  StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (Hhat (startTime ℓin)) g₀ t (comparisonPath ℓ ℓin Hhat Ytilde t)
    (qMax qstar (correctionsAfter ℓ ℓin t))

/-- The clauses of the stopping rule hold strictly at the left side of `t` (the comparison path without the correction at `t`,
top order `q_* + 3·#{corrections at or after t}`). -/
def UnstoppedLeft (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (qpol qstar : ℕ)
    (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (t : ℝ) : Prop :=
  StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (Hhat (startTime ℓin)) g₀ t (comparisonPathLeft ℓ ℓin Hhat Ytilde t)
    (qMax qstar (correctionsFrom ℓ ℓin t))

/-- The left side of `t` is reached (§13.2): the initial estimate Definition 13.1 holds for `Ĥ_{s₀}` (with the
constants `C_pr`, `q_in`, `μ₀`, the observation cube `Λ_obs`), `g₀ j` is the upper solution of `Ĥ_{s₀}` at `z_j` for every
`j ≤ j_fin`, and the path has not been stopped strictly earlier: both sides of every `u ∈ [s₀, t)` are unstopped. -/
def IsReachedLeft (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qstar : ℕ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (t : ℝ) : Prop :=
  InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (Hhat (startTime ℓin)) ∧
    (∀ j ≤ jFin ℓ ℓin, IsUpperSolution (Hhat (startTime ℓin)) S (startTime ℓin) (param E ℓ j) (g₀ j)) ∧
    ∀ u, startTime ℓin ≤ u → u < t →
      UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u ∧ UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ u

/-- The right side of `t` is reached (§13.2): the left side is reached and unstopped. -/
def IsReachedRight (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qstar : ℕ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (t : ℝ) : Prop :=
  IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t ∧
    UnstoppedLeft S 𝒬 E ℓ ℓin μ qpol qstar Hhat Ytilde g₀ t

/-! ### The rule of the inserted corrections (§13.2, §13.3, proof of Lemma 13.6) -/

/-- The inserted corrections `Ỹ'` follow the rule of §13 (one sample path; `Ĥ`, `Ḣ`, `Ỹ'` are its values): at every correction
time `s'`, if the right side of `s'` is reached, `Ỹ'_{s'}` is the truncated correction (`QD.M8.truncatedCorrection`) of the drift
integral `Y' = ∫_{s_prev}^{s'} Ḣ` (`s_prev` the preceding correction time, `0` for the first), for some admissible choice of boxes
(`QD.M8.IsInsertionBoxes` with constants `c₁, C₁`), built from the data just before `s'`: `h̃ = (1 - s')^{-1/2}`, the
denominators `γ` of (7.16) (`L = ℓ_in`), `q_max = q_* + 3·#{corrections at or after s'}`, the weight `Ψ` of (13.11) of
the shifted resolvents `G_{s'⁻}(z_j)` of the left value of the path (with `h_j = (1 - s' + η_j)^{-1/2}`) and its Fejér average
`Ψ̂`; otherwise (failed initialization, or stopped) `Ỹ'_{s'} = 0`. -/
def IsCorrectionRule (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qstar : ℕ) (c₁ C₁ : ℝ) (Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) : Prop :=
  ∀ s', IsCorrectionTime ℓ ℓin s' →
    let hT := heightLength (1 - s') 0
    let γ := QD.M3.jumpDenominators ℓin hT qstar
    let qm := qMax qstar (correctionsFrom ℓ ℓin s')
    let Hl := comparisonPathLeft ℓ ℓin Hhat Ytilde s'
    (IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ s' →
      ∃ (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (N : ℕ) (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N)
        (xQ : Fin N → Fin 3 → ℤ),
        (∀ j ≤ jFin ℓ ℓin, ∃ g : Λ → ℂ, IsUpperSolution Hl S s' (param E ℓ j) g ∧
          G j = shiftedResolvent Hl S s' (param E ℓ j) g) ∧
        IsInsertionBoxes Λ c₁ C₁ hT B assign xQ ∧
        Ytilde s' = truncatedCorrection ℓin qm γ
          (fejerAverage hT (weightFull (jFin ℓ ℓin) qm ℓin γ (fun j => heightLength (1 - s') (eta ℓ j)) G))
          B assign xQ (driftIncrement Hdot (prevCorrectionTime ℓ ℓin s') s')) ∧
    (¬ IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ s' → Ytilde s' = 0)

end QD.M8
