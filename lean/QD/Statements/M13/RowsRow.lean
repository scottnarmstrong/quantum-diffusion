module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level

/-!
# Lemma 18.4 (Moments of the row): the exact statement
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.RowsRow

/-- **Lemma 18.4** (setting §18.2; proof Lemma 18.4).

"Assume the block comparison (18.3) and the column bounds of Proposition 11.7. For `J² ≤ h ≤ n` and `0 ≤ 2q ≤ q_*`,
`‖Y_s‖₂ ≤ C√h`, `∑_x w_x (1 + |x - x₀|_∞/h)^q |Y_s(x)| ≤ Ch²`, `∑_x (1 + |x - x₀|_∞/h)^q [|Y_s| S (|X_s| + |K_s|)]_x ≤ Ch⁴`. Here the
absolute values inside the matrix product are entrywise." Inputs "normalized by `U(ψ₁) = U(ψ₂) = 1`".

Clause map (paper clause; Lean form; difference and reason):

* Standing prefix and "the event": as in `QD.RowsInitial.Stmt` (prefix of Theorem 3.3; `QD.M13.RowsEvent` for the constants `κ` and the
  precision `μ`; deterministic for every Hermitian range-one path satisfying it). "Assume (18.3) and the column bounds of
  Proposition 11.7": both hold on the event (Lemma 18.3, and `QD.M13.ColumnsGood` is part of the event), so the lemma is stated on the
  event. **Reading**: stating it on the event, not on the two estimates, avoids using the conclusion of Lemma 18.3 as a hypothesis.
* The inputs: `ψ₂` at a site `x₀`, `ψ₁` at a site `y` (vectors on the orbitals vanishing off the site), possibly equal
  sites, at any distance ("The constants in this argument are then independent of the distance between the sites"), with
  `U(ψ₁) = U(ψ₂) = 1` (`QD.rowForm J G_{s_J}(E)`, (18.2), at every positive branch at `(s_J, E)`).
* "For a prescribed pair": two upper representatives `z₁, z₂` of one prescribed entry with `η > 0` and signs `up₁, up₂`
  (the signed parameters `z_i` or `z̄_i`, §18.1); the paper's pairs of (18.1) are such pairs, and the lemma's proof
  uses only that the pair is listed. `G_s(z_i)` is `QD.M13.signedRes` of the shifted resolvent at every stability branch.
* The row `Y_s = QD.rowVector`, `X_s = X_s(z₂, z₁) = twoRes G₂ G₁`, `K_s = walkKernel S s m₂ m₁` with the signed semicircle values
  (`QD.M13.signedMsc`), (18.6).
* "`J² ≤ h ≤ n`": `h = heightLength (1 - s) η`, and `s_J ≤ s ≤ s_fin` (the times of the event); "`0 ≤ 2q ≤ q_*`": `2q ≤ κ.q_*`.
* The weight `w = 𝟙 + w^E + u^E + S u^E` (proof of Lemma 18.3) is `QD.M7.columnWeightW S g_E G_E` (the same formula, see
  `QD.Defs.M13.Rows`). The three bounds as stated, `|x - x₀|_∞ = supDist`; `[|Y| S (|X| + |K|)]_x = ∑_{x', y'} |Y(x')| S_{x'y'}
  (|X_{y'x}| + |K_{y'x}|)`.

Not vacuous: as `QD.RowsInitial.Stmt`; inputs with `U(ψ) = 1` exist at every site (the form is positive on a site).

Uses: Lemma 18.5, Lemma 18.6, Lemma 18.7 (§18.4).

Words of the paper's proof: `p_{1,x}, p_{2,x}` and Cauchy–Schwarz; the whole power on the column from `x₀`; the rows of `X_s` by
(2.2), (11.18) and `Im g_{s_J, y'}(z) ≤ u^z_{y'} ≤ C u^E_{y'}`; `K_s` by (18.4); the triangle inequality for the
displacement and summation leaving `𝟙 + S u^E ≤ w`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ κ : M13.RowsConstants, κ.Cemp = Cemp → (κ.qStar : ℝ) = p.qStar → (κ.q₀ : ℝ) = p.q₀ → 1 ≤ κ.Cpr →
  ∃ (C μ₁ : ℝ) (M₀ : ℕ), 0 < C ∧ 0 < μ₁ ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₁ → ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ ν₁ : ℝ, 0 < ν₁ →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ ⌈r ^ 4⌉₊ → ∀ 𝒢 : Finpartition Λ,
  ∀ E ∈ Set.Icc a b,
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0),
    (E, 0, [(E : ℂ)]) ∈ 𝓛 → (∀ e ∈ 𝓛, M13.IsRowsEntry (lengthJ M p.B j) E r ν₁ ⌈r ^ 4⌉₊ e.1 e.2.1 e.2.2) →
  ∀ Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ s, (Hs s).IsHermitian ∧ IsRangeOne (Hs s)) →
    M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta Hs →
    let J := lengthJ M p.B j
    let S := walkMatrix c Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal

    let n := ⌈r ^ 4⌉₊
    ∀ gE : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E gE →
    let GE := shiftedResolvent (Hs sJ) S sJ (E : ℂ) gE
    let w := M7.columnWeightW S gE GE
    ∀ e ∈ 𝓛, 0 < e.2.1 → ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, ∀ up₁ up₂ : Bool,
    ∀ s : ℝ≥0, sJ ≤ s → (s : ℝ) ≤ M7.finalTime n e.2.1 →
    let h := heightLength (1 - s) e.2.1
    J ^ 2 ≤ h → h ≤ n →
    ∀ gs : ℂ → Λ → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) S s z (gs z)) →
    let G₁ := M13.signedRes up₁ (shiftedResolvent (Hs s) S s z₁ (gs z₁))
    let G₂ := M13.signedRes up₂ (shiftedResolvent (Hs s) S s z₂ (gs z₂))
    let X := twoRes G₂ G₁
    let K := walkKernel S s (M13.signedMsc up₂ z₂) (M13.signedMsc up₁ z₁)
    ∀ x₀ y : Λ, ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
    let Y := rowVector G₂ G₁ ψ₂ ψ₁
    √(∑ x, ‖Y x‖ ^ 2) ≤ C * √h ∧
    ∀ q : ℕ, 2 * q ≤ κ.qStar →
      ∑ x, w x * (1 + (supDist x.1 x₀.1 : ℝ) / h) ^ q * ‖Y x‖ ≤ C * h ^ 2 ∧
      ∑ x, (1 + (supDist x.1 x₀.1 : ℝ) / h) ^ q *
          ∑ x', ∑ y', ‖Y x'‖ * S x' y' * (‖X y' x‖ + ‖K y' x‖) ≤ C * h ^ 4

end QD.RowsRow
