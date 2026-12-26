module

public import QD.Defs.M9.Event

/-!
# Claim `M9BaseextraClaim` (the facts the proof of Lemma 14.21 establishes beyond its statement): the exact statement

Source: proof of Lemma 14.21 (proof of
Lemma 14.21), used at §14.15 (the event at the new length). 
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexOrder

namespace QD.M9BaseextraClaim

/-- **Claim `M9BaseextraClaim`**, proof of Lemma 14.21: "The profiles of Proposition 11.6 at the
middle and further orders give (14.28) for the block bounds and the tails at radius `J₀^{1+γ₄/10}`, using
(14.4). All single-parameter estimates here can be taken with arbitrarily high fixed polynomial confidence." The event
at the new length (§14.15) requires "the middle profiles used in their proofs" at level zero, and the comparisons of
Lemma 14.19 for the nearby parameters, whose hypotheses at `z₀ = E` are exactly this block (the bounds of (14.28) and
the tails at the smaller radius of the pair `(J^{1+γ₄/10}, J^{1+γ₄/5})`).

Clause map (paper clause; Lean form; difference and reason):

* Prefix: the structural parameters through `C_emp` byte-identical to `QD.M9Base.Stmt` (interval, `c_*`, `C_pr`, `C_bulk`,
  `M9.Params`, `C_emp`), so the claim is applied with the constants of Lemma 14.21.
* "the block bounds" of (14.28) (`QD.M9Removal.Stmt`: `‖G_{xy}‖ ≤ J^{γ₁}p_J` at the middle order and
  `Im G_{xx} ⪰ J^{-γ₁}`), "up to fixed factors" as in Lemma 14.19: `∃ Cbase > 0`, then `‖G_{xy}‖ ≤ Cbase J₀^{γ₁} p_{J₀}(x, y)` at
  order `q_mid` and `Im G_{xx} - Cbase⁻¹ J₀^{-γ₁} ⪰ 0` for every site. Difference from `QD.M9Base.Stmt`: `∃ Cbase` comes before
  `∃ N₀ ∀ N ≥ N₀` (there, after), and `0 < Cbase` is asserted. Reason: the middle-order profile of Proposition 11.6 and the bounds
  of (14.28) do not involve the tail precision `N` (only the "further orders" do), and the consumer must choose the
  precision after the constant: Lemma 14.19 (`QD.M9Change.Stmt`) takes `∀ C₁ (> 0) Cpar N ∃ N₀`, with `C₁` the factor of these
  bounds and `n^{-N₀}` the tail precision it needs; with `Cbase` after `N` that choice would be circular. The positivity is
  that of the paper's constant and is what Lemma 14.19 requires of `C₁`.
* "the tails at radius `J₀^{1+γ₄/10}`": both absolute block sums of `G` beyond `J₀^{1+γ₄/10}` at most `n^{-N}`; precision
  `∃ N₀ ∀ N ≥ N₀` as in `QD.M9Base.Stmt` ("arbitrarily high fixed polynomial confidence").
* "At `J = J₀`": level `0`, a datum at level `0` with `Z = []`, `H = H^Λ_{s_{J₀}}`, `G = G_{s_{J₀}}(E)` at a positive branch `g`,
  asserted to exist. Difference: the witness is not tied to that of `QD.M9Base.Stmt`; consumers identify the two by the
  uniqueness clause of Proposition 5.1 (`QD.Stability.Stmt`, positive branch).
* "outside probability `o(n^{-D_raw})`" with arbitrary confidence: `∀ D_raw`, `∀ δ > 0`, `∃ M₀`, `P {¬ …} ≤ δ n^{-D_raw}`, as in
  `QD.M9Base.Stmt`. Difference: no `∀ ε > 0` (the block has no vanishing quantity). No induction hypothesis ("We have used no
  count at level zero").

Source lines: statement of Lemma 14.21; proof Lemma 14.21, this fact; its use §14.15.

Not vacuous: the hypotheses are those of `QD.M9Base.Stmt` (satisfiable: an `M9.Params` example and data at level zero). The
conclusion is not junk: it asserts a positive branch and a strictly positive lower bound `Cbase⁻¹ J₀^{-γ₁} > 0` on each diagonal
block of `Im G`.

Uses: `M9EventClaim` (`QD.M9EventClaim.Stmt`, level `0`: with the (G3) clause of Lemma 14.21 and Lemma 5.13 for the
conjugate error at `E`, this block is the hypothesis of Lemma 14.19 at `z₀ = E`, radius pair `(J₀^{1+γ₄/10}, J₀^{1+γ₄/5})`,
which gives the middle profile and the tails at the parameters of `Z`). Words of the proof: as Lemma 14.21 (Proposition 12.4,
Proposition 10.3, Proposition 11.1, Proposition 11.6, (14.4)). -/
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
  ∃ Cbase : ℝ, 0 < Cbase ∧
  ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∀ Draw : ℝ, ∀ δ : ℝ, 0 < δ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk 0 Λ n E 𝒢 [] →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B 0
    P {ω | ¬ ∃ g : Λ → ℂ, IsPositiveBranch (hermitianBM S W (timeOf J).toNNReal ω) S (timeOf J) E g ∧
        let G := shiftedResolvent (hermitianBM S W (timeOf J).toNNReal ω) S (timeOf J) (E : ℂ) g
        (∀ x y : Λ, matOpNorm (block G x y) ≤ Cbase * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
        (∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - (((Cbase⁻¹ * J ^ (-p.γ₁)) : ℝ) : ℂ) • 1)) ∧
        BlockTailsAtMost (J ^ (1 + p.γ₄ / 10)) ((n : ℝ) ^ (-N)) G} ≤
      ENNReal.ofReal (δ * (n : ℝ) ^ (-Draw))

end QD.M9BaseextraClaim
