module

public import QD.Defs.M13.Level
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance
public import QD.Defs.Setting.Boundary
public import QD.Defs.Observables.Laws
public import UnboundedSpectral.Defs.Calculus

/-!
# Claim `LagEventClaim` (the lag event (18.21) and (18.20)): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.LagEventClaim

/-- **Claim `LagEventClaim`**, §18.5 (the lag, (18.20), (18.21)).

Paper: "Fix `l ∈ ℕ₀` and let `j₀` be the least integer `j₀ ≥ 1` with `B^{-j₀}(1+3(l+2)³) < β/10⁵`. For `r ≥ C` the level `j` of
`r` … satisfies `j > j₀` … Let `L := J_{j-j₀}` … (18.20) `L^{ν₀} ≤ J^{σ/10⁵}`, `L^{ν₀} ≤ J^{ν₂/20}`, `K := L^{1/50}`
satisfies `K^{3(l+2)³} ≤ J^{β/(5·10⁶)} ≤ r^{β/10⁹}`. We use Proposition 15.2 at the length `L` with `D = D₁ := 1200B^{j₀+1}`
… for the at most `Cr³` sources `|x| ≤ (C_supp+1)r`. It fails with probability at most `Cr³L^{-D₁} ≤ Cr^{-3}`. On its event, for
`E ∈ I` and these `x, y`, (18.21) `¼L^{-ν₀} Id ⪯ [Im G^∞]_{xx}(E+i0) ⪯ 3L^{ν₀} Id`, `‖[Im G^∞]_{xy}(E+i0)‖ ≤ 3L^{ν₀}`."
(`D₁` is `D1lag`.)

Standing prefix of §§18–22, in this order:
* the law: `μc` with `IsAdmissibleLaw μc cstar Rdep` ((C1)–(C3) for the law of `c`; (H) is the model predicate below);
* "a compact interval `I₀ ⊂ (-2,2)` fixed first": `I₀ = [a₀, b₀]`, `-2 < a₀ ≤ b₀ < 2`;
* "the structural parameters … of Theorem 3.3 on `I₀`": the prefix of Theorem 3.3
  (`QD.Induction.Stmt`) restricted to the items used, in its order: `∃ ν₀max γ₂max > 0`,
  `∃ Cemp₀ qStar₀ m₀` (threshold functions of the earlier items), `∀ p : M9.Params` with `p.Admissible`, the four orders
  integers, `p.ν₀ ≤ ν₀max`, `p.γ₂ ≤ γ₂max`, `∀ C_emp ≥ Cemp₀ p.ν₀ p.b p.b₃` with `qStar₀ C_emp ≤ p.qStar ≤ p.m`,
  `m₀ p.qStar ≤ p.m` (the lines of Theorem 3.3; `C_emp` occurs only in these thresholds); `C_pr, C_bulk, C_G, D₀` do not occur
  and are chosen in the proof. The thresholds come after the law and `I₀`. The lengths are `J_j = lengthJ M p.B j`;
* "`c_D` a common lower bound for the powers in Proposition 17.1 and Proposition 17.2, `ν` the exponent of the spectral range"
  (§18):
  `∃ cD ν > 0` after the law, `I₀` and `p`; then every admissible choice of the exponents, `∀ ν₁ ν₂ σ β` with
  `RowExponents cD ν ν₁ ν₂`, `M17Powers ν₁ ν₂ σ` (18.19), `BetaChoice p.B σ β` (§18.5; "We use the exponents `σ`
 ` and `β`", §22; `β` enters the lag);
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.

Clause map (paper clause; Lean form; difference and reason):

* Fixed data: the bulk interval `I = [a, b]` (`a₀ < a ≤ b < b₀`), `C_supp > 0` (the paper's radius `C_supp + 1` is a fixed
  datum; the users pass `C_supp + 1`), `l : ℕ`.
* "with high probability" (the failure bound `Cr^{-3}`): `HoldsWHP` (the event depends only on `r`).
* The level and the lag: for every `j` with `IsLevelOf M p.B r j` and the lag `j₀` (`IsLagIndex p.B β l j₀`): **Added conclusion**
  `j₀ < j` ("for `r ≥ C`", absorbed in the threshold of `HoldsWHP`); `L = lagLength M p.B j j₀`, `J = lengthJ M p.B j`.
* (18.20) as additional conclusions (deterministic given `r ≥ C`; the users cite them): `L^{ν₀} ≤ J^{σ/10⁵}`,
  `L^{ν₀} ≤ J^{ν₂/20}`, `K^{3(l+2)³} ≤ J^{β/(5·10⁶)}` and `≤ r^{β/10⁹}` for `K = shellConst L`; `ν₀ = p.ν₀`.
* (18.21) "for `E ∈ I` and these `x, y`": for every calculus `Φ` (one exists), `∀ E ∈ I`, `∀ x y` with
  `Site.norm ≤ C_supp r`: the boundary blocks `G_{xx}, G_{xy}, G_{yx}(E+i0)` exist (`[Im G^∞](E+i0)` presupposes them),
  and with `[Im G]_{xx} = (2i)⁻¹(G_{xx} - G_{xx}^*)`, `[Im G]_{xy} = (2i)⁻¹(G_{xy} - G_{yx}^*)`:
  `[Im G]_{xx} - ¼L^{-ν₀}·1 ⪰ 0`, `3L^{ν₀}·1 - [Im G]_{xx} ⪰ 0` (Loewner order on `M × M` Hermitian matrices) and
  `matOpNorm [Im G]_{xy} ≤ 3L^{ν₀}`.

Not vacuous: as for the propositions (satisfiable hypotheses; an event).

Uses: Proposition 18.2, Proposition 21.4 ((18.21) with `l = 0`, `L^{ν₀} ≤ J^{σ/10⁵}`), Proposition 22.2, Proposition 22.3
(proof of Proposition 22.2: the lag with `C_supp + 1`), Corollary 19.5 (`j₀`, `D1lag`, (18.20)).

Words of the paper's proof: Proposition 15.2 at the length `L` with confidence `D1lag` for each source and a union bound; (15.3)
at `L`; positivity on two sites. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∃ cD ν : ℝ, 0 < cD ∧ 0 < ν ∧
  ∀ ν₁ ν₂ σ β : ℝ, RowExponents cD ν ν₁ ν₂ → M17Powers ν₁ ν₂ σ → BetaChoice p.B σ β →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ (Csupp : ℝ) (l : ℕ), 0 < Csupp →
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      ∀ j j₀ : ℕ, IsLevelOf M p.B r j → IsLagIndex p.B β l j₀ →
      let J := lengthJ M p.B j
      let L := lagLength M p.B j j₀
      j₀ < j ∧
      L ^ p.ν₀ ≤ J ^ (σ / 10 ^ 5) ∧ L ^ p.ν₀ ≤ J ^ (ν₂ / 20) ∧
      shellConst L ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ J ^ (β / (5 * 10 ^ 6)) ∧
      J ^ (β / (5 * 10 ^ 6)) ≤ (r : ℝ) ^ (β / 10 ^ 9) ∧
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
        ∃ Bxx Bxy Byx : Matrix (Fin M) (Fin M) ℂ,
          IsBoundaryBlock Φ E x x Bxx ∧ IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
          let ImXX := (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)
          (ImXX - (((L ^ (-p.ν₀) / 4 : ℝ) : ℂ) • 1)).PosSemidef ∧
          ((((3 * L ^ p.ν₀ : ℝ) : ℂ) • 1) - ImXX).PosSemidef ∧
          matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ 3 * L ^ p.ν₀)

end QD.LagEventClaim
