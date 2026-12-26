module

public import QD.Defs.M9.Parameters
public import QD.Defs.M12.Coefficients
public import QD.Defs.M12.Packets
public import QD.Defs.M11.Cube
public import QD.Defs.M10.Coupling

/-!
# Proposition 17.1 (Resolvent averages at time one): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Matrix ComplexConjugate

namespace QD.PResponse

/-- **Proposition 17.1** (setting §17; proof Proposition 17.1).

Clause map (paper clause; Lean form; difference and reason):

* Setting (§16.2): `IsAdmissibleLaw μ c_* R_dep`; a random field `c` of law `μ`, `ℱ₀`-measurable, and a Brownian family
  `W` (independent of `c`); the cube inputs `H^Λ_s = QD.hermitianBM (walkMatrix c Λ) W s`; `G_1(z) = (H^Λ_1 - z)^{-1}`,
  `X_1(z_1,z_2) = QD.twoRes (G_1(z_1)) (G_1(z_2))`. `E ∈ I`, `J = J_j`, `J^{200} ≤ r ≤ J^{200B}`, `Λ` of side `⌈r⁴⌉` centred
  within one site of `0`. `(a_J, ρ_J)`: every `A` with `QD.IsCoeffMatrixJ` and `QD.massJ` (the named pair of Proposition 16.1).
  The Theorem 3.3 prefix restricted to the L1 block (`p.B`), before the law.
* Exponents (§16, §16.1): "There exists `c > 0`, unchanged by decreasing `ν`" and "`0 < ν < 10^{-3}` sufficiently
  small with `2ν ≤ ν_h`": `∃ c > 0`, then (existential threshold) `∃ ν̄ > 0, ∀ ν ∈ (0, ν̄]` (`ν_h` is an exponent of
  Proposition 16.3, absorbed in `ν̄`), then `∃ C`. "for every `D`, `M ≥ M_0(D)`": `∀ k D`, `∃ M₀ C_D` ("may also depend on … the
  polynomial bounding a prescribed list": the list degree `k`).
* "outside an event of probability at most `C_Dr^{-D}`, simultaneously for all pairs in (17.2) in either order and all such
  tests": the outer probability of the complement `≤ C_D r^{-D}`; inside the event: the real branch `g` at `E` (time `s_J`)
  exists, `υ = Im g/v_*` (`QD.massRatio`), and for every mixed pair (`QD.IsM12Pair` in either order), every tests `f_1, f_2` with
  `QD.IsTestFunctionWithin J^ν` (§16.1), and every decaying solution `ū` at `ζ = r²Δ/v_*` with `Δ` from the upper parameter first:
  first line `|r^{-5}∑ f_2(x/r) X_1 f_1(y/r) - ρ_J∫f_2ū| ≤ CJ^{-c}` (`QD.testPairing`; `O(J^{-c})` read as `≤ CJ^{-c}`),
  second line `‖r^{-2}X_1f_{1,r} - υū_r‖_{(r)} + ‖r^{-2}X_1ᵗf_{1,r} - υū_r‖_{(r)} ≤ CJ^{-c}` (`QD.scaledNorm`).
* "For equal signs in the same ranges with common `|Im z|`, take `ū = 0`": pairs with `(z_1, z̄_2)` or `(z̄_1, z_2)` in
  (17.2).
* "Given one prescribed list of pairs of either sign type of polynomial size in `r`, the event can be chosen to give (17.4)
  also for `𝒴` on that list": for every deterministic list `L` with `card L ≤ r^k` of such pairs, the event also contains, for `𝒴
  = (Id - τX_{s_J}(z_1,z_2)S)^{-1}X_{s_J}(z_1,z_2)` ((17.3); `X_{s_J}` from the upper solutions at `s_J`, a lower
  parameter by the adjoint), the invertibility of `Id - τX_{s_J}S` (added: the paper's `𝒴` presupposes it) and both lines. The
  upper solutions at `s_J` exist (added, so that the clause on every choice `gU` is not vacuous).

Satisfiable: admissible laws and Brownian families exist; `L = ∅`, `k = 0` gives the main event.

Uses: Proposition 3.5 (the first line with `D = 1`), Proposition 17.2, Proposition 3.6, Lemma 18.7,
Proposition 18.2 (`𝒴` on prescribed lists).

Words of the paper's proof: Lemma 17.3; the equation for the continuation; Proposition 16.3 at `ζ = r²Δ/v_*`;
(17.9); (G6); Proposition 16.2; nets of parameters and tests; (17.18). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  ∀ (μ : Measure Cond) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
  ∃ c : ℝ, 0 < c ∧ ∃ νmax : ℝ, 0 < νmax ∧ ∀ ν : ℝ, 0 < ν → ν ≤ νmax → ∃ C : ℝ,
  ∀ (k D : ℝ), 0 < D → ∃ (M₀ : ℕ) (CD : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ E ∈ Set.Icc lo hi, ∀ (j : ℕ) (r : ℝ) (a₀ : Site),
    let J := lengthJ M B j
    let n := ⌈r ^ 4⌉₊
    let Λ := cube a₀ n
    J ^ (200 : ℝ) ≤ r → r ≤ J ^ (200 * B) → IsCubeCenteredNear 0 n Λ →
  ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μ) sol E J A →
    let ρJ := massJ (inputLaw μ) sol E J
    let vs := vStarReal E
    let τ := tauOf J
    let Mixed : ℂ → ℂ → Prop := fun z₁ z₂ => IsM12Pair J r ν E z₁ z₂ ∨ IsM12Pair J r ν E z₂ z₁
    let Equal : ℂ → ℂ → Prop := fun z₁ z₂ => IsM12Pair J r ν E z₁ (conj z₂) ∨ IsM12Pair J r ν E (conj z₁) z₂
    let Test : (EuclideanSpace ℝ (Fin 3) → ℂ) → Prop := IsTestFunctionWithin (J ^ ν)
    -- both lines of (17.4) for a matrix `Y` at the pair `(z₁, z₂)`, with `ū = 0` for equal signs
    let Resp : (Λ → ℝ) → Matrix Λ Λ ℂ → ℂ → ℂ → Prop := fun υ Y z₁ z₂ =>
      ∀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ, Test f₁ → Test f₂ →
        let f₁r : Λ → ℂ := fun x => sampleScaled r f₁ x.1
        (Mixed z₁ z₂ →
          let Δ : ℂ := if 0 < z₁.im then (z₁ - z₂) / (2 * Complex.I) else (z₂ - z₁) / (2 * Complex.I)
          ∀ ubar, IsDecayingSolution A ρJ ((r ^ 2 : ℝ) * Δ / vs) f₁ ubar →
            let υu : Λ → ℂ := fun x => (υ x : ℂ) * sampleScaled r ubar x.1
            ‖testPairing r f₂ Y f₁ - (ρJ : ℂ) * ∫ x, f₂ x * ubar x‖ ≤ C * J ^ (-c) ∧
            scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f₁r) - υu) +
              scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ f₁r) - υu) ≤ C * J ^ (-c)) ∧
        (Equal z₁ z₂ →
          ‖testPairing r f₂ Y f₁‖ ≤ C * J ^ (-c) ∧
          scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f₁r)) +
            scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ f₁r)) ≤ C * J ^ (-c))
  ∀ L : Finset (ℂ × ℂ), (L.card : ℝ) ≤ r ^ k → (∀ zz ∈ L, Mixed zz.1 zz.2 ∨ Equal zz.1 zz.2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (cr : Ω → Cond),
    IsBrownianFamily P ℱ W → Measurable[ℱ 0] cr → P.map cr = μ →
    P {ω | ¬ (
      let S := walkMatrix (cr ω) Λ
      let sJ : ℝ≥0 := (timeOf J).toNNReal
      let H1 := hermitianBM S W 1 ω
      let Hs := hermitianBM S W sJ ω
      let G1 : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z => (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
      (∃ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g) ∧
      ∀ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g →
        let υ := massRatio g vs
        (∀ z₁ z₂ : ℂ, Mixed z₁ z₂ ∨ Equal z₁ z₂ → Resp υ (twoRes (G1 z₁) (G1 z₂)) z₁ z₂) ∧
        (∃ gU : ℂ → Λ → ℂ, ∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S (timeOf J) z (gU z)) ∧
        ∀ gU : ℂ → Λ → ℂ, (∀ z : ℂ, 0 < z.im → IsUpperSolution Hs S (timeOf J) z (gU z)) →
          let Gs : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z =>
            if 0 < z.im then shiftedResolvent Hs S (timeOf J) z (gU z)
            else (shiftedResolvent Hs S (timeOf J) (conj z) (gU (conj z)))ᴴ
          ∀ zz ∈ L,
            let Xs := twoRes (Gs zz.1) (Gs zz.2)
            IsUnit (1 - (τ : ℂ) • (Xs * cplx S)) ∧
            Resp υ ((1 - (τ : ℂ) • (Xs * cplx S))⁻¹ * Xs) zz.1 zz.2)} ≤
      ENNReal.ofReal (CD * r ^ (-D))

end QD.PResponse
