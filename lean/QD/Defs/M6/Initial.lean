module

public import QD.Defs.M6.Profiles

/-!
# The initial estimate at length `J` (Definition 10.2, §10)

"The continuation estimate of Section 11 starts from the following data at a length `J ≥ 2`. Let `0 < ν₀ ≤ 10^{-16}`,
`R ≔ J^{ν₀}`, `n ≥ J^{90}` and `max(M, log(n+M)) ≤ R`. Prescribe one upper parameter with `η = 0` or `n^{-2} ≤ η ≤ J^{-10}`. In the
latter case we also allow a second upper parameter `z'` with the same imaginary part and `|(z - z̄')/(2i)| ≤ J^{0.005}η`. We include
the adjoints and all pairs, including repetitions. At time `s_J` we allow a given Hermitian input of range one in place of
`H^Λ_{s_J}` … Fix a grid with cell sides at most `CJ`, an order `q₀ ≥ 4` and the threshold `C_emp` …"

* `M6.IsInitialSetup ν₀ J n M`: the conditions on `J, ν₀, n, M` (§10.1).
* `M6.IsAdmissibleSecondParam J z z'`: the condition on a second upper parameter.
* `M6.IsInitialParams J n U`: the list `U` of upper parameters at a positive height.
* `M6.InitialEstimateUpper … μ 𝒢 U H'` and `M6.InitialEstimateReal … μ 𝒢 E H'`: Definition 10.2 at a
  positive height (parameters `U`) and at `η = 0` (the energy `E`, positive branch).

Readings (each in the docstrings):
* "pairs" of parameters: the parameters are the upper ones `z ∈ U` and their adjoints `z̄`; a pair of opposite signs is
  `(z₁, z̄₂)` with `z₁, z₂ ∈ U` (the pairs with the lower parameter first are their adjoints, with the same distance), a pair of
  equal signs is `(z₁, z₂)` with `z₁, z₂ ∈ U` (the lower–lower pairs are their conjugates, with the same distance). The distance is
  (5.28): for opposite signs `QD.distFromWalk` (the reference `(v_* 𝟙, K_s)`), for equal signs
  `QD.distSame τ η X_s K_s = (τ + η)‖X_s - K_s‖`.
* at `η = 0` the conjugate pair `(E+i0, E-i0)` uses the relative error (5.36) (`QD.relError`, with the transform of
  (3.1) on the grid) and the largest root mean square of `g - msc(E+i0)` over the cells of the grid; the repeated pair
  `(E+i0, E+i0)` uses the equal-sign distance with `η = 0`. The relative error is finite "when the transfer is defined"
  (§5.6): the definition asserts `1 + τX⁺(1 - S)` invertible, as `QD.RegularClauses` (G3) does.
* the solutions are not chosen: the definition says that there are an upper solution at each `z ∈ U` (resp. the positive branch at
  `E`) for which the bounds hold; they are unique (Proposition 5.1), as in `QD.Good`.
* "cell sides at most `CJ`" for the grid and `q₀ ≥ 4` are conditions on the data, asserted by statements.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.M6

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conditions on the length `J`, the exponent `ν₀`, the side `n` and the number of orbitals `M` under which the initial
estimate at length `J` is formulated (§10.1): `J ≥ 2`, `0 < ν₀ ≤ 10^{-16}`, `n ≥ J^{90}` and `max(M, log(n+M)) ≤ R = J^{ν₀}`. -/
def IsInitialSetup (ν₀ J : ℝ) (n M : ℕ) : Prop :=
  2 ≤ J ∧ 0 < ν₀ ∧ ν₀ ≤ 10 ^ (-16 : ℝ) ∧ J ^ (90 : ℝ) ≤ n ∧ max (M : ℝ) (Real.log (n + M)) ≤ J ^ ν₀

/-- The admissibility of a second upper parameter (§10.1): "a second upper parameter `z'` with the same imaginary part and
`|(z - z̄')/(2i)| ≤ J^{0.005} η`", where `η = Im z > 0`. Note `(z - z̄')/(2i) = η - i(Re z - Re z')/2` for `Im z' = η`. For `z' = z`
the inequality reads `η ≤ J^{0.005} η`, true for `J ≥ 1`. -/
def IsAdmissibleSecondParam (J : ℝ) (z z' : ℂ) : Prop :=
  z'.im = z.im ∧ ‖(z - conj z') / (2 * Complex.I)‖ ≤ J ^ (0.005 : ℝ) * z.im

/-- The upper parameters `U` at a positive height (§10.1): one or two parameters with a common imaginary part `η`,
`n^{-2} ≤ η ≤ J^{-10}`, and every two `z, z' ∈ U` satisfy `M6.IsAdmissibleSecondParam J z z'` (for `z = z'` this is `η ≤ J^{0.005}η`, true for
`J ≥ 1`). The case `η = 0` (one real energy) is `M6.InitialEstimateReal`. -/
def IsInitialParams (J : ℝ) (n : ℕ) (U : List ℂ) : Prop :=
  (U.length = 1 ∨ U.length = 2) ∧
    ∃ η : ℝ, (n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ J ^ (-10 : ℝ) ∧ (∀ z ∈ U, z.im = η) ∧
      ∀ z ∈ U, ∀ z' ∈ U, IsAdmissibleSecondParam J z z'

/-- **Definition 10.2** at a positive height: the initial estimate at length `J` with error `μ`, at the
upper parameters `U`, for the Hermitian input `H'` of range one at the time `s_J = 1 - J^{-2}` (`τ = J^{-2}`), on the grid `𝒢`,
with the walk `S`, the profile of order `q₀` (constant `C_pr`) and the threshold `C_emp`. There are the upper solutions `gU z`
(`z ∈ U`) of (2.2) with `H'` at `s_J` such that, with `G(z) = G_{s_J}(z)`, `R = J^{ν₀}`:
(i) the crude bounds with constant `R` hold at each `z ∈ U`;
(ii) on every box `Q ⊆ Λ` with sides at least `J` the excesses are at most `μ`, at each `z ∈ U`;
(iii) for `z₁, z₂ ∈ U` the distance to the reference of the pair `(z₁, z̄₂)`, `𝖽(z₁, z̄₂)`, and of the pair `(z₁, z₂)`,
`(τ + η)‖X_{s_J}(z₁, z₂) - K_{s_J}(z₁, z₂)‖`, are at most `μ`; for each `z ∈ U` the three displacement errors are at most `1/4`.
The paper takes `0 < μ ≤ 1` and the conditions `M6.IsInitialSetup`, `M6.IsInitialParams`; statements assert them. -/
def InitialEstimateUpper (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ J μ : ℝ) (𝒢 : Finpartition Λ) (U : List ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H'.IsHermitian ∧ IsRangeOne H' ∧
    ∃ gU : ℂ → Λ → ℂ, (∀ z ∈ U, IsUpperSolution H' S (timeOf J) z (gU z)) ∧
      -- (i)
      (∀ z ∈ U, CrudeBoundsCore Cpr q₀ J (J ^ ν₀) H' (shiftedResolvent H' S (timeOf J) z (gU z))) ∧
      -- (ii)
      (∀ z ∈ U, ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
        ExcessesAtMost Cemp μ Q (shiftedResolvent H' S (timeOf J) z (gU z)) (gU z)) ∧
      -- (iii)
      (∀ z₁ ∈ U, ∀ z₂ ∈ U,
        distFromWalk S (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gU z₁)
            (fun x => conj (gU z₂ x))
            (twoRes (shiftedResolvent H' S (timeOf J) z₁ (gU z₁)) (shiftedResolvent H' S (timeOf J) z₂ (gU z₂))ᴴ) ≤
          ENNReal.ofReal μ ∧
        distSame (tauOf J) z₁.im
            (twoRes (shiftedResolvent H' S (timeOf J) z₁ (gU z₁)) (shiftedResolvent H' S (timeOf J) z₂ (gU z₂)))
            (walkKernel S (timeOf J) (scStieltjes z₁) (scStieltjes z₂)) ≤ μ) ∧
      ∀ z ∈ U, ∀ i, displacementError (tauOf J) z.im i
          (twoRes (shiftedResolvent H' S (timeOf J) z (gU z)) (shiftedResolvent H' S (timeOf J) z (gU z))ᴴ)
          (walkKernel S (timeOf J) (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 4

/-- **Definition 10.2** at `η = 0`: the initial estimate at length `J` with error `μ` at the real energy `E`
(upper parameter `E + i0`), for the Hermitian input `H'` of range one at `s_J`, on the grid `𝒢`. There is the positive branch `g`
at `E` such that, with `G = G_{s_J}(E + i0)`, `X⁺ = 𝒳(G, G^*)`, `X⁺⁺ = 𝒳(G, G)`, `m = msc(E + i0)`, `R = J^{ν₀}`:
(i) the crude bounds with constant `R` hold;
(ii) on every box `Q ⊆ Λ` with sides at least `J` the excesses are at most `μ`;
(iii) the repeated pair: `τ‖X⁺⁺ - K⁺⁺‖ ≤ μ`; the conjugate pair: the transfer is defined, the relative error (5.36) on `𝒢` is
at most `μ`, and the root mean square of `g - m` on every cell of `𝒢` is at most `μ`; the three displacement errors are at most
`1/4`. -/
def InitialEstimateReal (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ J μ : ℝ) (𝒢 : Finpartition Λ) (E : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H'.IsHermitian ∧ IsRangeOne H' ∧
    ∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g ∧
      -- (i)
      CrudeBoundsCore Cpr q₀ J (J ^ ν₀) H' (shiftedResolvent H' S (timeOf J) (E : ℂ) g) ∧
      -- (ii)
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q → ExcessesAtMost Cemp μ Q (shiftedResolvent H' S (timeOf J) (E : ℂ) g) g) ∧
      -- (iii)
      distSame (tauOf J) 0
          (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g) (shiftedResolvent H' S (timeOf J) (E : ℂ) g))
          (walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ μ ∧
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) •
        (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g) (shiftedResolvent H' S (timeOf J) (E : ℂ) g)ᴴ *
          (1 - cplx S))) ∧
      relError S (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g) (shiftedResolvent H' S (timeOf J) (E : ℂ) g)ᴴ) ≤
        ENNReal.ofReal μ ∧
      (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ) ∧
      ∀ i, displacementError (tauOf J) 0 i
          (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g) (shiftedResolvent H' S (timeOf J) (E : ℂ) g)ᴴ)
          (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 4

end QD.M6
