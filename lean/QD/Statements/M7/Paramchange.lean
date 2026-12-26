module

public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito

/-!
# Proposition 12.1 (Change of the spectral parameter): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Paramchange

/-- **Proposition 12.1** (setting §12.1; proof Proposition 12.1).

Clause map (paper clause; Lean form; difference and reason):

* Setting: "`h_* ≥ J`, `τ = h_*^{-2}`, `s = 1 - τ`": `τ = tauOf h`, `s = timeOf h`. `J` plays no other role, so the
  statement is for every `h ≥ h₀`. "a fixed Hermitian input on the cube `Λ` and the same `S`; the field subject to (C3)": `H`
  Hermitian, `IsCubeOfSide Λ n`, `0 < c_* ≤ 1/12`, `c ≥ c_*` on bonds, degree `≤ 1/2`, `S = walkMatrix c Λ`. `[Nonempty Λ]`
  (needed by `normInfInf`; a cube of side `n ≥ 1` is nonempty, the empty cube is trivial). `0 < M` (the paper's `M ≥ 1`; at
  `M = 0` every trace field is `0` and no positive branch exists at a real energy).
* Constants: `∀ C > 0, ∃ h₀, ∀ h ≥ h₀`, before `c_*` and the data. The proof uses only
  `S ≥ 0` entrywise with unit row and column sums, so `h₀` does not depend on `c_*` or `I`; no bulk condition on the real parts is
  used (stronger than "dependence on `I, c_*`", §12.1).
* "For each old parameter, upper or a real energy `E`, assume a solution on the branch of Proposition 5.1": two old parameters
  `z₁, z₂` (equal allowed; one parameter is the case `z₂ = z₁`), with `Im zᵢ ≥ 0` and `QD.M4.IsStabilityBranch H S s zᵢ gᵢ`.
* "all blocks of `G`, the inverses of `Im G_{xx}` and the inverse of `Id - τX⁺⁺S` have norm at most `h_*^{0.001}`, the last on
  `ℓ^∞`, with strict inequalities at `E`": `‖G_{xy}‖ ≤ h^{0.001}`, `‖(Im G_{xx})⁻¹‖ ≤ h^{0.001}`, `IsUnit (1 - τX⁺⁺S)` and
  `‖(1 - τX⁺⁺S)⁻¹‖_{∞→∞} ≤ h^{0.001}` (`QD.traceSolve`, `QD.normInfInf`), with `<` when `Im z = 0`. `IsUnit` is added because
  the paper's bound presupposes the inverse (Lean's junk inverse `0` would satisfy the bound). `Im G_{xx}` is positive definite on
  the branch (Ward identity), so its literal inverse is the paper's.
* "Move one or both parameters by at most `Ch_*^{-10}`, keeping all old and new imaginary parts in `[0, Ch_*^{-10}]`": new
  `zᵢ'` with `‖zᵢ' - zᵢ‖ ≤ C h^{-10}` (`zᵢ' = zᵢ` allowed), `0 ≤ Im zᵢ, Im zᵢ' ≤ C h^{-10}`.
* "the new solutions are on the positive branch": for each `i` there is `gᵢ'` with `IsStabilityBranch H S s zᵢ' gᵢ'` (upper
  solution if `Im zᵢ' > 0`, positive branch, including `IsUnit (1 - τX⁺⁺S)`, if `Im zᵢ' = 0`).
* (12.1), first line, "`‖g'-g‖_∞ + max_{x,y}‖G'_{xy}-G_{xy}‖ ≤ h^{-7}`, `‖G'-G‖ ≤ h^{-5}`": for every such `gᵢ'`
  (the branch is unique by Proposition 5.1; the bounds are stated for every branch solution, which is what users need when the new
  solution is given), `‖gᵢ' x - gᵢ x‖ + ‖(Gᵢ' - Gᵢ)_{x'y}‖ ≤ h^{-7}` for all `x, x', y` (equivalent to the sum of the two maxima)
  and `matOpNorm (Gᵢ' - Gᵢ) ≤ h^{-5}`.
* Second line, "for either choice of signs, `‖X'-X‖ + ‖X'-X‖_{∞→∞} + ‖X'-X‖_{1→1} ≤ h^{-5}`": for signs `σ₁, σ₂ : Bool`,
  `X = twoRes (G₁^{σ₁}) (G₂^{σ₂})` with `G^{true} = G`, `G^{false} = Gᴴ` (the resolvent at the lower parameter `z̄` is `G(z)ᴴ`),
  and `X'` likewise from the new solutions.

Uses: Corollary 12.2, Lemma 15.4, Lemma 16.7,
Lemma 17.3/Lemma 17.5 (proof of Lemma 17.3), Lemma 18.3 (proof of Proposition 18.2), Lemma 19.9,
Lemma 14.19, Lemma 14.3, Lemma 14.23 (proof of Lemma 14.3, proof of Lemma 14.19): all apply it with `h_* = J` or `h_* = τ^{-1/2}`,
from a real
`E` to `E + iη` or back, and use the block, trace and `X` bounds as stated, identifying the new solution by Proposition 5.1.

Not vacuous: `z₁' = z₁`, `z₂' = z₂` with `gᵢ' = gᵢ` satisfies everything once an old solution with the bounds exists (e.g. a
block-diagonal input at a real energy in the bulk with large `h`).

Words of the paper's proof: Ward identity `Im G = G^* diag(Im z + τS Im g) G`; frozen inverse Jacobian; the contraction
(12.2); (12.3); (12.4) (`M7bTraceEndsClaim`); Schur's test; fixed point; identification by
Proposition 5.1; limit from `E + iε` at a real old parameter. -/
def Stmt : Prop :=
  ∀ C : ℝ, 0 < C →
  ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 0 < M → ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
    let S := walkMatrix c Λ
    let τ := tauOf h
    let s := timeOf h
    let Gof : ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z g => shiftedResolvent H S s z g
    let sgn : Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun σ G => if σ then G else Gᴴ
    -- the hypotheses on an old parameter, strict at a real energy
    let Old : ℂ → (Λ → ℂ) → Prop := fun z g =>
      IsUnit (1 - (τ : ℂ) • (twoRes (Gof z g) (Gof z g) * cplx S)) ∧
      (z.im = 0 →
        (∀ x y, matOpNorm (block (Gof z g) x y) < h ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block (Gof z g) x x))⁻¹ < h ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve S s (Gof z g)) < h ^ (0.001 : ℝ)) ∧
      (0 < z.im →
        (∀ x y, matOpNorm (block (Gof z g) x y) ≤ h ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block (Gof z g) x x))⁻¹ ≤ h ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve S s (Gof z g)) ≤ h ^ (0.001 : ℝ))
    ∀ (z₁ z₂ z₁' z₂' : ℂ) (g₁ g₂ : Λ → ℂ),
      0 ≤ z₁.im → z₁.im ≤ C * h ^ (-10 : ℝ) → 0 ≤ z₂.im → z₂.im ≤ C * h ^ (-10 : ℝ) →
      0 ≤ z₁'.im → z₁'.im ≤ C * h ^ (-10 : ℝ) → 0 ≤ z₂'.im → z₂'.im ≤ C * h ^ (-10 : ℝ) →
      ‖z₁' - z₁‖ ≤ C * h ^ (-10 : ℝ) → ‖z₂' - z₂‖ ≤ C * h ^ (-10 : ℝ) →
      M4.IsStabilityBranch H S s z₁ g₁ → M4.IsStabilityBranch H S s z₂ g₂ →
      Old z₁ g₁ → Old z₂ g₂ →
      -- the new solutions exist on the branch
      (∃ g₁' : Λ → ℂ, M4.IsStabilityBranch H S s z₁' g₁') ∧
      (∃ g₂' : Λ → ℂ, M4.IsStabilityBranch H S s z₂' g₂') ∧
      ∀ g₁' g₂' : Λ → ℂ, M4.IsStabilityBranch H S s z₁' g₁' → M4.IsStabilityBranch H S s z₂' g₂' →
        -- first line of (12.1), for each parameter
        (∀ x x' y, ‖g₁' x - g₁ x‖ + matOpNorm (block (Gof z₁' g₁' - Gof z₁ g₁) x' y) ≤ h ^ (-7 : ℝ)) ∧
        (∀ x x' y, ‖g₂' x - g₂ x‖ + matOpNorm (block (Gof z₂' g₂' - Gof z₂ g₂) x' y) ≤ h ^ (-7 : ℝ)) ∧
        matOpNorm (Gof z₁' g₁' - Gof z₁ g₁) ≤ h ^ (-5 : ℝ) ∧
        matOpNorm (Gof z₂' g₂' - Gof z₂ g₂) ≤ h ^ (-5 : ℝ) ∧
        -- second line, for either choice of signs
        ∀ σ₁ σ₂ : Bool,
          let X := twoRes (sgn σ₁ (Gof z₁ g₁)) (sgn σ₂ (Gof z₂ g₂))
          let X' := twoRes (sgn σ₁ (Gof z₁' g₁')) (sgn σ₂ (Gof z₂' g₂'))
          matOpNorm (X' - X) + normInfInf (X' - X) + normOneOne (X' - X) ≤ h ^ (-5 : ℝ)

end QD.Paramchange
