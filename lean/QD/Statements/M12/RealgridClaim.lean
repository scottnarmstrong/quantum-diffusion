module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Cube
public import QD.Defs.Setting.Inputs

/-!
# Claim `RealgridClaim` (proof of Lemma 17.3, the real form with grid averages (17.9)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.RealgridClaim

/-- **Claim `RealgridClaim`**, proof of Lemma 17.3 ("The real transfer matrix `ℱ` is defined on the event of (G3).
Let `𝒞_0 := T_0ᵗℱT_0`, and let `𝒰` be the reference matrix in (G3) … By (G3), Step 1 and Lemma 5.13, (17.9)
`‖𝒞_0 - 𝒲‖_τ ≤ C(𝖺_j + 𝖾_j)`"), with `T_0 = Id + diag(υ - 𝟙)𝒬_p` (`𝒬_p` the cell average of the grid) and `𝒲 = ℰ_τ`
(§17.1).

Clause map (paper clause; Lean form; difference and reason):

* Parameters and the event: as in `QD.M11Form` (**reading** for DET lemmas on `Good`: the Theorem 3.3 prefix through L1 item 15,
  `∃ C M₀` after them, `𝖺_j, 𝖾_j` replaced by any `a ≤ M^{-0.45}`, `e ≤ M^{-0.41}`; the bound is stated with these
  `a, e`). The datum is any datum at level `j` (the claim uses only the real clauses of `Good`; in the proof of Lemma 17.3
  the list is `{z_1, z̄_2}`).
* `ℱ = QD.transfer S τ X⁺` at the positive branch (`X⁺ = 𝒳(G, Gᴴ)`), "defined on the event of (G3)": the matrix `Id + τX⁺(Id - S)`
  is invertible (added, so that `ℱ` is the true transfer); `T_0 = QD.slidingTransform (cellAverage 𝒢) υ`, `𝒞_0 = QD.comparisonC
  T_0 ℱ`; `‖·‖_τ = QD.relNorm (energyForm S τ 0)`, `𝒲 = energyForm S τ 0`.

Satisfiable: as for `QD.M11Form`.

Uses: Proposition 17.1 (Step 3 of Lemma 17.3 and the comparison of the forms).

Words of the paper's justification: (G3); Step 1 (`‖T_0 - Id‖ ≤ C𝖺_j`); Lemma 5.13; (5.45). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L0 (Theorem 3.3 prefix)
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let q₀ := p.q₀
  let B := p.B
  let γ₃ := p.γ₃
  -- L1 item 15 (Theorem 3.3 prefix)
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∃ (C : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (j n : ℕ) (Λ : Finset Site) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 Z →
  ∀ a e : ℝ, 0 ≤ a → a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e → e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 Z a e H' →
    let J := lengthJ M B j
    let S := walkMatrix cf Λ
    let τ := tauOf J
    ∀ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g →
      let G := shiftedResolvent H' S (timeOf J) (E : ℂ) g
      let Xp := twoRes G Gᴴ
      let T₀ := slidingTransform (cellAverage 𝒢) (massRatio g (vStarReal E))
      IsUnit (1 + (τ : ℂ) • (Xp * (1 - cplx S))) ∧
      relNorm (energyForm S τ 0) (comparisonC T₀ (transfer S τ Xp) - energyForm S τ 0) ≤ ENNReal.ofReal (C * (a + e))

end QD.RealgridClaim
