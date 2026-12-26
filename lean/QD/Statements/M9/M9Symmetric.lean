module

public import QD.Defs.M9.Tests
public import QD.Defs.M9.Replacement
public import QD.Defs.M1.Transforms

/-!
# Lemma 14.14 (relative bound from local bounds): the exact statement

Source: (setting and
statement), §14.10 (proof).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M9Symmetric

/-- **Lemma 14.14**.

Clause map (paper clause; Lean form; difference and reason):

* Setting (§14.10): "`τ = J^{-2}`, `n ≥ J^{10}`": the cube `Λ = cube a₀ n` with `J^{10} ≤ n`, `τ = tauOf J`; the field
  `c` with (C3) and `S = walkMatrix c Λ` (standing). "`𝒰` is the minimum in (5.46) with `Ψ = 𝒫`":
  `𝒰 = QD.generalMinForm S τ 𝒫`; "a real symmetric `𝒫` of range at most `CJ` with `Id/2 ⪯ 𝒫 ⪯ 2Id`": `𝒫 : Matrix Λ Λ ℝ`,
  `𝒫ᵀ = 𝒫`, `𝒫_{xy} = 0` when `|x - y|_∞ > C_rg J`, `𝒫 - Id/2` and `2Id - 𝒫` positive semidefinite. "an auxiliary product
  partition into boxes `Q` of sides in `[J, 2J + 2]`": side partitions with `QD.IsAuxSidePartitions J a₀ n`; "`Q + k`":
  `QD.IsBoxOffset`.
* "`Y` real symmetric with both sums zero": `Yᵀ = Y`, `Y𝟙 = 0` (then `Yᵗ𝟙 = 0`).
* "`‖Y_{Q,Q+k}‖ ≤ C(1 + |k|)^{-200}`": for all boxes `Q = ∏ Iᵢ`, `Q + k = ∏ I'ᵢ` of the partition, the operator norm of the block
  (`QD.rectRestrict`, padded by zeros) is at most `C_dec (1 + |k|_∞)^{-200}`. Reading: `|k|` is the maximum norm (equivalent norms
  change only `C_dec`).
* "for every real `f` supported in a box of radius `J^{1.05}`, `|fᵗYf| ≤ e fᵗ𝒰f`, `0 ≤ e ≤ 1`": `QD.IsSupportedInBox (J^{1.05})`.
* Constants: `∀ C_rg C_dec`, then the lemma's `∃ C` and `∃ J₀ ∀ J ≥ J₀` (implicit: `J` is a large length, `(log J)^{-0.47}`
  needs `J > 1`; the proof uses `J` large against fixed powers). `C` depends on `c_*, C_rg, C_dec` only.
* "Then `‖Y‖_𝒰 ≤ e + C(log J)^{-0.47}`": `relNorm 𝒰 Y ≤ e + C (log J)^{-0.47}` (`Numbers.gluingIncrementExp = 0.47`).

Not vacuous: `Y = 0`, `𝒫 = Id` satisfy every hypothesis.

Uses: Lemma 14.22 (Step 2, with `Y = (𝒞⁰ + (𝒞⁰)ᵗ)/2 - 𝒰`, `𝒫` the cell estimate matrix, `e = (14.37)'s bound).
Words of the proof: residuals `r_Q`, local tests, Lemma 14.15, alternating slopes, (5.46), Neumann Laplacian bands
`bandLow/Mid/High`, (6.25), block decay summed over offsets. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Crg Cdec : ℝ,
  ∃ C J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J →
  ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), J ^ (10 : ℝ) ≤ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    let Λ := cube a₀ n
    let S := walkMatrix c Λ
    let τ := tauOf J
  ∀ Pm : Matrix Λ Λ ℝ, Pmᵀ = Pm → (∀ x y : Λ, Crg * J < supDist x.1 y.1 → Pm x y = 0) →
    (Pm - (1 / 2 : ℝ) • 1).PosSemidef → ((2 : ℝ) • 1 - Pm).PosSemidef →
  ∀ P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n)), IsAuxSidePartitions J a₀ n P →
  ∀ (Y : Matrix Λ Λ ℝ) (e : ℝ), Yᵀ = Y → Y *ᵥ (fun _ => 1) = 0 →
    (∀ (I I' : Fin 3 → Finset ℤ) (k : Fin 3 → ℤ), IsBoxOffset P I I' k →
      matOpNorm (rectRestrict (productBox I) (productBox I') Y) ≤
        Cdec * (1 + ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ)) ^ (-200 : ℝ)) →
    0 ≤ e → e ≤ 1 →
    (∀ f : Λ → ℝ, IsSupportedInBox (J ^ (1.05 : ℝ)) f →
      |f ⬝ᵥ (Y *ᵥ f)| ≤
        e * ((fun x => (f x : ℂ)) ⬝ᵥ (generalMinForm S τ (cplx Pm) *ᵥ fun x => (f x : ℂ))).re) →
    relNorm (generalMinForm S τ (cplx Pm)) (cplx Y) ≤
      ENNReal.ofReal (e + C * Real.log J ^ (-Numbers.gluingIncrementExp))

end QD.M9Symmetric
