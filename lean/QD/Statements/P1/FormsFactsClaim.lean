module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M1.Walk

/-!
# Text claim `FormsFactsClaim` (the forms at a conjugate pair or a real energy): the exact statement

Source: §3.1.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.FormsFactsClaim

/-- **Text claim `FormsFactsClaim`**, §3.1: "At a real energy `E`, with `z_1 = E+i0` and
`z_2 = E-i0`, these matrices are real, and we write `T⁰, 𝓕⁰, 𝒞⁰, 𝒰⁰`. Then `𝒰⁰` is the minimum in (2.7). … The matrix `𝒰`
is used for `s < 1`, when `z_2 = z̄_1` or at a real energy; then `v > 0`, so `T` is invertible and `1 - S + τ𝒫` is positive
definite."

Setting (as in the §5 statements): `0 < c_* ≤ 1/12`, a box `Λ`, a (C3) field `c`, `S = walkMatrix c Λ`, `M ≥ 1`, a
Hermitian input `H'`, a partition `𝒢` of `Λ` into cells with averaging matrix `𝒬 = cellAverage 𝒢` (the paper's grid of level
`j` is a special case; the claim holds for every partition), a time `0 ≤ s < 1` (`τ = 1 - s > 0`).

Clause map (paper clause; Lean form; difference and reason):
* "when `z_2 = z̄_1`" (an upper parameter `z` and its adjoint "For `Im z < 0` we use the adjoint at `z̄`"): `g` the upper
  solution at `z` (`IsUpperSolution H' S s z g`), the pair data `z₂ = conj z`, `m₂ = conj (msc z)`, `g₂ = conj g`; then
  `T = pairT 𝒬 s z (conj z) (msc z) (conj (msc z)) g (conj ∘ g)` (3.1), and `v = Im g`.
* "or at a real energy": `|E| < 2`, `g` the positive branch (`IsPositiveBranch H' S s E g`, which presupposes its existence, as the
  paper does: "where it exists", §2.3) and `T⁰ = realT 𝒬 s E g`, `𝒰⁰ = realU S 𝒬 s E g`.
* "then `v > 0`": `∀ x, 0 < (g x).im` in both cases.
* "so `T` is invertible": `IsUnit T`.
* "and `1 - S + τ𝒫` is positive definite" (`𝒫 = TᵗT = formP T`): `(1 - cplx S + τ • formP T).PosDef` (complex, Hermitian; `T` has
  real entries in both cases).
* "At a real energy … these matrices are real, and we write `T⁰, 𝓕⁰, 𝒞⁰, 𝒰⁰`" (§2.2, **):
  `T⁰ = cplx (T⁰.map re)`, and the entries of `𝒰⁰ = realU …`, of `𝓕⁰ = transfer S τ (twoRes G Gᴴ)` and of
  `𝒞⁰ = realC … G` have zero imaginary part. `𝓕⁰, 𝒞⁰` are stated for every matrix `G` in place of `G_s(E+i0)` (the entries of
  `twoRes G Gᴴ` are `M⁻¹ ∑ |G_{(x,a)(y,b)}|² ≥ 0` for any `G`; where `1 + τX⁺(1-S)` is singular the inverse is Mathlib's `0`, still
  real), which is stronger and true.
* "Then `𝒰⁰` is the minimum in (2.7)" (§2.3: `fᵗ𝒰f = min_w {‖T(f - w)‖² + τ⁻¹wᵗ(1 - S)w}` for real `f`): for every real
  `f` there is a minimizer `w` of `QD.generalMinObjective S τ (T⁰_ℝᵗ T⁰_ℝ) f` (`T⁰_ℝ` the real matrix of `T⁰`) whose value is
  `fᵗ𝒰⁰f`. (The same identity for every real invertible `T` is part of Lemma 5.11, `QD.M1Variational.Stmt`, with
  `refU = formU`; here it is stated for `T⁰` as the paper does.)

Uses: Definition 3.1 (statement level: (G1), (G3), (G4) read `𝒰⁰` and `𝒞⁰`, which need `T⁰` invertible), and
Lemma 5.11.

Not vacuous: `H' = 0`, `s = 0`, `z = i`, `E = 0` (`QD.ShiftedZeroClaim.Stmt` gives the branch `msc 𝟙`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ 𝒢 : Finpartition Λ,
  ∀ s : ℝ, 0 ≤ s → s < 1 →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let τ : ℝ := 1 - s
    -- an upper parameter and its adjoint
    (∀ z : ℂ, ∀ g : Λ → ℂ, IsUpperSolution H' S s z g →
      let T := pairT 𝒬 s z (conj z) (scStieltjes z) (conj (scStieltjes z)) g (fun x => conj (g x))
      (∀ x, 0 < (g x).im) ∧ IsUnit T ∧ (1 - cplx S + (τ : ℂ) • formP T).PosDef) ∧
    -- a real energy, on the positive branch
    ∀ E : ℝ, -2 < E → E < 2 → ∀ g : Λ → ℂ, IsPositiveBranch H' S s E g →
      let T := realT 𝒬 s E g
      let TR : Matrix Λ Λ ℝ := T.map Complex.re
      -- "these matrices are real"
      T = cplx TR ∧ (∀ x y, (realU S 𝒬 s E g x y).im = 0) ∧
      (∀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∀ x y,
        (transfer S τ (twoRes G Gᴴ) x y).im = 0 ∧ (realC S 𝒬 s E g G x y).im = 0) ∧
      (∀ x, 0 < (g x).im) ∧ IsUnit T ∧ (1 - cplx S + (τ : ℂ) • formP T).PosDef ∧
      ∀ f : Λ → ℝ, ∃ w : Λ → ℝ, IsGeneralMinimizer S τ (TRᵀ * TR) f w ∧
        (fun x => (f x : ℂ)) ⬝ᵥ (realU S 𝒬 s E g *ᵥ fun x => (f x : ℂ)) =
          ((generalMinObjective S τ (TRᵀ * TR) f w : ℝ) : ℂ)

end QD.FormsFactsClaim
