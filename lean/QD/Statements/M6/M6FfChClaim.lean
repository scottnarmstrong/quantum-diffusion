module

public import QD.Defs.M6.Profiles

/-!
# Text claim `M6FfChClaim` (`f*f ≤ Ch`, `p*p ≤ Ch²` with `C` independent of the order): the exact statement

Source: proof of Lemma 10.4.
-/

@[expose] public section

namespace QD.M6FfChClaim

/-- **Text claim `M6FfChClaim`**, proof of Lemma 10.4 (inside the proof of Lemma 10.4).

Setting as in `QD.M6Profiles.Stmt`: `f = QD.M6.sqProfile C_pr q h`, `p = QD.profile C_pr q h`, `C_pr ≥ 1`, `h ≥ 1/√2`, sums over an
arbitrary finite set `Λ ⊆ ℤ³`.

Clause map (paper clause; Lean form; difference and reason):

* "Summing with `q = 40` gives (10.5), and Cauchy–Schwarz gives `f*f ≤ Ch` and `p*p ≤ Ch²`": the constant `C` is independent of the
  order (the use at the proof of Lemma 10.10, "`f*f ≤ Ch` from the proof of Lemma 10.4", needs it for the choice of `C_op` after `q`), so
  the
  statement is for every `q ≥ 40` with `C` chosen before `q` (the profile decreases in `q`, `M6MonotoneClaim`).

Satisfiable and not vacuous: `Λ = {x}`.

Uses: Lemma 10.4 (proof), Lemma 10.10 (Step 3: `v₁, v₂` on the near interval).

Words of the paper: (10.5) at `q = 40` and Cauchy–Schwarz (`∑_u f(x,u)f(u,y) ≤ (∑_u f(x,u)²)^{1/2}(∑_u f(u,y)²)^{1/2}`). -/
def Stmt : Prop :=
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 40 ≤ q → ∀ (Λ : Finset (Fin 3 → ℤ)) (h : ℝ), 1 / √2 ≤ h →
    ∀ x y : Fin 3 → ℤ,
      ∑ u ∈ Λ, M6.sqProfile Cpr q h x u * M6.sqProfile Cpr q h u y ≤ C * h ∧
      ∑ u ∈ Λ, profile Cpr q h x u * profile Cpr q h u y ≤ C * h ^ 2

end QD.M6FfChClaim
