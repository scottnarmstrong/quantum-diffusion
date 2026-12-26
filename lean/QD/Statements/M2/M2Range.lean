module

public import QD.Defs.M2.Localization

/-!
# Lemma 6.12 (Matrices of finite range): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M2Range

/-- **Lemma 6.12** ("range `n'`" §6.6).

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field, a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`.
* "Assume ((6.24))": `0 < r`, `0 < c₁`, `QD.IsEnergyFloor S ℰ r c₁`.
* "Let `Z` have range `n' ≥ r`" ("its blocks vanish at distances greater than `n'`", `ℓ^∞` distance): `QD.SiteHasRange n'
  Z`,
  `r ≤ n'` (a site matrix: the uses Lemma 14.13, Lemma 17.3, Proposition 17.1 apply it to site matrices).
* "and zero column sums": `𝟙ᵗ Z = 0` (`(fun _ => 1) ᵥ* Z = 0`, the second half of `QD.HasZeroSums`).
* "`‖ℰ^{-1/2} Z‖ ≤ C (n'/r) ‖Z‖`", with "the inverse square roots taken on `𝟙^⊥`" when the constants are in the kernel of `ℰ`:
  written in the dual form proved at the proof of Lemma 6.12, `|f^* Z g| ≤ C (n'/r) ‖Z‖ ‖ℰ^{1/2} f‖ ‖g‖` for all complex
  `f, g`, with
  `‖ℰ^{1/2} f‖ = (Re f^* ℰ f)^{1/2}` (convention for `relNorm`). For `Z` with `𝟙ᵗZ = 0` (range of `Z` in `𝟙^⊥ ⊇` the
  orthogonal complement of `ker ℰ`) the two are equal, and the dual form needs no pseudo-inverse (no junk inverse).
* "If also `Z = Zᵗ`, then `‖Z‖_ℰ ≤ C (n'/r)² ‖Z‖`" ((6.30)): `Zᵀ = Z` (transpose without conjugation, §5.5) →
  `QD.relNorm ℰ Z ≤ ENNReal.ofReal (C (n'/r)² ‖Z‖)` (finiteness included).
* "The constants depend only on `c₁` and `c_*`": `∃ C` after `c_*, c₁`; one `C` for both bounds.

Satisfiable and not vacuous: `Z = 0`; or `Z = 1 - S` (range one, symmetric, zero sums) with `ℰ = ℰ_{τ,0}`, `r = 1`.

Uses: Lemma 14.13, Lemma 17.3 ((6.30)), Proposition 17.1.

Words of the paper's proof: partition into boxes of side `≍ n'` with enlargements `Q⁺`; (6.25); for the symmetric case
split into box means and fluctuations, neighbouring means, and the identity `∑ a_{QQ'} f_Q g_{Q'} = -½ ∑ a_{QQ'}(f_Q -
f_{Q'})(g_Q - g_{Q'})`. -/
def Stmt : Prop :=
  ∀ cstar c₁ : ℝ, 0 < cstar → cstar ≤ 1 / 12 → 0 < c₁ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor (walkMatrix c Λ) ℰ r c₁ →
  ∀ (n' : ℝ) (Z : Matrix Λ Λ ℂ), r ≤ n' → SiteHasRange n' Z → (fun _ => (1 : ℂ)) ᵥ* Z = 0 →
    (∀ f g : Λ → ℂ, ‖star f ⬝ᵥ (Z *ᵥ g)‖ ≤
      C * (n' / r) * matOpNorm Z * √((star f ⬝ᵥ (ℰ *ᵥ f)).re) * √(∑ x, ‖g x‖ ^ 2)) ∧
    (Zᵀ = Z → relNorm ℰ Z ≤ ENNReal.ofReal (C * (n' / r) ^ 2 * matOpNorm Z))

end QD.M2Range
