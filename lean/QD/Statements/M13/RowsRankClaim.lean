module

public import QD.Defs.M2.Ito

/-!
# Claim `RowsRankClaim` (the rank-one estimate (18.5)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.RowsRankClaim

/-- **Claim `RowsRankClaim`**, §18.1.

"For a column `u` write `‖u‖_∞ = max_x ‖P_x u‖`. For two columns `u, u'` the rank-one estimate (6.18) at displacement zero,
with Cauchy–Schwarz and `‖S‖ ≤ 1`, gives `∑_ι |⟨u', V'_ι u⟩|² ≤ (C/M)(∑_x ‖P_x u‖⁴)^{1/2} ‖u'‖_∞ ‖u'‖. We can exchange `u, u'` on
the right, and the same bounds hold for the adjoint family."

Clause map (paper clause; Lean form; difference and reason):

* The hypothesis of (6.18) (Lemma 6.5, `QD.M2Bracket.Stmt`): the gap bound (6.17) `‖𝓘‖ + τ‖X⁺_s‖ ≤ C₀` with the
  invertibility defining `𝓘`, for a shifted resolvent `G` at time `s` on a cube with a field (C3); `C` depends only on `C₀`, as in
  Lemma 6.5. (In §18 the gap bound holds at the listed parameters on the event, §6.4.)
* `V'_ι = QD.modDirection S s G (direction S ι)` (displacement zero), every Brownian direction `ι` of the cube.
* "`‖u'‖_∞ = max_x ‖P_x u'‖`": read through every bound `K ≥ ‖P_x u'‖` for all `x` (equivalent; avoids a maximum).
* The two right sides ("exchange `u, u'` on the right") and the adjoint family `(V'_ι)^*`.

Not vacuous: the gap hypothesis holds at `s = 1` (`τ = 0`) for an invertible `G` with `‖𝓘‖ = 1` and `C₀ ≥ 1`.

Uses: Lemma 18.5 (the sum of squares for the insertion in the left resolvent, and its adjoint).

Words of the paper's proof: the second estimate of (6.18) for `Z' = u u'^*`, Cauchy–Schwarz over the sites and `‖S‖ ≤ 1`. -/
def Stmt : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 →
    let S := walkMatrix c Λ
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) →
    matOpNorm (traceSolve S s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ C₀ →
    let V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => modDirection S s G (direction S ι)
    let site : (Λ × Fin M → ℂ) → Λ → ℝ := fun u x => √(∑ a : Fin M, ‖u (x, a)‖ ^ 2)
    let nrm : (Λ × Fin M → ℂ) → ℝ := fun u => √(∑ p, ‖u p‖ ^ 2)
    ∀ u u' : Λ × Fin M → ℂ, ∀ K K' : ℝ, (∀ x, site u' x ≤ K) → (∀ x, site u x ≤ K') →
      ∀ V' ∈ ({V, fun ι => (V ι)ᴴ} : Set (CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        ∑ ι, ‖star u' ⬝ᵥ (V' ι *ᵥ u)‖ ^ 2 ≤ C / M * √(∑ x, site u x ^ 4) * K * nrm u' ∧
        ∑ ι, ‖star u' ⬝ᵥ (V' ι *ᵥ u)‖ ^ 2 ≤ C / M * √(∑ x, site u' x ^ 4) * K' * nrm u

end QD.RowsRankClaim
