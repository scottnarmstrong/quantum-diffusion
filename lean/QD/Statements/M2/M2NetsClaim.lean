module

public import QD.Defs.M2.Localization
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Claim `M2NetsClaim` (`ε`-nets of the complex unit sphere): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2NetsClaim

/-- **Claim `M2NetsClaim`**, §6.5.

Clause map (paper clause; Lean form; difference and reason). `E = ℂ^M` is `EuclideanSpace ℂ (Fin M)`; nets are
`QD.IsSphereNet M ε N`.

* (a) "for `0 < ε < 1`, an `ε`-net of the complex unit sphere of cardinality at most `(1 + 2/ε)^{2M}`": existence of `N` with
  `QD.IsSphereNet M ε N` and `N.card ≤ (1 + 2/ε)^{2M}`.
* (b) "By the triangle inequality the supremum of a seminorm is at most `(1-ε)^{-1}` times its maximum on the net": for every
  seminorm `p` on `E` (Mathlib `Seminorm ℂ E`), every `ε`-net `N`, and every unit `u`, `p u ≤ (1-ε)^{-1} max_{w ∈ N} p w`
  (the maximum as `N.sup'`, nonempty since a net of a nonempty sphere is nonempty; for `M = 0` the sphere is empty and the
  clause is vacuous: written with `⨆ w : N`, which is `0` on an empty net).
* (c) "For a matrix, testing `|u^*Zu'|` on two nets gives the factor `(1-2ε)^{-1}` when `ε < 1/2`": for `Z : M × M`,
  `|u^*Zu'| ≤ (1-2ε)^{-1} max_{w,w' ∈ N} |w^*Zw'|` for all unit `u, u'` (so `‖Z‖ ≤` the same).
* (d) "For a positive definite quadratic form known at the start, map the net by the inverse square root of its matrix": for a
  matrix `A` and any `R` with `R^*AR = Id` (for positive definite `A`, `R = A^{-1/2}`; every such `R` works, which avoids a
  separate inverse square root), the image `R N` controls the `A`-unit sphere:
  `p u ≤ (1-ε)^{-1} max_{w ∈ N} p(Rw)` for every seminorm `p` and every `u` with `u^*Au = 1`. ("known at the start" is the
  probabilistic context of the uses, not part of the deterministic claim.)
* (e) "One extends the fourth root of a sum of fourth powers of norms of linear images, and the square root of a sum of
  squares, since these are seminorms": for finitely many linear maps `Lᵢ : E → Fᵢ` into normed spaces, `u ↦ (∑ᵢ‖Lᵢu‖⁴)^{1/4}`
  and `u ↦ (∑ᵢ‖Lᵢu‖²)^{1/2}` are seminorms (there is a `Seminorm` with these values), so (b) and (d) apply to them.

Satisfiable and not vacuous: `QD.IsSphereNet 1 2 {single 0 1}` and every finite net in (a); all maxima are
over finite sets of actual values.

Uses: Proposition 9.2, Proposition 7.1, Proposition 10.3, Proposition 8.11 (estimates uniform in a unit vector at a site: union
bound over
the net, then (b)–(e)).

Words of the paper's justification: volume comparison of balls of radius `ε/2` about a maximal separated set; triangle
inequality. -/
def Stmt : Prop :=
  ∀ (M : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
    -- (a)
    (∃ N : Finset (EuclideanSpace ℂ (Fin M)), IsSphereNet M ε N ∧ (N.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * M)) ∧
    ∀ N : Finset (EuclideanSpace ℂ (Fin M)), IsSphereNet M ε N →
      -- (b)
      (∀ (p : Seminorm ℂ (EuclideanSpace ℂ (Fin M))) (u : EuclideanSpace ℂ (Fin M)), ‖u‖ = 1 →
        p u ≤ (1 - ε)⁻¹ * ⨆ w : N, p w) ∧
      -- (c)
      (ε < 1 / 2 → ∀ (Z : Matrix (Fin M) (Fin M) ℂ) (u u' : EuclideanSpace ℂ (Fin M)), ‖u‖ = 1 → ‖u'‖ = 1 →
        ‖star (u : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (u' : Fin M → ℂ))‖ ≤
          (1 - 2 * ε)⁻¹ * ⨆ w : N, ⨆ w' : N, ‖star (w.1 : Fin M → ℂ) ⬝ᵥ (Z *ᵥ (w'.1 : Fin M → ℂ))‖) ∧
      -- (d)
      (∀ (A R : Matrix (Fin M) (Fin M) ℂ), Rᴴ * A * R = 1 →
        ∀ (p : Seminorm ℂ (EuclideanSpace ℂ (Fin M))) (u : EuclideanSpace ℂ (Fin M)),
          (star (u : Fin M → ℂ) ⬝ᵥ (A *ᵥ (u : Fin M → ℂ))).re = 1 →
          p u ≤ (1 - ε)⁻¹ * ⨆ w : N, p (WithLp.toLp 2 (R *ᵥ (w.1 : Fin M → ℂ)))) ∧
      -- (e)
      ∀ (κ : Type) [Fintype κ] (F : κ → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
        (L : ∀ i, EuclideanSpace ℂ (Fin M) →ₗ[ℂ] F i),
        (∃ p : Seminorm ℂ (EuclideanSpace ℂ (Fin M)), ∀ u, p u = (∑ i, ‖L i u‖ ^ 4) ^ (1 / 4 : ℝ)) ∧
        ∃ p : Seminorm ℂ (EuclideanSpace ℂ (Fin M)), ∀ u, p u = √(∑ i, ‖L i u‖ ^ 2)

end QD.M2NetsClaim
