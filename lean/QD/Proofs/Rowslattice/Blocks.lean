module

public import QD.Proofs.Rowslattice.GoodSet
public import QD.Defs.M13.Multiplier
public import QD.Lib.ColumnParseval

/-!
# Proposition 18.2: the measurable blocks are the blocks of the calculus

On the good matrices, for a calculus `Φ` of the closure of `H`, the functions `resBlk` and `prodBlk` of `GoodSet` are the blocks
`G_{xy}(z)` and `[G(z₂) g G(z₁)]_{xy}` of the operators of the statement (`res_eq` of `QD.Lib.ResolventLimit`), when the
multiplier `g` is bounded and vanishes off the finite set `W`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace QD.Rowslattice

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The coordinates of `g v` for a bounded site function `g`. -/
lemma siteMultiplier_coord {g : Site → ℂ} {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) (v : Hil M) (a : Site × Fin M) :
    (siteMultiplier M g v : Site × Fin M → ℂ) a = g a.1 * (v : Site × Fin M → ℂ) a := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C :=
    ⟨max C 0, le_max_right _ _, fun x => (hg x).trans (le_max_left _ _)⟩
  rw [siteMultiplier, dite_eq_left h]
  rfl

/-- A bounded multiplier vanishing off the finite set `W` is a finite sum over the basis vectors at the sites of `W`. -/
lemma siteMultiplier_eq_sum {g : Site → ℂ} {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) {W : Finset Site} (hW : ∀ w ∉ W, g w = 0)
    (v : Hil M) :
    siteMultiplier M g v = ∑ w ∈ W, ∑ o : Fin M, (g w * (v : Site × Fin M → ℂ) (w, o)) • basisVec w o := by
  classical
  refine lp.ext (funext fun a => ?_)
  rw [siteMultiplier_coord hg, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, basisVec, lp.single_apply, smul_eq_mul]
  by_cases ha : a.1 ∈ W
  · rw [Finset.sum_eq_single a.1 (fun w _ hw => Finset.sum_eq_zero fun o _ => ?_) (fun k => absurd ha k),
      Finset.sum_eq_single a.2 (fun o _ ho => ?_) (fun k => absurd (Finset.mem_univ _) k)]
    · simp
    · rw [Pi.single_eq_of_ne (fun e => ho (congrArg Prod.snd e).symm), mul_zero]
    · rw [Pi.single_eq_of_ne (fun e => hw (congrArg Prod.fst e).symm), mul_zero]
  · rw [hW a.1 ha, zero_mul]
    refine (Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun o _ => ?_).symm
    have hne : a ≠ (w, o) := fun e => ha (by rw [e]; exact hw)
    rw [Pi.single_eq_of_ne hne, mul_zero]

/-- **`resBlk` is the block of the resolvent** of the calculus. -/
lemma resBlk_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0) (x y : Site) :
    resBlk z x y h = latticeResolventBlock Φ z x y := by
  ext o o'
  exact res_eq g hΦ hz (x, o) (y, o')

/-- **`prodBlk` is the block of `G(z₂) g G(z₁)`** of the calculus. -/
lemma prodBlk_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {z₂ z₁ : ℂ} (hz₂ : z₂.im ≠ 0) (hz₁ : z₁.im ≠ 0)
    {m : Site → ℂ} {C : ℝ} (hm : ∀ x, ‖m x‖ ≤ C) {W : Finset Site} (hW : ∀ w ∉ W, m w = 0) (x y : Site) :
    prodBlk z₂ z₁ W m x y h = siteBlock M (Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L siteMultiplier M m ∘L
      Φ (fun s => ((s : ℂ) - z₁)⁻¹)) x y := by
  ext o o'
  simp only [prodBlk, siteBlock, Matrix.of_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [siteMultiplier_eq_sum hm hW, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun o'' _ => ?_
  rw [map_smul, inner_smul_right, ← QD.Lib.ColumnParseval.inner_basisVec_left,
    ← res_eq g hΦ hz₁ (w, o'') (y, o'), ← res_eq g hΦ hz₂ (x, o) (w, o'')]
  ring

end QD.Rowslattice
