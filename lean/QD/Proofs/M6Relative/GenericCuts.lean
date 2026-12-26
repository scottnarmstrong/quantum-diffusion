module

public import QD.Proofs.M6Relative.GenericTail

/-!
# Lemma 10.7, Steps 3–4 (generic): the coefficients of the cuts from localized approximants (proof of Lemma 10.7)

"The coefficients from a single group are supported, up to an error `W^{-N_0}`, within distance `Cr(1 + log W)^C` of its chosen
site in both indices … For each tail entry, (10.22) and integration of the drift give at most `CM^{0.48}` times the
coefficient error of Step 3 times the number of groups in the box."

The localization of Lemma 7.10 (`LocNear D ε o Z`: an approximant whose nonzero entries have both sites within `D` of a site `o`, error `ε` in
operator norm) kills the middle cut `midCut U₁ U₂` when the `D`-ball of `o` lies in `U₁`, and the outer cut `outCut U₂` when it
lies in `U₂`, up to `2ε` (`midCut_le_of_near`, `outCut_le_of_near`). Summed over a box (`cut_coeff_le`): variance of the cut
box noise `≤ #(directions of the box) e²` and cut box drift `≤ #(roots of the box) e`, the forms read by `horizon_run`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The localization of Lemma 7.10: `Z` is within `ε` in operator norm of a matrix whose nonzero entries have both sites
within `D` of `o`. -/
def LocNear (D ε : ℝ) (o : Fin 3 → ℤ) (Z : Matrix Λ Λ ℂ) : Prop :=
  ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 → (supDist x.1 o : ℝ) ≤ D ∧ (supDist y.1 o : ℝ) ≤ D) ∧ matOpNorm (Z - Z') ≤ ε

/-- The approximant of Lemma 7.10, localized near `o` within `D`, has its support in `U` when the ball does. -/
lemma supp_of_near {D : ℝ} {o : Fin 3 → ℤ} {U : Finset (Fin 3 → ℤ)} (hgeo : ∀ x : Fin 3 → ℤ, (supDist x o : ℝ) ≤ D → x ∈ U)
    {Z' : Matrix Λ Λ ℂ} (h : ∀ x y, Z' x y ≠ 0 → (supDist x.1 o : ℝ) ≤ D ∧ (supDist y.1 o : ℝ) ≤ D) :
    ∀ x y, Matrix.of.symm Z' x y ≠ 0 → x.1 ∈ U ∧ y.1 ∈ U := fun x y hxy =>
  ⟨hgeo _ (h x y hxy).1, hgeo _ (h x y hxy).2⟩

/-- The middle cut of a matrix localized within `D` of `o`, with the ball in `U₁ ⊆ U₂`, is at most twice the error. -/
lemma midCut_le_of_near {U₁ U₂ : Finset (Fin 3 → ℤ)} (hU : U₁ ⊆ U₂) {D ε : ℝ} {o : Fin 3 → ℤ}
    (hgeo : ∀ x : Fin 3 → ℤ, (supDist x o : ℝ) ≤ D → x ∈ U₁) {Z : Matrix Λ Λ ℂ}
    (h : LocNear D ε o Z) :
    ‖(Matrix.of (midCut U₁ U₂ (Matrix.of.symm Z)) : Matrix Λ Λ ℂ)‖ ≤ 2 * ε := by
  obtain ⟨Z', hs, hε⟩ := h
  refine (norm_midCut_le_of_approx hU (supp_of_near hgeo hs)).trans ?_
  exact mul_le_mul_of_nonneg_left hε (by norm_num)

/-- The outer cut of a matrix localized within `D` of `o`, with the ball in `U₂`, is at most twice the error. -/
lemma outCut_le_of_near {U₂ : Finset (Fin 3 → ℤ)} {D ε : ℝ} {o : Fin 3 → ℤ}
    (hgeo : ∀ x : Fin 3 → ℤ, (supDist x o : ℝ) ≤ D → x ∈ U₂) {Z : Matrix Λ Λ ℂ}
    (h : LocNear D ε o Z) :
    ‖(Matrix.of (outCut U₂ (Matrix.of.symm Z)) : Matrix Λ Λ ℂ)‖ ≤ 2 * ε := by
  obtain ⟨Z', hs, hε⟩ := h
  refine (norm_outCut_le_of_approx (supp_of_near hgeo hs)).trans ?_
  exact mul_le_mul_of_nonneg_left hε (by norm_num)

/-- **The cut coefficients of a box**: from a bound `e` on the cut of every noise coefficient in a direction of the box and of
every root drift of the box, the variance of the cut box noise is at most `#(directions) e²` and the cut box drift at most
`#(roots) e`. -/
theorem cut_coeff_le {β : Type*} [DecidableEq β] (box : Root Λ → β) (L : (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ)) (b : β)
    (B : CubeDirection Λ M → Λ → Λ → ℂ) (D : Root Λ → Λ → Λ → ℂ) {e : ℝ}
    (hB : ∀ ι : CubeDirection Λ M, box ι.root = b → ‖(Matrix.of (L (B ι)) : Matrix Λ Λ ℂ)‖ ≤ e)
    (hD : ∀ r, box r = b → ‖(Matrix.of (L (D r)) : Matrix Λ Λ ℂ)‖ ≤ e) :
    familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (L (if box ι.root = b then B ι else 0)) : Matrix Λ Λ ℂ)) ≤
        (Finset.univ.filter fun ι : CubeDirection Λ M => box ι.root = b).card * e ^ 2 ∧
      ‖(Matrix.of (L (∑ r ∈ Finset.univ.filter (fun r => box r = b), D r)) : Matrix Λ Λ ℂ)‖ ≤
        (Finset.univ.filter fun r : Root Λ => box r = b).card * e := by
  constructor
  · refine (familyVariance_le_sum_sq _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ι : CubeDirection Λ M => box ι.root = b)]
    have h0 : ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ¬box ι.root = b),
        ‖(Matrix.of (L (if box ι.root = b then B ι else 0)) : Matrix Λ Λ ℂ)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun ι hι => by
        simp [(Finset.mem_filter.1 hι).2]
    rw [h0, add_zero, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ι hι => ?_
    have hb := (Finset.mem_filter.1 hι).2
    simp only [hb, ↓reduceIte]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB ι hb) 2
  · rw [map_sum]
    have e' : (Matrix.of (∑ r ∈ Finset.univ.filter (fun r => box r = b), L (D r)) : Matrix Λ Λ ℂ) =
        ∑ r ∈ Finset.univ.filter (fun r => box r = b), (Matrix.of (L (D r)) : Matrix Λ Λ ℂ) := by
      ext x y
      simp only [Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply]
    rw [e', ← nsmul_eq_mul, ← Finset.sum_const]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => hD r (Finset.mem_filter.1 hr).2)

end QD.M6Relative
