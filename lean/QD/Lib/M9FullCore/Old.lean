module

public import QD.Statements.M9.Endnorm
public import QD.Statements.M7.Paramchange
public import QD.Defs.M2.Ito
public import QD.Lib.CrudeMono
public import QD.Lib.SiteFacts
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools
public import QD.Lib.InfNorms

/-!
# Lemma 14.20: the hypotheses `Old` of Proposition 12.1

proof of Lemma 14.20 apply Proposition 12.1 (`QD.Paramchange.Stmt`, h = J) at an old parameter where the blocks of
`G` are at most `R`, `Im G_{xx} ⪰ R⁻¹`, and `‖τ 𝒳(G, G) S‖ ≤ 1/2`; with `R` and `1 + ⌈3 log₂(n+1)⌉ R²` below `J^{0.001}` the
hypotheses `Old` follow, the repeated inverse `traceSolve` by part 1 of Lemma 14.2 (`QD.Endnorm.Stmt`, with `ϱ = R²`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The hypotheses `Old` of Proposition 12.1 at the parameter `z` with the solution `g` (h = `J`).
-/
def ParOld [Nonempty Λ] (J : ℝ) (c : Cond) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ) : Prop :=
  IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) * cplx (walkMatrix c Λ))) ∧
    (z.im = 0 →
      (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x y) < J ^ (0.001 : ℝ)) ∧
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x x))⁻¹ <
        J ^ (0.001 : ℝ)) ∧
      normInfInf (traceSolve (walkMatrix c Λ) (timeOf J) (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) <
        J ^ (0.001 : ℝ)) ∧
    (0 < z.im →
      (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x y) ≤ J ^ (0.001 : ℝ)) ∧
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x x))⁻¹ ≤
        J ^ (0.001 : ℝ)) ∧
      normInfInf (traceSolve (walkMatrix c Λ) (timeOf J) (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) ≤
        J ^ (0.001 : ℝ))

lemma one_sub_timeOf (J : ℝ) : 1 - timeOf J = tauOf J := by
  simp [timeOf, tauOf]

/-- The imaginary part of a trace field from bounds on its diagonal block. -/
lemma im_bounds_of_block (hM : 1 ≤ M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) {R : ℝ} (hR : 0 < R)
    (hblk : ‖block G x x‖ ≤ R) (hIm : (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) :
    R⁻¹ ≤ (siteTrace G x).im ∧ (siteTrace G x).im ≤ R := by
  have h2 := (QD.Lib.CrudeMono.posSemidef_of_norm_le (QD.Lib.ImaginaryTools.isHermitian_matImPart _) hR
    ((QD.Lib.MatImPart.norm_matImPart_le _).trans hblk)).1
  exact QD.Lib.SiteFacts.im_siteTrace_bounds hM (block G x x) hIm h2

/-- **The hypotheses `Old`** from block bounds, the imaginary floor and the smallness of `τ𝒳(G, G)S`. -/
theorem parOld_of_bounds (hEnd : QD.Endnorm.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    [Nonempty Λ] (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {J : ℝ} (hJ : 1 < J) {z : ℂ} {g : Λ → ℂ}
    (hbr : (0 < z.im ∧ IsUpperSolution H (walkMatrix c Λ) (timeOf J) z g) ∨
      (z.im = 0 ∧ IsPositiveBranch H (walkMatrix c Λ) (timeOf J) z.re g))
    {R : ℝ} (hR : 1 ≤ R)
    (hblk : ∀ x y, ‖block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x y‖ ≤ R)
    (hIm : ∀ x, (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x x) -
      ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hY : ‖((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) * cplx (walkMatrix c Λ))‖ ≤ 1 / 2)
    (hsmall : R < J ^ (0.001 : ℝ)) (hsmall2 : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * R ^ 2 < J ^ (0.001 : ℝ)) :
    ParOld J c H z g := by
  set S := walkMatrix c Λ
  set G := shiftedResolvent H S (timeOf J) z g with hG
  have hR0 : 0 < R := by linarith
  have hJ0 : 0 < J := by linarith
  have hs0 : 0 ≤ timeOf J := by
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ.le (by norm_num)
    simp only [timeOf]
    linarith
  have hs1 : timeOf J ≤ 1 := by
    simp only [timeOf]
    linarith [Real.rpow_nonneg hJ0.le (-2 : ℝ)]
  have hz : z = ⟨z.re, z.im⟩ := (Complex.eta z).symm
  have hEnd1 := hEnd.1 cstar hc0 hc1 n Λ hΛ c hc hdeg M (by omega) H hH (timeOf J) hs0 hs1 z.re z.im
  have hbr' : (0 < z.im ∧ IsUpperSolution H S (timeOf J) ⟨z.re, z.im⟩ g) ∨
      (z.im = 0 ∧ IsPositiveBranch H S (timeOf J) z.re g) := by
    rw [← hz]
    exact hbr
  have hzim : 0 ≤ z.im := by
    rcases hbr with h | h
    · exact h.1.le
    · exact h.1.ge
  have hτ : ((1 - timeOf J : ℝ) : ℂ) = ((tauOf J : ℝ) : ℂ) := by rw [one_sub_timeOf]
  have hY' : matOpNorm (((1 - timeOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) ≤ 1 / 2 := by
    rw [hτ]
    exact hY
  obtain ⟨hU, hinv⟩ := hEnd1 hzim g hbr' (by rw [← hz]; exact hY')
  -- the ratio of the imaginary parts
  have hsol : ∀ x, g x = siteTrace G x := by
    rcases hbr with h | h
    · exact h.2.2.1.2
    · have := h.2.2.1.2
      rwa [show ((z.re : ℂ)) = z by
        rw [hz]
        exact Complex.ext rfl (by simp [h.1])] at this
  have him : ∀ x, R⁻¹ ≤ (g x).im ∧ (g x).im ≤ R := fun x => by
    rw [hsol x]
    exact im_bounds_of_block hM G x hR0 (hblk x x) (hIm x)
  have hϱ : ∀ x y, (g x).im ≤ R ^ 2 * (g y).im := by
    intro x y
    have h1 := (him x).2
    have h2 := (him y).1
    have : R = R ^ 2 * R⁻¹ := by field_simp
    nlinarith
  have hts : normInfInf (traceSolve S (timeOf J) G) < J ^ (0.001 : ℝ) := by
    have := hinv (R ^ 2) hϱ
    rw [← hz] at this
    exact lt_of_le_of_lt this hsmall2
  have hinvIm : ∀ x, ‖(matImPart (block G x x))⁻¹‖ ≤ R := fun x => by
    have := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR0) (hIm x)
    rwa [inv_inv] at this
  have hU' : IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) := by
    rw [← hτ]
    rw [← hz] at hU
    exact hU
  refine ⟨hU', fun _ => ⟨fun x y => lt_of_le_of_lt (hblk x y) hsmall, fun x => lt_of_le_of_lt (hinvIm x) hsmall,
    hts⟩, fun _ => ⟨fun x y => (hblk x y).trans hsmall.le, fun x => (hinvIm x).trans hsmall.le, hts.le⟩⟩

/-- **Proposition 12.1 for one parameter** (h = `J`, C = 1): from `Old` at `z` to a nearby `z'`. -/
theorem par_single (hPar : QD.Paramchange.Stmt) : ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 0 < M → ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
    ∀ (z z' : ℂ) (g : Λ → ℂ), 0 ≤ z.im → z.im ≤ J ^ (-10 : ℝ) → 0 ≤ z'.im → z'.im ≤ J ^ (-10 : ℝ) →
      ‖z' - z‖ ≤ J ^ (-10 : ℝ) → M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z g → ParOld J c H z g →
      (∃ g' : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z' g') ∧
      ∀ g' : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z' g' →
        (∀ x x' y, ‖g' x - g x‖ + matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g' -
          shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x' y) ≤ J ^ (-7 : ℝ)) ∧
        matOpNorm (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g' -
          shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) ≤ J ^ (-5 : ℝ) ∧
        matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')ᴴ -
          twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)ᴴ) ≤ J ^ (-5 : ℝ) ∧
        matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g') -
          twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
            (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) ≤ J ^ (-5 : ℝ) := by
  obtain ⟨h₀, hh⟩ := hPar 1 one_pos
  refine ⟨h₀, fun J hJ cstar hc0 hc1 n Λ _ hΛ c hc hdeg M hM H hH z z' g hz0 hz1 hz0' hz1' hzz hg hold => ?_⟩
  have key := hh J hJ cstar hc0 hc1 n Λ hΛ c hc hdeg M hM H hH z z z' z' g g hz0 (by rwa [one_mul])
    hz0 (by rwa [one_mul]) hz0' (by rwa [one_mul]) hz0' (by rwa [one_mul]) (by rwa [one_mul]) (by rwa [one_mul])
    hg hg hold hold
  obtain ⟨hex, -, hall⟩ := key
  refine ⟨hex, fun g' hg' => ?_⟩
  obtain ⟨h1, -, h3, -, h5⟩ := hall g' g' hg' hg'
  have hX := h5 true false
  have hXX := h5 true true
  simp only [ite_true, Bool.false_eq_true, ite_false] at hX hXX
  refine ⟨h1, h3, ?_, ?_⟩
  · linarith [QD.Lib.InfNorms.normInfInf_nonneg (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')ᴴ - twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)ᴴ),
      QD.Lib.InfNorms.normOneOne_nonneg (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')ᴴ - twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)ᴴ)]
  · linarith [QD.Lib.InfNorms.normInfInf_nonneg (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g') - twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)),
      QD.Lib.InfNorms.normOneOne_nonneg (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g')
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z' g') - twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g))]

end QD.Lib.M9FullCore
