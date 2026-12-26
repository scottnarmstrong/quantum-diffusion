module

public import QD.Statements.M9.M9SumsClaim
public import QD.Statements.M1.M1Variational
public import QD.Statements.M1.M1TransfersumsClaim
public import QD.Statements.M1.WardPairClaim
public import QD.Lib.CellAverage
public import QD.Lib.RealTEq
public import QD.Lib.RealTransformUnit
public import QD.Lib.ShiftedImPos
public import QD.Lib.SolvesConj
public import QD.Lib.Transforms

/-!
# Proof of claim `M9SumsClaim` (zero sums at a real energy)

§14.16. At a real energy `Δ = 0`, so `α_τ = 0` and the sums of (5.34) vanish for the Ward
pair `(Im g, X⁺)`; `𝒰𝟙 = 0` is the clause of Lemma 5.11 for the real invertible transform `T⁰`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M9SumsClaim

theorem proof : QD.M1Variational.Stmt → QD.M1TransfersumsClaim.Stmt → QD.WardPairClaim.Stmt → QD.M9SumsClaim.Stmt := by
  intro hVar hSums hWard cstar hc0 hc12 Λ hbox c hc hdeg M H hH s E g 𝒢 hs0 hs1 hE S hbr G hunit
  obtain ⟨-, hsol, hSg, hJ⟩ := hbr
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have hg : (fun y => (g y).im) = 0 := by
      funext y
      subst hM
      simp [hsol.2 y, siteTrace]
    have : IsEmpty Λ := ⟨fun x => by simpa [hg] using hSg x⟩
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hτ : 0 < 1 - s := by linarith
  have hv : ∀ x, 0 < (g x).im := QD.Lib.ShiftedImPos.im_pos_of_solvesShifted hH hM hsol fun x => by
    rw [Complex.ofReal_im, zero_add]
    exact mul_pos hτ (hSg x)
  have hvs : 0 < vStarReal E := by
    have h4 : 0 < 4 - E ^ 2 := by
      have := abs_lt.1 hE
      nlinarith
    have e : vStarReal E = √(4 - E ^ 2) / 2 := by
      simp [vStarReal, mscBoundary]
      ring
    rw [e]
    exact div_pos (Real.sqrt_pos.2 h4) two_pos
  have hT : realT (cellAverage 𝒢) s E g =
      transformT (cellAverage 𝒢) (1 - s) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) :=
    QD.Lib.RealTEq.realT_eq _ _ _ _
  have hTunit : IsUnit (realT (cellAverage 𝒢) s E g) :=
    hT ▸ QD.Lib.RealTransformUnit.isUnit_transformT_zero 𝒢 hvs hv hτ
  have hTim : ∀ x y, (realT (cellAverage 𝒢) s E g x y).im = 0 := fun x y => by
    rw [hT]
    exact QD.Lib.Transforms.transformT_im 𝒢 _ _ _ x y
  -- the conjugate solution and the Ward pair
  have hsol' := (QD.Lib.SolvesConj.solves_conj S s H hH E g hsol.1 (funext hsol.2) hJ)
  have hres : shiftedResolvent H S s (conj (E : ℂ)) (fun x => conj (g x)) = Gᴴ := by
    rw [shiftedResolvent, ← QD.Lib.SolvesConj.shiftedArg_conjTranspose S s H hH, ← Matrix.conjTranspose_nonsing_inv]
    rfl
  have hsol₂ : SolvesShifted H S s (conj (E : ℂ)) (fun x => conj (g x)) :=
    ⟨hsol'.1, fun x => congrFun hsol'.2.1 x⟩
  have hW := ((hWard cstar hc0 hc12 Λ hbox c hc hdeg s hs0 hs1.le).1 M hM H hH _ _ _ _ hsol hsol₂).1
  have hgap : specGap (E : ℂ) (conj (E : ℂ)) = 0 := by
    rw [Complex.conj_ofReal, specGap, sub_self, zero_div]
  rw [hgap, hres, QD.Lib.RealTEq.traceGap_conj] at hW
  have hne : (0 : ℂ) + ((1 - s : ℝ) : ℂ) * ((vStarReal E : ℝ) : ℂ) ≠ 0 := by
    rw [zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hτ.ne') (Complex.ofReal_ne_zero.2 hvs.ne')
  obtain ⟨-, -, -, hC, hCt, -, -⟩ := hSums cstar hc0 hc12 Λ hbox c hc hdeg (cellAverage 𝒢)
    (QD.Lib.cellAverage_mulVec_one 𝒢) (1 - s) hτ 0 _ hne _ (twoRes G Gᴴ) hW hunit
  have hα : alphaTau (1 - s) 0 ((vStarReal E : ℝ) : ℂ) = 0 := by rw [alphaTau, zero_div]
  rw [hα, zero_smul, ← hT] at hC hCt
  obtain ⟨-, hU, -, -, hU1, -⟩ := (hVar cstar hc0 hc12 Λ hbox c hc hdeg (1 - s) hτ).2 _ hTim hTunit
  rw [hU] at hU1
  exact ⟨hC, hCt, hU1⟩

end QD.M9SumsClaim
