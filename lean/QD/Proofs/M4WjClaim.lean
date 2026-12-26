module

public import QD.Statements.M4.M4WjClaim
public import QD.Statements.M4.M4Columns
public import QD.Statements.M4.Weighted
public import QD.Lib.ColumnWeight
public import QD.Lib.Walk

/-!
# Proof of claim `M4WjClaim`, §8.5

The bound by `6R²h²` is (8.19) averaged over an orthonormal basis at `y`. The bound by `w_j` is (8.21) up to the order of
the family; above it (only with jumps) `ϑ_j = 1` and it is the column test averaged over a basis.
-/

public section

open scoped Matrix ComplexOrder NNReal

namespace QD.M4WjClaim

theorem proof : QD.M4Columns.Stmt → QD.Weighted.Stmt → QD.M4WjClaim.Stmt := by
  intro hCol hWei cstar hcs hcs' a b ha hab hb qpol qstar Cd fo
  refine ⟨2, le_rfl, ?_⟩
  intro ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 h1s h2s H₀ H' g₀ g
    hH₀ hH' hg₀ hg cont J fc qmax further hfc hcont hjump S z R G₀ G hf htf h ht hJ hdf Fams γf ordOf topOf W tests basic
    Cw hbasic htests hCw F hF j hj y wsum rev
  have hsolve : SolvesShifted H₀ S s₀ z g₀ := by
    rcases hg₀ with hg₀ | ⟨hz, hg₀⟩
    · exact hg₀.2.1
    · have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz.symm)
      rw [← hz']
      exact hg₀.2.1
  have hm : (g₀ y).im = (siteTrace G₀ y).im := congrArg Complex.im (hsolve.2 y)
  set G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := if rev then Gᴴ else G with hGdef
  have hG' : G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    cases rev
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  have hav : ∀ B : ℝ,
      (∀ o : Fin M, ∑ x, W x * M3.columnWeight (orbDisplaceNorm (γf F s) j G') y (Pi.single o 1) x ≤
        B * M4.testU G₀ y (Pi.single o 1)) → wsum rev ≤ B * (g₀ y).im :=
    fun B hB => Lib.sum_twoRes_le_of_columns hM W G G₀ (γf F s) j y B _ hm rev hB
  refine ⟨?_, hav _ fun o => ?_⟩
  swap
  · exact (hCol.2 cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1
      s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 h1s h2s H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump
      hbasic htests F hF G' hG' y _ (Lib.isUnitVec_single o) j hj).1
  have hS0 : ∀ x x', 0 ≤ S x x' := Lib.Walk.walkMatrix_nonneg (fun x i => hcs.le.trans (hc x i)) hdeg
  have hW0 : ∀ x, 0 ≤ W x := by
    intro x
    rcases hg₀ with hg₀ | ⟨-, hg₀⟩
    · exact Finset.sum_nonneg fun x' _ => mul_nonneg (hS0 x x') (hg₀.2.2 x')
    · exact (hg₀.2.2.1 x).le
  have hterm : ∀ (x : Λ) (r : Bool), 0 ≤ W x * ((displacementMonomial j (x.1 - y.1) : ℝ) ^ 2 /
      γf F s (multiIndexAbs j) ^ 2) * (if r then twoRes G Gᴴ y x else twoRes G Gᴴ x y).re := by
    intro x r
    refine mul_nonneg (mul_nonneg (hW0 x) (by positivity)) ?_
    have hX : ∀ u v : Λ, 0 ≤ (twoRes G Gᴴ u v).re := fun u v => by
      rw [Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
      positivity
    cases r
    · exact hX x y
    · exact hX y x
  by_cases hk : multiIndexAbs j ≤ ordOf F
  · have hθ : M4.thetaIndex (ordOf F) j = (multiIndexAbs j : ℝ) / ordOf F :=
      min_eq_left (div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _))
    have htwo := (hWei cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1
      s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 h1s h2s H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump
      Cw hbasic htests hCw F hF j hk).2 y
    unfold M4.weightBound
    rw [hθ]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) htwo
    have h0 := hterm x false
    have h1 := hterm x true
    simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
    rw [Complex.add_re, mul_add]
    cases rev
    · exact le_add_of_nonneg_right h1
    · exact le_add_of_nonneg_left h0
  -- above the order of the family: the base family with jumps
  have hjumps : cont = false ∧ F = none := by
    rcases hF with rfl | ⟨-, F', -, rfl⟩
    · cases cont
      · exact ⟨rfl, rfl⟩
      · exact absurd hj hk
    · exact absurd hj hk
  obtain ⟨hct, rfl⟩ := hjumps
  subst hct
  have hq : 1 ≤ qstar := (hjump rfl).2.2.2.2.1
  have hqj : qstar ≤ multiIndexAbs j := (not_le.1 hk).le
  have hθ : M4.thetaIndex (ordOf none) j = 1 :=
    min_eq_right ((one_le_div (by exact_mod_cast hq)).2 (by exact_mod_cast hqj))
  have hcol : wsum rev ≤ h ^ 2 * (g₀ y).im := by
    refine hav _ fun o => ?_
    exact (((htests G' hG').1 y _ (Lib.isUnitVec_single o)).2 (γf none s, j) ⟨rfl, hqj, hj⟩).trans_eq (one_mul _)
  have hh : 0 < h := by
    have h2 : L / 2 ≤ h := hbasic.1.2.1
    linarith
  have hm0 : 0 ≤ (g₀ y).im :=
    nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun x _ => hterm x rev).trans hcol) (pow_pos hh 2)
  have hCw0 : Cw = 0 := hCw
  refine hcol.trans (mul_le_mul_of_nonneg_right ?_ hm0)
  unfold M4.weightBound
  rw [hθ, hCw0, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  linarith [sq_nonneg h]

end QD.M4WjClaim
