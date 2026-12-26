module

public import QD.Proofs.M11Interior.Facts
public import QD.Proofs.M11Interior.Det
public import QD.Statements.M1.Stability
public import QD.Lib.LevelGrid
public import QD.Lib.LengthLarge
public import QD.Lib.CubeBox

/-!
# Lemma 16.7: what holds on one good cube

A cube of the run with side at least `J^{100}` is a datum at level `j` with a grid. If its input is good, then Lemma 16.5,
Lemma 14.2, Proposition 12.1 and Proposition 5.1 give the facts `QD.M11Interior.CubeFacts`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.M11Interior

variable {M : ℕ} {J E : ℝ}

/-- Every cube of the run has a grid of level `ℓ_J`. -/
lemma run_grid (hJ : 10000 ≤ J) (b : Site) (m : ℕ) (hm : J ^ 100 ≤ (m : ℝ)) :
    ∃ 𝒢 : Finpartition (cube b m), IsGridOfLevel (ellOf J) (cube b m) 𝒢 := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hell : 0 < ellOf J := by
    unfold ellOf
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  refine QD.Lib.LevelGrid.exists_isGridOfLevel b hell ?_
  have h0 : (ellOf J : ℝ) ≤ J := le_trans (le_add_of_nonneg_right zero_le_one) (ellOf_bounds hJ).2
  have h1 : (ellOf J : ℝ) ≤ (m : ℝ) := by
    refine h0.trans (le_trans ?_ hm)
    conv_lhs => rw [← pow_one J]
    exact pow_le_pow_right₀ hJ1 (by norm_num)
  exact_mod_cast h1

/-- Every cube of the run with a grid is a datum at level `j` with `Z = ∅`. -/
lemma run_datum {lo hi B Cbulk : ℝ} {j : ℕ} (hlo : -2 < lo) (hhi : hi < 2) (hCb : 0 ≤ Cbulk) (hE : E ∈ Set.Icc lo hi)
    (hJ : 10000 ≤ lengthJ M B j) (b : Site) (m : ℕ) (hm : lengthJ M B j ^ 100 ≤ (m : ℝ))
    (hm' : (m : ℝ) ≤ lengthJ M B j ^ (B ^ 3)) (𝒢 : Finpartition (cube b m))
    (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B j)) (cube b m) 𝒢) :
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j (cube b m) m E 𝒢 [] := by
  have hJ0 : (0 : ℝ) < lengthJ M B j := by linarith
  have hJ1 : (1 : ℝ) ≤ lengthJ M B j := by linarith
  have e90 : lengthJ M B j ^ Numbers.minSideExp = lengthJ M B j ^ 90 := by
    have e : Numbers.minSideExp = 90 := rfl
    rw [e]
    exact_mod_cast Real.rpow_natCast (lengthJ M B j) 90
  have hm90 : lengthJ M B j ^ 90 ≤ (m : ℝ) := (pow_le_pow_right₀ hJ1 (by norm_num)).trans hm
  have e10 : Numbers.paramExp = 10 := rfl
  refine ⟨⟨b, rfl⟩, e90 ▸ hm90, hm', QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc hlo hhi hCb M j hE, h𝒢,
    Nat.zero_le _, lengthJ M B j ^ (-(10 : ℝ)), ?_, by rw [e10], fun z hz => by simp at hz⟩
  have h2 : lengthJ M B j ^ (10 : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) := by
    have h3 : lengthJ M B j ^ (10 : ℝ) = lengthJ M B j ^ 10 := by
      exact_mod_cast Real.rpow_natCast (lengthJ M B j) 10
    have h4 : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (m : ℝ) 2
    have h5 : lengthJ M B j ^ 10 ≤ (m : ℝ) := (pow_le_pow_right₀ hJ1 (by norm_num)).trans hm
    have h6 : (1 : ℝ) ≤ (m : ℝ) := (one_le_pow₀ hJ1).trans h5
    rw [h3, h4]
    exact h5.trans (le_self_pow₀ h6 (by norm_num))
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hJ0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hJ0 _) h2

/-- **The facts of one good cube** (proof of Lemma 16.7). -/
lemma good_cube (hStab : QD.Stability.Stmt) {h₀ : ℝ}
    (hmove : ∀ J : ℝ, h₀ ≤ J → 1000 ≤ J → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
      ∀ (n : ℕ) (Λ : Finset Site) [Nonempty Λ], IsCubeOfSide Λ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (M : ℕ), 0 < M → ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H'.IsHermitian →
      ∀ (E : ℝ) (gE gz : Λ → ℂ),
        let S := walkMatrix cf Λ
        let G := shiftedResolvent H' S (timeOf J) (E : ℂ) gE
        IsPositiveBranch H' S (timeOf J) E gE →
        IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) →
        (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) →
        (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) →
        normInfInf (traceSolve S (timeOf J) G) < J ^ (0.001 : ℝ) →
        IsUpperSolution H' S (timeOf J) (auxParam E J) gz →
        let Gz := shiftedResolvent H' S (timeOf J) (auxParam E J) gz
        (∀ x, ‖gz x - gE x‖ ≤ J⁻¹ ^ 7) ∧ ‖twoRes Gz Gzᴴ - twoRes G Gᴴ‖ ≤ J⁻¹ ^ 5)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {cf : Cond} (hcf : ∀ x j, cstar ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hM : 0 < M) {CF Cpr ν₀ Cemp q₀ γ₃ CG : ℝ} (sol : UpperSolMap M)
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) (hJ : 10000 ≤ J) (hJh : h₀ ≤ J) (hE : |E| < 2)
    (hCpr : 1 ≤ Cpr) (hq : 0 ≤ q₀) (hν : ν₀ ≤ 1 / 1000) (hCF : CF * (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1)
    {b : Site} {m : ℕ} (hm : J ^ 100 ≤ (m : ℝ)) {𝒢 : Finpartition (cube b m)} {a e : ℝ}
    (haM : a ≤ (M : ℝ) ^ (-(0.45 : ℝ))) (heM : e ≤ (M : ℝ) ^ (-(0.41 : ℝ)))
    {H' : Matrix (cube b m × Fin M) (cube b m × Fin M) ℂ}
    (hGood : Good (walkMatrix cf (cube b m)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [] a e H')
    (hForm : ∀ a' e' : ℝ, 0 ≤ a' → a' ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e' → e' ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
      Good (walkMatrix cf (cube b m)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [] a' e' H' →
      ∀ g, IsPositiveBranch H' (walkMatrix cf (cube b m)) (timeOf J) E g → FormAt cf J E CF H' g)
    (hEnd : ∀ [Nonempty (cube b m)] (a' e' : ℝ) (g : cube b m → ℂ) (gZ : ℂ → cube b m → ℂ), H'.IsHermitian →
      IsRangeOne H' → IsPositiveBranch H' (walkMatrix cf (cube b m)) (timeOf J) E g →
      RegularClauses (walkMatrix cf (cube b m)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a' e' H' g →
      GoodClauses (walkMatrix cf (cube b m)) Cpr ν₀ Cemp q₀ CG J E 𝒢 [] H' g gZ →
      let G := shiftedResolvent H' (walkMatrix cf (cube b m)) (timeOf J) (E : ℂ) g
      IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf (cube b m)))) ∧
        normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf (cube b m))))⁻¹ < J ^ (0.001 : ℝ)) :
    (0 ≤ a ∧ Good (walkMatrix cf (cube b m)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [] a (max e 0) H') ∧
      ∃ gE : cube b m → ℂ, IsPositiveBranch H' (walkMatrix cf (cube b m)) (timeOf J) E gE ∧
        (∀ g, IsPositiveBranch H' (walkMatrix cf (cube b m)) (timeOf J) E g → g = gE) ∧
        CubeFacts cf J E CF H' gE (sol cf (cube b m) H') := by
  have hJ3 : (1000 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hs0 : 0 ≤ timeOf J := by
    have h1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    unfold timeOf
    linarith
  have hs1 : timeOf J < 1 := by
    have h1 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
    unfold timeOf
    linarith
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := (one_le_pow₀ hJ1).trans hm
    exact_mod_cast h1
  have hne : Nonempty (cube b m) := by
    refine ⟨⟨fun i => b i + 1, ?_⟩⟩
    unfold cube box
    rw [Finset.mem_Icc]
    exact ⟨fun i => le_rfl, fun i => by
      change b i + 1 ≤ b i + m
      omega⟩
  have hmono : Good (walkMatrix cf (cube b m)) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 [] a (max e 0) H' := by
    obtain ⟨k1, k2, g, hg, ⟨r1, r2, r3, r4, r5⟩, k3⟩ := hGood
    exact ⟨k1, k2, g, hg, ⟨r1, r2, r3, r4.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), r5⟩, k3⟩
  have ha0 : 0 ≤ a := by
    obtain ⟨-, -, g, -, ⟨-, r2, -⟩, -⟩ := hGood
    have h0 : (ellOf J : ℝ) ≤ J := le_trans (le_add_of_nonneg_right zero_le_one) (ellOf_bounds hJ).2
    have hbox : IsBoxWithSidesAtLeast (ellOf J : ℝ) (cube b m) := by
      refine ⟨fun i => b i + 1, fun i => b i + m, fun i => ?_, rfl, fun i => ?_⟩
      · change b i + 1 ≤ b i + m
        omega
      · have e1 : boxSide (fun i => b i + 1) (fun i => b i + m) i = (m : ℤ) := by
          change b i + (m : ℤ) - (b i + 1) + 1 = m
          ring
        rw [e1, Int.cast_natCast]
        refine h0.trans (le_trans ?_ hm)
        conv_lhs => rw [← pow_one J]
        exact pow_le_pow_right₀ hJ1 (by norm_num)
    exact (Real.sqrt_nonneg _).trans (r2 (cube b m) Finset.Subset.rfl hbox).1
  refine ⟨⟨ha0, hmono⟩, ?_⟩
  have hbox : IsBox (cube b m) := QD.Lib.CubeBox.isBox_of_isCubeOfSide ⟨b, rfl⟩ hm1
  have hstab := fun (hH : H'.IsHermitian) =>
    hStab cstar hc0 hc1 (cube b m) hbox cf hcf hdeg M hM H' hH (timeOf J) hs0 hs1.le
  have hc : ∀ x j, 0 ≤ cf x j := fun x i => hc0.le.trans (hcf x i)
  refine cube_facts hc hdeg sol hsol hJ3 hE hCpr hq hν hCF (𝒢 := 𝒢) (a := a) (e := max e 0)
    (Cpr := Cpr) (ν₀ := ν₀) (Cemp := Cemp) (q₀ := q₀) (γ₃ := γ₃) (CG := CG) hmono
    (hForm a (max e 0) ha0 haM (le_max_right _ _) (max_le heM (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmono)
    (hEnd a (max e 0)) ?_ ?_ ?_
  · intro hH gE gz
    exact hmove J hJh hJ3 cstar hc0 hc1 m (cube b m) ⟨b, rfl⟩ cf hcf hdeg M hM H' hH E gE gz
  · intro hH
    refine ((hstab hH).1 (auxParam E J) ?_).exists
    have e1 : (auxParam E J).im = J ^ (-10 : ℝ) := by
      simp only [auxParam, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [e1]
    exact Real.rpow_pos_of_pos hJ0 _
  · intro hH g g' hg hg'
    exact ((hstab hH).2.2 (by linarith) E g hg).1 g' hg'

end QD.M11Interior
