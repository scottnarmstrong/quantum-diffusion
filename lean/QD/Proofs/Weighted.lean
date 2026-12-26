module

public import QD.Statements.M4.Weighted
public import QD.Statements.M4.M4Columns
public import QD.Statements.M4.Ward
public import QD.Statements.M4.M4FamiliesClaim
public import QD.Lib.Walk
public import QD.Lib.Resolvent
public import QD.Lib.Displacement
public import QD.Lib.ColumnWeight

/-!
# Proof of `QD.Weighted.Stmt` (Lemma 8.14) 

(8.8) follows from (8.16) at order zero, the column test at `q eᵢ` and (8.20) summed over the three
sectors; (8.21) is its average over an orthonormal basis at the site `y`, in both orientations.
-/

public section

open scoped Matrix ComplexOrder NNReal

namespace QD.Weighted

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma columnWeight_nonneg (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ x : Λ) (ψ : Fin M → ℂ) :
    0 ≤ M3.columnWeight Z x₀ ψ x := by
  unfold M3.columnWeight M3.euclidNormSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A sum over all sites is at most the sum over the three sectors around `x₀`. -/
lemma sum_le_sum_sectors (x₀ : Λ) (F : Λ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ x, F x ≤ ∑ i : Fin 3, ∑ x ∈ Finset.univ.filter (fun x : Λ => (x.1 i - x₀.1 i).natAbs = supDist x.1 x₀.1), F x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 3 => (x.1 i - x₀.1 i).natAbs)
  have h := Finset.single_le_sum
    (f := fun i : Fin 3 => if (x.1 i - x₀.1 i).natAbs = supDist x.1 x₀.1 then F x else 0)
    (fun j _ => by split_ifs <;> simp [hF x]) (Finset.mem_univ i)
  have hi' : (x.1 i - x₀.1 i).natAbs = supDist x.1 x₀.1 := hi.symm
  simpa only [ite_eq_left hi'] using h

lemma multiIndexAbs_single (i : Fin 3) (q : ℕ) : multiIndexAbs (Pi.single i q) = q := by
  simp [multiIndexAbs, Finset.sum_pi_single']

/-- (8.8) at one column: from the column bound at order zero and at the top order, by (8.20). -/
lemma interpolation (hCol : M4Columns.Stmt) (W : Λ → ℝ) (hW0 : ∀ x, 0 ≤ W x) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (γ : ℕ → ℝ) (q : ℕ) (x₀ : Λ) (ψ : Fin M → ℂ) (h ht U Cw : ℝ) (k : Fin 3 → ℕ) (hk : multiIndexAbs k ≤ q)
    (hq : 1 ≤ q) (hh : 0 < h) (hht : 0 < ht) (hγ1 : 0 < γ 1) (hγ : ∀ j ≤ q, γ j = γ 1 ^ j) (hCw : 0 ≤ Cw)
    (hzero : ∑ x, W x * M3.columnWeight Z x₀ ψ x ≤ 4 * (1 + Cw) * ht ^ 2 * U)
    (htop : ∀ k' : Fin 3 → ℕ, multiIndexAbs k' = q →
      ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ k' Z) x₀ ψ x ≤ h ^ 2 * U) :
    ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ k Z) x₀ ψ x ≤ 12 * (1 + Cw) *
      ((ht ^ 2) ^ (1 - (multiIndexAbs k : ℝ) / q) * (h ^ 2) ^ ((multiIndexAbs k : ℝ) / q)) * U := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hWp : ∀ Y x, 0 ≤ W x * M3.columnWeight Y x₀ ψ x := fun Y x => mul_nonneg (hW0 x) (columnWeight_nonneg _ _ _ _)
  have hh0 : (0 : ℝ) < h ^ 2 := pow_pos hh 2
  have hht0 : (0 : ℝ) < ht ^ 2 := pow_pos hht 2
  have hU : 0 ≤ U := by
    have h2 := htop (Pi.single 0 q) (multiIndexAbs_single _ _)
    exact nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun x _ => hWp _ x).trans h2) hh0
  have hA : (1 : ℝ) ≤ 4 * (1 + Cw) := by linarith
  have hA0 : (0 : ℝ) ≤ 4 * (1 + Cw) := zero_le_one.trans hA
  have htoph : ∀ k' : Fin 3 → ℕ, multiIndexAbs k' = q →
      ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ k' Z) x₀ ψ x ≤ 4 * (1 + Cw) * h ^ 2 * U := by
    intro k' hk'
    refine (htop k' hk').trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hh0.le hU) hA
  have h12 : ∀ X : ℝ, 0 ≤ X → 4 * (1 + Cw) * X * U ≤ 12 * (1 + Cw) * X * U := by
    intro X hX
    have : 4 * (1 + Cw) ≤ 12 * (1 + Cw) := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hX) hU
  rcases Nat.eq_zero_or_pos (multiIndexAbs k) with hk0 | hkpos
  · have hk00 : k = 0 := by
      funext i
      exact Finset.sum_eq_zero_iff.1 hk0 i (Finset.mem_univ i)
    have hZ : orbDisplaceNorm γ k Z = Z := by
      have hγ0 : γ 0 = 1 := by rw [hγ 0 (Nat.zero_le _), pow_zero]
      ext u v
      simp [orbDisplaceNorm, orbDisplace, displacementMonomial, hk00, multiIndexAbs, hγ0]
    rw [hZ, hk0, Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact hzero.trans (h12 _ hht0.le)
  rcases eq_or_lt_of_le hk with hkq | hkq
  · rw [hkq, div_self hq0.ne', sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
    exact (htoph k hkq).trans (h12 _ hh0.le)
  have hsec := fun (i : Fin 3) (μ : Λ → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) => hCol.1 Λ μ γ q x₀ k i hμ0 hγ1 hγ hkpos hkq
  set ϑ : ℝ := (multiIndexAbs k : ℝ) / q with hϑ
  have hϑ0 : 0 ≤ ϑ := by positivity
  have hϑ1 : 0 ≤ 1 - ϑ := by
    have : ϑ ≤ 1 := (div_le_one hq0).2 (by exact_mod_cast hkq.le)
    linarith
  set μ : Λ → ℝ := fun x => W x * M3.columnWeight Z x₀ ψ x with hμ
  have hμ0 : ∀ x, 0 ≤ μ x := hWp Z
  have hsector : ∀ i : Fin 3,
      ∑ x ∈ Finset.univ.filter (fun x : Λ => (x.1 i - x₀.1 i).natAbs = supDist x.1 x₀.1),
          μ x * ((displacementMonomial k (x.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2) ≤
        4 * (1 + Cw) * ((ht ^ 2) ^ (1 - ϑ) * (h ^ 2) ^ ϑ) * U := by
    intro i
    refine (hsec i μ hμ0).trans ?_
    have h2 : ∑ x, μ x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ (2 * q) / γ q ^ 2) =
        ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ (Pi.single i q) Z) x₀ ψ x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [columnWeight_displace, multiIndexAbs_single, displacementMonomial_single, Pi.sub_apply, Int.cast_pow,
        ← pow_mul, mul_comm q 2]
      simp only [hμ]
      ring
    rw [h2]
    have h3 := htoph _ (multiIndexAbs_single i q)
    have hsum0 : 0 ≤ ∑ x, μ x := Finset.sum_nonneg fun x _ => hμ0 x
    have hB : 0 ≤ 4 * (1 + Cw) * U := mul_nonneg hA0 hU
    have e1 : 4 * (1 + Cw) * ht ^ 2 * U = (4 * (1 + Cw) * U) * ht ^ 2 := by ring
    have e2 : 4 * (1 + Cw) * h ^ 2 * U = (4 * (1 + Cw) * U) * h ^ 2 := by ring
    refine (mul_le_mul (Real.rpow_le_rpow hsum0 (hzero.trans_eq e1) hϑ1)
      (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => hWp _ x) (h3.trans_eq e2) hϑ0)
      (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => hWp _ x) _)
      (Real.rpow_nonneg (mul_nonneg hB hht0.le) _)).trans_eq ?_
    have hsplit : (4 * (1 + Cw) * U) ^ (1 - ϑ) * (4 * (1 + Cw) * U) ^ ϑ = 4 * (1 + Cw) * U := by
      rw [← Real.rpow_add_of_nonneg hB hϑ1 hϑ0, sub_add_cancel, Real.rpow_one]
    rw [Real.mul_rpow hB hht0.le, Real.mul_rpow hB hh0.le, mul_mul_mul_comm, hsplit]
    ring
  have hdisp : ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ k Z) x₀ ψ x =
      ∑ x, μ x * ((displacementMonomial k (x.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [columnWeight_displace]
    simp only [hμ]
    ring
  rw [hdisp]
  refine (sum_le_sum_sectors x₀ _ fun x => mul_nonneg (hμ0 x) (by positivity)).trans ?_
  refine (Finset.sum_le_sum fun i _ => hsector i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- (8.21) from (8.8) over the orthonormal basis at `y`, in both orientations. -/
lemma weighted_of_interpolation (hM : 1 ≤ M) (W : Λ → ℝ) (G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (γ : ℕ → ℝ)
    (k : Fin 3 → ℕ) (y : Λ) (B m : ℝ) (hm : m = (siteTrace G₀ y).im)
    (hint : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ o : Fin M,
      ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ k G') y (Pi.single o 1) x ≤ B * M4.testU G₀ y (Pi.single o 1)) :
    ∑ x, W x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2) *
        (twoRes G Gᴴ x y + twoRes G Gᴴ y x).re ≤ 2 * B * m := by
  have hor : ∀ rev : Bool, ∑ x, W x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2) *
      (if rev then twoRes G Gᴴ y x else twoRes G Gᴴ x y).re ≤ B * m := by
    intro rev
    refine sum_twoRes_le_of_columns hM W G G₀ γ k y B m hm rev (hint _ ?_)
    cases rev
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  have h2 : 2 * B * m = B * m + B * m := by ring
  rw [h2]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (le_trans (Finset.sum_add_distrib.le)
    (add_le_add (hor false) (hor true)))
  simp only [Complex.add_re, Bool.false_eq_true, ite_false, ite_true, mul_add]

theorem proof : M4Columns.Stmt → QD.Ward.Stmt → M4FamiliesClaim.Stmt → Stmt := by
  intro hCol hWard hFam cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1
    s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 h1s h2s H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax further hfc hcont hjump
    S z R G₀ G hf htf h ht hJ hdf Fams γf ordOf W U p tests basic Cw hbasic htests hCw F hF k hk
  have hfam := hFam cstar hcs hcs' a b ha hab hb qpol qstar Cd fo ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1
    s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 h1s h2s H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump F hF
  obtain ⟨CW, _, hW2⟩ := hWard cstar hcs hcs' a b ha hab hb
  have hward := (hW2 qpol qstar Cd fo ν₀ hν hν' L hL n Λ hΛ c hc hdeg M hM E η hE hη hη1
    s₀ sIn sFin s hs₀ hsIn hlt hsFin hη0 h1s h2s H₀ H' g₀ g hH₀ hH' hg₀ hg cont J fc qmax hfc hcont hjump hbasic).2
  obtain ⟨hγht, hhht, hγ⟩ := hfam
  change ht ≤ γf F s 1 at hγht
  change h ≤ ht at hhht
  change ∀ j ≤ ordOf F, γf F s j = γf F s 1 ^ j at hγ
  have hh : 1 ≤ h := by
    have h2 : L / 2 ≤ h := hbasic.1.2.1
    linarith
  have hγ1 : 0 < γf F s 1 := lt_of_lt_of_le zero_lt_one (hh.trans (hhht.trans hγht))
  have hq1 : 1 ≤ qstar := by
    cases cont
    · exact (hjump rfl).2.2.2.2.1
    · exact (hcont rfl).2.2.2.2.2.1
  have hS0 : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg
  have hW0 : ∀ x, 0 ≤ W x := by
    intro x
    rcases hg₀ with hg₀ | ⟨-, hg₀⟩
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (hS0 x y) (hg₀.2.2 y)
    · exact (hg₀.2.2.1 x).le
  have hsolve : SolvesShifted H₀ S s₀ z g₀ := by
    rcases hg₀ with hg₀ | ⟨hz, hg₀⟩
    · exact hg₀.2.1
    · have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz.symm)
      have h3 := hg₀.2.1
      change SolvesShifted H₀ S s₀ ((z.re : ℝ) : ℂ) g₀ at h3
      rwa [hz'] at h3
  have hCw0 : 0 ≤ Cw := by
    cases cont
    · exact le_of_eq (show Cw = 0 from hCw).symm
    · rcases (show M4.SharpCaseCont s η J Cd Cw n S g₀ from hCw) with ⟨-, h0⟩ | ⟨-, -, -, cw, -, hemp⟩
      · exact h0.ge
      · exact zero_le_one.trans hemp.1
  -- (8.8)
  have hq : 1 ≤ ordOf F := by
    rcases hF with rfl | ⟨hct, F', hF', rfl⟩
    · exact hq1
    · exact hq1.trans ((hcont hct).2.2.2.2.2.2.2 F' hF').1
  have hinterp : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
      ∑ x, W x * p (orbDisplaceNorm (γf F s) k G') x₀ ψ x ≤ 12 * (1 + Cw) *
        ((ht ^ 2) ^ (1 - (multiIndexAbs k : ℝ) / ordOf F) * (h ^ 2) ^ ((multiIndexAbs k : ℝ) / ordOf F)) * U x₀ ψ := by
    intro G' hG' x₀ ψ hψ
    have hcol : ∀ k' : Fin 3 → ℕ, multiIndexAbs k' = ordOf F →
        M4.ColumnTest 1 h S g₀ G₀ (orbDisplaceNorm (γf F s) k' G') x₀ ψ := by
      intro k' hk'
      cases cont
      · have hFn : F = none := by
          rcases hF with hF | ⟨h0, -⟩
          · exact hF
          · exact absurd h0 Bool.false_ne_true
        subst hFn
        have hk'' : multiIndexAbs k' = qstar := hk'
        exact ((htests G' hG').1 x₀ ψ hψ).2 (γf none s, k')
          ⟨rfl, hk''.ge, hk''.le.trans (hjump rfl).2.2.2.2.2⟩
      · refine ((htests G' hG').1 x₀ ψ hψ).2 (γf F s, k') ?_
        rcases hF with rfl | ⟨-, F', hF', rfl⟩
        · exact Or.inl ⟨rfl, hk'⟩
        · exact Or.inr ⟨F', hF', rfl, hk'⟩
    have hzero : ∑ x, W x * p G' x₀ ψ x ≤ 4 * (1 + Cw) * ht ^ 2 * U x₀ ψ := by
      refine (hward G' hG' x₀ ψ hψ).2.1 Cw hCw ?_
      intro hct _
      subst hct
      refine ⟨fun k' hk' => ?_, ((htests G' hG').1 x₀ ψ hψ).1⟩
      exact ((htests G' hG').1 x₀ ψ hψ).2 (γf none s, k') (Or.inl ⟨rfl, hk'⟩)
    exact interpolation hCol W hW0 G' (γf F s) (ordOf F) x₀ ψ h ht (U x₀ ψ) Cw k hk hq
      (zero_lt_one.trans_le hh) (zero_lt_one.trans_le (hh.trans hhht)) hγ1 hγ hCw0 hzero
      (fun k' hk' => (hcol k' hk').trans_eq (one_mul _))
  refine ⟨hinterp, fun y => ?_⟩
  -- (8.21)
  refine (weighted_of_interpolation hM W G G₀ (γf F s) k y (12 * (1 + Cw) *
    ((ht ^ 2) ^ (1 - (multiIndexAbs k : ℝ) / ordOf F) * (h ^ 2) ^ ((multiIndexAbs k : ℝ) / ordOf F))) (g₀ y).im
    (congrArg Complex.im (hsolve.2 y))
    (fun G' hG' o => hinterp G' hG' y _ (isUnitVec_single o))).trans_eq ?_
  ring

end QD.Weighted
