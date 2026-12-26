module

public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Trace
public import QD.Statements.M3.M3Ward
public import QD.Statements.M3.M3Drift
public import QD.Proofs.M3Drift.Bounds

/-!
# Proof of Lemma 7.5

The bounds for one orientation are `QD.M3Drift.drift_bounds`; here its hypotheses are read from Lemma 7.2 and Lemma 7.3
and the constants are chosen.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M3Drift

lemma isWalk_walkMatrix {c : Cond} {Λ : Finset (Fin 3 → ℤ)} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    IsWalk (walkMatrix c Λ) where
  nonneg := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  symm := QD.Lib.Walk.walkMatrix_symm
  row := QD.Lib.Walk.walkMatrix_row_sum
  near := walk_near c
  off _ _ _ := ⟨c, fun x y h => by
    unfold walkMatrix
    rw [ite_eq_right h]⟩

/-- `h ≥ 1` implies `τh² ≤ 1`. -/
lemma mul_heightLength_sq_le {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) (h : 1 ≤ heightLength τ η) :
    τ * heightLength τ η ^ 2 ≤ 1 := by
  have hpos : 0 < τ + η := by
    refine lt_of_le_of_ne (add_nonneg hτ hη) fun h0 => ?_
    rw [heightLength, ← h0, Real.zero_rpow (by norm_num)] at h
    exact absurd h (by norm_num)
  have e : heightLength τ η ^ 2 = (τ + η)⁻¹ := by
    rw [heightLength, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num [Real.rpow_neg_one]
  rw [e, ← div_eq_mul_inv, div_le_one hpos]
  linarith

/-- The constant of the conclusion. -/
noncomputable def constFinal (Cq Cw Ct : ℝ) : ℝ :=
  2 * Cq ^ 3 * constUpsilon Cq Cw Ct + constUpsilon Cq Cw Ct

end QD.M3Drift

open QD QD.M3Drift in
theorem QD.M3Drift.proof : QD.M2Ito.Stmt → QD.M3Trace.Stmt → QD.M3Ward.Stmt → QD.M3Drift.Stmt := by
  intro _ htrace hward cstar hcs hcs' a b ha hab hb
  obtain ⟨Cw, Lw, εw, hCw, hLw, hεw, Hw⟩ := hward cstar hcs hcs' a b ha hab hb
  obtain ⟨Ct, Lt, εt, hCt, -, hεt, Ht⟩ := htrace cstar hcs hcs' a b ha hab hb
  set C := constFinal 2 Cw Ct + Cw * constZero 2 Ct with hC
  have hz : ∀ q : ℝ, 0 < q → 0 < constZero q Ct := fun q hq => by
    unfold constZero
    positivity
  have hU : ∀ q : ℝ, 0 < q → 0 < constUpsilon q Cw Ct := fun q hq =>
    add_pos (hz q hq) (mul_pos hCw (hz 2 two_pos))
  have hF : ∀ q : ℝ, 0 < q → 0 < constFinal q Cw Ct := fun q hq => by
    have := hU q hq
    unfold constFinal
    positivity
  have hg0 : 0 ≤ Cw * constZero 2 Ct := (mul_pos hCw (hz 2 two_pos)).le
  have hC0 : 0 < C := add_pos_of_pos_of_nonneg (hF 2 two_pos) hg0
  refine ⟨C, max Lw Lt, min εw εt, hC0, le_max_of_le_left hLw, lt_min hεw hεt, fun Cq hCq => ?_⟩
  refine ⟨constFinal Cq Cw Ct, hF Cq hCq, ?_⟩
  intro ν₀ hν hν' L hL ε₂ hε hε' n Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 E η hE hη0 hη1 g hg υ hυ hυ1 S z G h m R
    hfourth hdata
  have hM0 : 0 < M := hM
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hS : IsWalk S := isWalk_walkMatrix hc0 hdeg
  have hL2 : 2 ≤ L := hLw.trans ((le_max_left _ _).trans hL)
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) hν.le
  have hh : 1 ≤ h := by
    have h1 : L / 2 ≤ h := hdata.2.1
    linarith
  have hτh : (1 - s) * h ^ 2 ≤ 1 := mul_heightLength_sq_le (by linarith) hη0 hh
  have W := Hw ν₀ hν hν' L ((le_max_left _ _).trans hL) ε₂ hε (hε'.trans (min_le_left _ _)) n Λ hΛ c hc hdeg M hM H'
    hH s hs0 hs1 E η hE hη0 hη1 g hg
  have T := Ht ν₀ hν hν' L ((le_max_right _ _).trans hL) ε₂ hε (hε'.trans (min_le_right _ _)) n Λ hΛ c hc hdeg M hM H'
    hH s hs0 hs1 E η hE hη0 hη1 g hg υ hυ hυ1 hfourth hdata
  obtain ⟨W1, W2, W3⟩ := W
  have W1' := (W1 R hR hdata.2.2.1 hdata.2.2.2.1).2
  have W2' := W2 hdata
  have W3' := W3 υ hfourth
  have hSnorm : ‖cplx S‖ ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hS.symm hS.nonneg hS.row
  have hadj : ∀ x y, ‖block Gᴴ x y‖ = ‖block G y x‖ := by
    intro x y
    rw [show block Gᴴ x y = (block G y x)ᴴ from rfl, Matrix.l2_opNorm_conjTranspose]
  have data : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ 𝒮 : Finset (Root Λ),
      Data S s 𝒮 G' υ h R Cw Ct := by
    intro G' hG' 𝒮
    obtain ⟨-, hsolve, hsums⟩ := W2' G' hG'
    obtain ⟨-, htr⟩ := T G' hG'
    have hrc : (∀ x, √(∑ y, ‖block G' x y‖ ^ 4) ≤ M * υ * h) ∧ ∀ y, √(∑ x, ‖block G' x y‖ ^ 4) ≤ M * υ * h := by
      rcases hG' with rfl | hG'
      · exact W3'
      · rw [Set.mem_singleton_iff.1 hG']
        refine ⟨fun x => ?_, fun y => ?_⟩
        · simp only [hadj]
          exact W3'.2 x
        · simp only [hadj]
          exact W3'.1 y
    refine
      { norm := (W1' G' hG').1
        left := fun x => ((W1' G' hG').2.1 x).1
        right := fun x => ((W1' G' hG').2.1 x).2
        row := hrc.1
        col := hrc.2
        solve := fun f => ?_
        rows := fun x => ?_
        trace := fun x => ?_ }
    · have h1 : ‖cplx S * traceSolve S s G'‖ ≤ 2 :=
        (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hSnorm hsolve (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      refine (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le _ f).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
    · exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (hsums x x)
    · rcases 𝒮.eq_empty_or_nonempty with h0 | ⟨r, hr⟩
      · have e : rootDirs M 𝒮 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ι hι
          simp [rootDirs, h0] at hι
        rw [e, Finset.sum_empty]
        exact sq_nonneg _
      · have h1 := (htr 𝒮 r hr).2.1 x
        rw [sum_rootDirs] at h1
        have h2 := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h1
        exact (Real.sqrt_le_left (by positivity)).1 h2
  -- the order-zero facts and the numerical comparisons
  have hpow : ∀ (A B : ℝ) (i j : ℕ), A ≤ B → 0 ≤ B → i ≤ j → A * R ^ i ≤ B * R ^ j := fun A B i j h1 h2 h3 =>
    mul_le_mul h1 (pow_le_pow_right₀ hR h3) (pow_nonneg (zero_le_one.trans hR) _) h2
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have h00 : multiIndexAbs (0 : Fin 3 → ℕ) ≤ 0 := by simp [multiIndexAbs]
  have hd : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, orbDisplaceNorm (fun _ => (1 : ℝ)) 0 Z = Z := by
    intro Z
    ext p q
    simp [Lib.orbDisplaceNorm_apply, displacementMonomial]
  have cU : ∀ q, 0 < q → constUpsilon q Cw Ct ≤ constFinal q Cw Ct := fun q hq =>
    le_add_of_nonneg_left (by
      have := hU q hq
      positivity)
  have c3 : ∀ q, 0 < q → 2 * q ^ 3 * constUpsilon q Cw Ct ≤ constFinal q Cw Ct := fun q hq =>
    le_add_of_nonneg_right (hU q hq).le
  have c3' : ∀ q, 0 < q → q ^ 3 * constUpsilon q Cw Ct ≤ constFinal q Cw Ct := fun q hq => by
    refine le_trans ?_ (c3 q hq)
    have := hU q hq
    exact mul_le_mul_of_nonneg_right (by linarith [pow_pos hq 3]) this.le
  have cC : constFinal 2 Cw Ct ≤ C := le_add_of_nonneg_right hg0
  have cg : Cw * constZero 2 Ct ≤ C := le_add_of_nonneg_left (hF 2 two_pos).le
  have gd : ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ 𝒮 : Finset (Root Λ), ∀ x,
      ‖QD.M3.traceDriftOn S s G' 𝒮 x‖ ≤ C * R ^ 140 * υ * h ^ 2 := by
    intro G' hG' 𝒮 x
    have hD := data G' hG' 𝒮
    have := (drift_bounds hS hM0 hD hs0 hs1 hυ.le hυ1 hh hτh hR hCw.le (by norm_num : (0 : ℝ) ≤ 2)
      (displacedHyp_zero hD hυ1 hh hR) 0 h00).2.1 x
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hpow _ _ 78 140 cg hC0.le (by norm_num)) hυ.le) (sq_nonneg _)
  refine ⟨fun G' hG' => ⟨(W2' G' hG').1, fun 𝒮 => ?_⟩, fun f γ qmax hdisp G' hG' 𝒮 k hk => ?_⟩
  · have hD := data G' hG' 𝒮
    have B := drift_bounds hS hM0 hD hs0 hs1 hυ.le hυ1 hh hτh hR hCw.le (by norm_num : (0 : ℝ) ≤ 2)
      (displacedHyp_zero hD hυ1 hh hR) 0 h00
    simp only [hd] at B
    obtain ⟨B1, -, B3, B4, B5⟩ := B
    refine ⟨?_, gd G' hG' 𝒮, ?_, fun x => ?_, fun x y => ?_⟩
    · exact B1.trans (mul_le_mul_of_nonneg_right
        (hpow _ _ 78 150 ((cU 2 two_pos).trans cC) hC0.le (by norm_num)) hυ.le)
    · refine B3.trans ?_
      rw [one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hpow _ _ 86 200 ((c3' 2 two_pos).trans cC) hC0.le (by norm_num)) hυ.le) (by positivity)
    · refine (B4 x).trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hpow _ _ 86 200 ((c3 2 two_pos).trans cC) hC0.le (by norm_num)) hυ.le) (by positivity)
    · exact (B5 x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hpow _ _ 86 200 ((c3' 2 two_pos).trans cC) hC0.le (by norm_num)) hυ.le) (sq_nonneg _))
  · have hf : 1 ≤ f := hdisp.2.2.2.1
    have hf0 : 0 ≤ f := zero_le_one.trans hf
    have hA : QD.M3.DisplacedHyp Cq R f υ h γ qmax G' := by
      rcases hG' with rfl | hG'
      · exact hdisp
      · rw [Set.mem_singleton_iff.1 hG']
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdisp
        refine ⟨h1, h2, h3, h4, h5, fun G'' hG'' => h6 G'' ?_⟩
        rw [Matrix.conjTranspose_conjTranspose] at hG''
        rcases hG'' with hG'' | hG''
        · exact Or.inr hG''
        · exact Or.inl (Set.mem_singleton_iff.1 hG'')
    obtain ⟨B1, -, B3, B4, B5⟩ := drift_bounds hS hM0 (data G' hG' 𝒮) hs0 hs1 hυ.le hυ1 hh hτh hR hCw.le hCq.le hA k hk
    have hF0 := (hF Cq hCq).le
    refine ⟨?_, gd G' hG' 𝒮, ?_, fun x => ?_, fun x y => ?_⟩
    · exact B1.trans (mul_le_mul_of_nonneg_right (hpow _ _ 78 150 (cU Cq hCq) hF0 (by norm_num)) hυ.le)
    · exact B3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hpow _ _ 86 200 (c3' Cq hCq) hF0 (by norm_num)) hυ.le) (sq_nonneg _)) (by positivity))
    · exact (B4 x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hpow _ _ 86 200 (c3 Cq hCq) hF0 (by norm_num)) hυ.le) hf0) (by positivity))
    · exact (B5 x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hpow _ _ 86 200 (c3' Cq hCq) hF0 (by norm_num)) hυ.le) (sq_nonneg _))
