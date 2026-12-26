module

public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.M1.TransferExistsClaim
public import QD.Lib.Approx
public import QD.Lib.RefInverse
public import QD.Lib.Walk

/-!
# Proof of `TransferExistsClaim`: existence of the transfer

§5.8. At a real energy `λ = 1`, so `K = (1 - sS)⁻¹` and `1 + τK(1 - S) = K((1 + τ) - S)`. Its
inverse `((1 + τ) - S)⁻¹(1 - sS) = s + τ²((1 + τ) - S)⁻¹` has norm at most `1`, which gives the transfer when
`τ‖X - K‖ < 1`. Along a continuous path, Lemma 5.13 gives `τ‖X - K‖ ≤ 1/4` before the first singularity, hence also at it.
-/

public section

open Set
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.TransferExistsClaim

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At the reference `K = (1 - sS)⁻¹`, `τ = 1 - s`, the smallness `τ‖X - K‖ < 1` gives that `1 + τX(1 - S)` is invertible. -/
lemma isUnit_transfer_of_near {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) (h1S : ‖1 - cplx S‖ ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hP : IsUnit ((1 : Matrix n n ℂ) - (s : ℂ) • cplx S)) (X : Matrix n n ℂ)
    (hX : (1 - s) * ‖X - ((1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹‖ < 1) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S))) := by
  set τ : ℝ := 1 - s with hτdef
  have hτ : 0 < τ := by rw [hτdef]; linarith
  set P : Matrix n n ℂ := 1 - (s : ℂ) • cplx S with hPdef
  set K : Matrix n n ℂ := P⁻¹ with hKdef
  have ha : ‖((1 + τ : ℝ) : ℂ)‖ = 1 + τ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hBu, hBn⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hS (by rw [ha]; linarith)
  rw [ha, add_sub_cancel_left] at hBn
  set B : Matrix n n ℂ := ((1 + τ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - cplx S with hBdef
  have hPd := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hBd := (Matrix.isUnit_iff_isUnit_det _).1 hBu
  have hPB : P + (τ : ℂ) • (1 - cplx S) = B := by
    rw [hPdef, hBdef, hτdef]
    push_cast
    module
  have hPs : P = (s : ℂ) • B + ((τ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [hPdef, hBdef, hτdef]
    push_cast
    module
  have hA : 1 + (τ : ℂ) • (K * (1 - cplx S)) = K * B := by
    rw [← hPB, Matrix.mul_add, hKdef, Matrix.nonsing_inv_mul _ hPd, Matrix.mul_smul]
  have hLA : B⁻¹ * P * (K * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hKdef, Matrix.mul_nonsing_inv _ hPd, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hBd]
  have hLn : ‖B⁻¹ * P‖ ≤ 1 := by
    have e : B⁻¹ * P = (s : ℂ) • (1 : Matrix n n ℂ) + ((τ ^ 2 : ℝ) : ℂ) • B⁻¹ := by
      rw [hPs, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hBd, Matrix.mul_one]
    have h1 : ‖(s : ℂ) • (1 : Matrix n n ℂ)‖ ≤ s := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact (mul_le_mul_of_nonneg_left QD.Lib.Approx.norm_one_le hs0).trans_eq (mul_one _)
    have h2 : ‖((τ ^ 2 : ℝ) : ℂ) • B⁻¹‖ ≤ τ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul_of_nonneg_left hBn (sq_nonneg _)).trans_eq ?_
      field_simp
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [hτdef]
    ring
  set F : Matrix n n ℂ := (τ : ℂ) • ((X - K) * (1 - cplx S)) with hF
  have hFn : ‖F‖ ≤ τ * ‖X - K‖ := by
    rw [hF, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hτ.le
    exact (mul_le_mul_of_nonneg_left h1S (norm_nonneg _)).trans_eq (mul_one _)
  have hsplit : 1 + (τ : ℂ) • (X * (1 - cplx S)) = K * B + F := by
    rw [← hA, hF, Matrix.sub_mul, smul_sub]
    abel
  have hsmall : ‖-(B⁻¹ * P * F)‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans ?_) (hFn.trans_lt hX)
    exact (mul_le_mul_of_nonneg_right hLn (norm_nonneg _)).trans_eq (one_mul _)
  have hu : IsUnit (B⁻¹ * P * (1 + (τ : ℂ) • (X * (1 - cplx S)))) := by
    rw [hsplit, Matrix.mul_add, hLA, ← sub_neg_eq_add]
    exact isUnit_one_sub_of_norm_lt_one hsmall
  exact isUnit_of_mul_isUnit_right hu

/-- Under (C3), `‖S‖ ≤ 1` and `‖1 - S‖ ≤ 1`. -/
lemma walk_norms {cstar : ℝ} (hc0 : 0 < cstar) {Λ : Finset (Fin 3 → ℤ)} {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    ‖cplx (walkMatrix c Λ)‖ ≤ 1 ∧ ‖1 - cplx (walkMatrix c Λ)‖ ≤ 1 := by
  obtain ⟨B, hB, hBn, hSn, -⟩ :=
    QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg
  refine ⟨hSn, ?_⟩
  have e : 1 - cplx (walkMatrix c Λ) = (2⁻¹ : ℂ) • (1 - B) := by
    rw [hB]
    module
  rw [e, norm_smul, norm_inv, Complex.norm_two]
  have h1 := (norm_sub_le (1 : Matrix Λ Λ ℂ) B).trans (add_le_add QD.Lib.Approx.norm_one_le hBn)
  linarith

theorem proof : QD.M1Recover.Stmt → QD.WalkScalarClaim.Stmt → QD.TransferExistsClaim.Stmt := by
  intro hRec hScal
  refine ⟨?_, ?_⟩
  · intro cstar hc0 hc1 Λ hΛ c hc hdeg E hE1 hE2 s hs0 hs1 S τ m K
    obtain ⟨_, _, -, -, -, htwo⟩ := hScal E E hE1 le_rfl hE2
    have h2 := (htwo E E 0 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ le_rfl zero_le_one true false s hs0 hs1.le).2.1
      cstar hc0 hc1 Λ hΛ c hc hdeg
    simp only [lt_irrefl, ite_false, ite_true, Bool.false_eq_true] at h2
    have hunit : IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) :=
      (h2.2.2.1 (by linarith)).1
    have h1S : (1 - cplx S).PosSemidef := h2.2.1
    have hlam : walkLambda m (conj m) = 1 := QD.Lib.RefInverse.walkLambda_opp (by nlinarith)
    set P : Matrix Λ Λ ℂ := 1 - (s : ℂ) • cplx S with hPdef
    have hP : IsUnit P := by rwa [hlam, one_smul] at hunit
    have hK : K = P⁻¹ := by
      change (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)⁻¹ = P⁻¹
      rw [hlam, one_smul]
    have hPd := (Matrix.isUnit_iff_isUnit_det _).1 hP
    have hKP : K * P = 1 := by rw [hK, Matrix.nonsing_inv_mul _ hPd]
    have hPK : P * K = 1 := by rw [hK, Matrix.mul_nonsing_inv _ hPd]
    have hid : 1 + (τ : ℂ) • (K * (1 - cplx S)) = K * (1 - cplx S + (τ : ℂ) • 1) := by
      have e : 1 - cplx S + (τ : ℂ) • 1 = P + (τ : ℂ) • (1 - cplx S) := by
        simp only [hPdef, τ]
        push_cast
        module
      rw [e, Matrix.mul_add, hKP, Matrix.mul_smul]
    refine ⟨hunit, hid, ?_, fun X hX => ?_⟩
    · have hτ0 : 0 ≤ τ := sub_nonneg.2 hs1.le
      set M : Matrix Λ Λ ℂ := (1 - cplx S) * P with hMdef
      have hM : M.PosSemidef := by
        have e : M = (s : ℂ) • ((1 - cplx S).conjTranspose * (1 - cplx S)) + (τ : ℂ) • (1 - cplx S) := by
          have e' : P = (s : ℂ) • (1 - cplx S) + (τ : ℂ) • 1 := by
            simp only [hPdef, τ]
            push_cast
            module
          rw [hMdef, h1S.isHermitian.eq, e', Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
        rw [e]
        exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.2 hs0)).add
          (h1S.smul (Complex.zero_le_real.2 hτ0))
      have hPh : P.IsHermitian := by
        have e : P = 1 - (s : ℂ) • (1 - (1 - cplx S)) := by rw [sub_sub_cancel]
        rw [e]
        refine Matrix.isHermitian_one.sub ?_
        refine (Matrix.isHermitian_one.sub h1S.isHermitian).smul ?_
        exact Complex.conj_ofReal s
      have hKh : K.conjTranspose = K := by rw [hK]; exact hPh.inv.eq
      have e : 1 + (τ : ℂ) • (K * (1 - cplx S)) - 1 = (τ : ℂ) • (K.conjTranspose * M * K) := by
        rw [add_sub_cancel_left, hKh, hMdef, Matrix.mul_assoc K, Matrix.mul_assoc (1 - cplx S), hPK, Matrix.mul_one]
      rw [e]
      exact (hM.conjTranspose_mul_mul_same K).smul (Complex.zero_le_real.2 hτ0)
    · obtain ⟨hSn, h1n⟩ := walk_norms (Λ := Λ) hc0 hc hdeg
      refine isUnit_transfer_of_near hSn h1n hs0 hs1 hP X ?_
      rw [← hK]
      exact hX
  · intro cstar hc0 hc1
    obtain ⟨c₀, C, hc₀, hC, hR⟩ := hRec cstar hc0 hc1
    refine ⟨min c₀ (1 / (4 * C)), lt_min hc₀ (by positivity), ?_⟩
    intro Λ hΛ c hc hdeg 𝒢 E hE1 hE2 sp vp Xp hsp _ hXp S vs Defined T hpath h0 hcond t ht
    by_contra hnd
    obtain ⟨hSn, h1n⟩ := walk_norms (Λ := Λ) hc0 hc hdeg
    set m : ℂ := mscBoundary E with hm
    have hlam : walkLambda m (conj m) = 1 := QD.Lib.RefInverse.walkLambda_opp (by nlinarith)
    set P : ℝ → Matrix Λ Λ ℂ := fun u => 1 - (sp u : ℂ) • cplx S with hPdef
    have hP : ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (P u) := by
      intro u hu
      obtain ⟨hs0, hs1, -⟩ := hpath u hu
      have h1 : ‖(sp u : ℂ) • cplx S‖ ≤ sp u := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
        exact (mul_le_mul_of_nonneg_left hSn hs0).trans_eq (mul_one _)
      have h2 := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) h1 (by rwa [norm_one])).1
      rwa [one_smul] at h2
    set N : ℝ → Matrix Λ Λ ℂ := fun u => 1 + ((1 - sp u : ℝ) : ℂ) • (cplx (Xp u) * (1 - cplx S)) with hNdef
    have hdef : ∀ u, Defined u ↔ (N u).det ≠ 0 := fun u =>
      (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
    have hsc : ContinuousOn (fun u => ((sp u : ℝ) : ℂ)) (Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn hsp
    have hτc : ContinuousOn (fun u => ((1 - sp u : ℝ) : ℂ)) (Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hsp)
    have hXc : ContinuousOn (fun u => cplx (Xp u)) (Icc 0 1) :=
      (continuous_id.matrix_map Complex.continuous_ofReal).comp_continuousOn hXp
    have hNc : ContinuousOn N (Icc 0 1) :=
      continuousOn_const.add (hτc.smul (hXc.mul continuousOn_const))
    set bad : Set ℝ := Icc 0 1 ∩ (fun u => (N u).det) ⁻¹' {0} with hbad
    have hbadc : IsCompact bad := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact ((continuous_id.matrix_det).comp_continuousOn hNc).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    have htbad : t ∈ bad := ⟨ht, not_not.1 ((hdef t).not.1 hnd)⟩
    have h1bad : sInf bad ∈ bad := hbadc.sInf_mem ⟨t, htbad⟩
    set t₁ := sInf bad with ht₁
    have ht₁0 : 0 < t₁ := by
      refine h1bad.1.1.lt_of_ne fun h => ?_
      exact (hdef 0).1 h0 (h ▸ h1bad.2)
    set f : ℝ → ℝ := fun u => (1 - sp u) * ‖cplx (Xp u) - (P u)⁻¹‖ with hfdef
    have hKc : ContinuousOn (fun u => (P u)⁻¹) (Icc 0 1) := by
      intro u hu
      have hPc : ContinuousOn P (Icc 0 1) := continuousOn_const.sub (hsc.smul continuousOn_const)
      have hd : (P u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (hP u hu)).ne_zero
      have hinv : ContinuousAt Inv.inv (P u) := by
        refine continuousAt_matrix_inv _ ?_
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hd
      exact hinv.comp_continuousWithinAt (hPc u hu)
    have hfc : ContinuousOn f (Icc 0 1) := (continuousOn_const.sub hsp).mul (hXc.sub hKc).norm
    have hbefore : ∀ u ∈ Ico 0 t₁, f u ≤ 1 / 4 := by
      intro u hu
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans h1bad.1.2⟩
      have huD : Defined u := by
        refine (hdef u).2 fun h => ?_
        exact (csInf_le hbadc.bddBelow ⟨huI, h⟩).not_gt hu.2
      obtain ⟨hs0, hs1, hv, hX0, hward⟩ := hpath u huI
      have hcu := hcond u huI huD
      have h3 := (hR Λ hΛ c hc hdeg 𝒢 E hE1 hE2 (sp u) hs0 hs1 (vp u) (Xp u) hv hX0 hward huD
        (hcu.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).2.2.1
      have h4 := (le_self_add.trans h3).trans (mul_le_mul_right hcu _)
      rw [← ENNReal.ofReal_mul hC.le] at h4
      have h5 : C * min c₀ (1 / (4 * C)) ≤ 1 / 4 := by
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
        field_simp
      have h6 := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).1
        (h4.trans (ENNReal.ofReal_le_ofReal h5))
      have hKu : walkKernel S (sp u) m (conj m) = (P u)⁻¹ := by rw [walkKernel, hlam, one_smul]
      change (1 - sp u) * ‖cplx (Xp u) - walkKernel S (sp u) m (conj m)‖ ≤ 1 / 4 at h6
      rwa [hKu] at h6
    have hat : f t₁ ≤ 1 / 4 := by
      have hcl : closure (Ico 0 t₁) = Icc 0 t₁ := closure_Ico ht₁0.ne
      refine le_on_closure hbefore ?_ continuousOn_const (by rw [hcl]; exact ⟨ht₁0.le, le_rfl⟩)
      rw [hcl]
      exact hfc.mono (Icc_subset_Icc_right h1bad.1.2)
    obtain ⟨hs0, hs1, -⟩ := hpath t₁ h1bad.1
    exact (hdef t₁).1 (isUnit_transfer_of_near hSn h1n hs0 hs1 (hP t₁ h1bad.1) _
      (hat.trans_lt (by norm_num))) h1bad.2

end QD.TransferExistsClaim
