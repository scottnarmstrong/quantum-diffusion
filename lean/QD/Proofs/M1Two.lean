module

public import QD.Statements.M1.M1Two
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.M1Segment
public import QD.Statements.M1.M1Variational
public import QD.Statements.M1.Continuation
public import QD.Statements.M1.FormsCompareClaim
public import QD.Lib.CellAverage
public import QD.Lib.Cplx
public import QD.Lib.EnergyForm
public import QD.Lib.Eigenbasis
public import QD.Lib.MatrixBasics
public import QD.Lib.RelNorm
public import QD.Lib.Transforms
public import QD.Lib.Walk

/-!
# Proof of Lemma 5.14

Lemma 5.10 with `Φ = 𝒞_τ`, `Ψ = TᵗT`, `Φ_* = ℰ_τ`; the identity (5.37)
gives `Φ 𝒲⁻¹ Ψ = 𝒞_τ'`; comparison with the reference bounds `𝒞_τ'`; (5.47) at `τ'` gives the third bound.

The segment lemma is used at `E₁ = E₂ = η = 0`: with `Φ_* = ℰ_τ` its conclusion depends on the energies only through `Δ = 0`, so
its constants give the uniformity in the energy of the statement.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace QD.M1Two

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A relative norm bound for a form of norm at most one bounds the operator norm. -/
lemma norm_le_of_relNorm {Φ Y : Matrix n n ℂ} {C : ℝ} (hΦ : ‖Φ‖ ≤ 1) (hC : 0 ≤ C) (h : relNorm Φ Y ≤ ENNReal.ofReal C) :
    ‖Y‖ ≤ C := by
  refine QD.Lib.norm_le_of_dot hC fun f w => ?_
  have hform : ∀ g : n → ℂ, √((star g ⬝ᵥ (Φ *ᵥ g)).re) ≤ QD.Lib.nv g := by
    intro g
    have h0 : 0 ≤ QD.Lib.nv g := norm_nonneg _
    rw [Real.sqrt_le_left h0]
    refine (Complex.re_le_norm _).trans ((QD.Lib.dot_le Φ g g).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h0 hΦ) h0
  set a := ENNReal.ofReal √((star f ⬝ᵥ (Φ *ᵥ f)).re) with ha
  set b := ENNReal.ofReal √((star w ⬝ᵥ (Φ *ᵥ w)).re) with hb
  have key : ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ ≤ relNorm Φ Y * (a * b) := by
    have hne : relNorm Φ Y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    by_cases hab : a * b = 0
    · obtain ⟨c, hc, -⟩ := sInf_lt_iff.1 (lt_top_iff_ne_top.2 hne)
      have := hc f w
      rw [← ha, ← hb, mul_assoc, hab, mul_zero] at this
      exact this.trans zero_le
    · have habt : a * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      rw [← ENNReal.div_le_iff_le_mul (Or.inl hab) (Or.inl habt)]
      refine le_sInf fun c hc => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hab) (Or.inl habt), ← mul_assoc]
      exact hc f w
  have hfin : ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ ≤ ENNReal.ofReal (C * QD.Lib.nv f * QD.Lib.nv w) := by
    refine key.trans ?_
    rw [mul_assoc C, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (show 0 ≤ QD.Lib.nv f from norm_nonneg _)]
    exact mul_le_mul' h (mul_le_mul' (ENNReal.ofReal_le_ofReal (hform f)) (ENNReal.ofReal_le_ofReal (hform w)))
  rw [← ofReal_norm] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))).1 hfin

/-- The energy form `ℰ_{τ,0}` of a form `1 - S ⪰ 0` has norm at most one. -/
lemma norm_energyForm_le {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    ‖energyForm S τ 0‖ ≤ 1 := by
  have h := (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 (show 0 < 0 + τ by linarith)).2
  unfold energyForm
  rw [h]
  refine norm_cfc_le zero_le_one fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)]
  linarith

/-- The identity matrix has norm at most one. -/
lemma norm_one_le' : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one]
  exact QD.Lib.norm_diagonal_le zero_le_one fun _ => by simp

/-- A matrix within `1/4` of the identity: bounds for it and for its inverse. -/
lemma near_one_bounds {T : Matrix n n ℂ} (hT : IsUnit T) (h : ‖T - 1‖ ≤ 1 / 4) : ‖T‖ ≤ 5 / 4 ∧ ‖T⁻¹‖ ≤ 2 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := norm_one_le'
  constructor
  · have : ‖T‖ ≤ ‖T - 1‖ + ‖(1 : Matrix n n ℂ)‖ := by
      simpa using norm_add_le (T - 1) 1
    linarith
  · have e : T⁻¹ = 1 - (T - 1) * T⁻¹ := by
      rw [sub_mul, one_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT)]
      abel
    have h2 : ‖T⁻¹‖ ≤ 1 + 1 / 4 * ‖T⁻¹‖ := by
      calc ‖T⁻¹‖ = ‖1 - (T - 1) * T⁻¹‖ := congrArg _ e
        _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖(T - 1) * T⁻¹‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 4 * ‖T⁻¹‖ := add_le_add h1 (QD.Lib.norm_mul_le_of h le_rfl)
    linarith

/-- `Φ 𝒲⁻¹ Ψ = Tᵗ F (ι + (1 - ι) F)⁻¹ T` for `Φ = Tᵗ F T` and `Ψ = Tᵗ T`. -/
lemma segment_fraction {T F : Matrix n n ℂ} (hT : IsUnit T) (ι : ℝ) :
    comparisonC T F * (interpW ι (comparisonC T F) (Tᵀ * T))⁻¹ * (Tᵀ * T) =
      comparisonC T (F * ((ι : ℂ) • 1 + ((1 - ι : ℝ) : ℂ) • F)⁻¹) := by
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hdt : IsUnit Tᵀ.det := by rwa [Matrix.det_transpose]
  set M := (ι : ℂ) • (1 : Matrix n n ℂ) + ((1 - ι : ℝ) : ℂ) • F with hM
  have hW : interpW ι (comparisonC T F) (Tᵀ * T) = Tᵀ * M * T := by
    simp only [interpW, comparisonC, hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hW, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [comparisonC, Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd, Matrix.nonsing_inv_mul_cancel_left _ _ hdt]

/-- The transfer matrix between the two transforms: `F = T^{-t} (Tᵗ F T) T⁻¹`. -/
lemma eq_conj_comparisonC {T F : Matrix n n ℂ} (hT : IsUnit T) : F = (T⁻¹)ᵀ * comparisonC T F * T⁻¹ := by
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hdt : IsUnit Tᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_nonsing_inv]
  simp only [comparisonC, Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hdt]

/-- Difference of the transfer matrices from the difference of the comparison matrices and of the transforms. -/
lemma norm_conj_sub_le {T T' C C' : Matrix n n ℂ} (hT : IsUnit T) (hT' : IsUnit T') (h : ‖T - 1‖ ≤ 1 / 4)
    (h' : ‖T' - 1‖ ≤ 1 / 4) {a b : ℝ} (hC : ‖C - C'‖ ≤ a) (hC' : ‖C'‖ ≤ b) :
    ‖(T⁻¹)ᵀ * C * T⁻¹ - (T'⁻¹)ᵀ * C' * T'⁻¹‖ ≤ 4 * a + 16 * b * ‖T - T'‖ := by
  have hi := (near_one_bounds hT h).2
  have hi' := (near_one_bounds hT' h').2
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hd' : IsUnit T'.det := (Matrix.isUnit_iff_isUnit_det _).1 hT'
  have hinv : ‖T⁻¹ - T'⁻¹‖ ≤ 4 * ‖T - T'‖ := by
    have e : T⁻¹ - T'⁻¹ = T⁻¹ * (T' - T) * T'⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hd', Matrix.nonsing_inv_mul _ hd,
        Matrix.one_mul]
    rw [e]
    have := QD.Lib.norm_mul_le_of (QD.Lib.norm_mul_le_of hi (le_of_eq (norm_sub_rev T' T))) hi'
    linarith
  have htr : ∀ A : Matrix n n ℂ, ∀ c : ℝ, ‖A‖ ≤ c → ‖Aᵀ‖ ≤ c := fun A _ hA =>
    (QD.Lib.MatrixBasics.norm_transpose_le_self A).trans hA
  have hsub : ‖(T⁻¹)ᵀ - (T'⁻¹)ᵀ‖ ≤ 4 * ‖T - T'‖ := by
    rw [← Matrix.transpose_sub]
    exact htr _ _ hinv
  have e : (T⁻¹)ᵀ * C * T⁻¹ - (T'⁻¹)ᵀ * C' * T'⁻¹ =
      (T⁻¹)ᵀ * (C - C') * T⁻¹ + ((T⁻¹)ᵀ - (T'⁻¹)ᵀ) * C' * T⁻¹ + (T'⁻¹)ᵀ * C' * (T⁻¹ - T'⁻¹) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e]
  have t1 := QD.Lib.norm_mul_le_of (QD.Lib.norm_mul_le_of (htr _ _ hi) hC) hi
  have t2 := QD.Lib.norm_mul_le_of (QD.Lib.norm_mul_le_of hsub hC') hi
  have t3 := QD.Lib.norm_mul_le_of (QD.Lib.norm_mul_le_of (htr _ _ hi') hC') hinv
  refine (norm_add₃_le).trans ((add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_))
  ring

theorem proof : QD.M1Recover.Stmt → QD.M1Segment.Stmt → QD.M1Variational.Stmt → QD.Continuation.Stmt →
    QD.FormsCompareClaim.Stmt → QD.M1Two.Stmt := by
  intro hrec hseg _ hcont hforms cstar hc0 hc1
  obtain ⟨cr, Cr, hcr, hCr, Hr⟩ := hrec cstar hc0 hc1
  obtain ⟨cs, Cs, hcs, hCs, Hs⟩ := hseg cstar hc0 hc1 0 0 (by norm_num) le_rfl (by norm_num)
  obtain ⟨Cf, hCf, Hf⟩ := hforms cstar hc0 hc1
  set c₀ : ℝ := min cr (min (cs / (3 + Cr)) (1 / 4)) with hc₀
  have hc₀pos : 0 < c₀ := lt_min hcr (lt_min (div_pos hcs (by linarith)) (by norm_num))
  have hc₀r : c₀ ≤ cr := min_le_left _ _
  have hc₀s : (3 + Cr) * c₀ ≤ cs := by
    have : c₀ ≤ cs / (3 + Cr) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hc₀4 : c₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₀, 24 * Cs + 16 * (Cs * cs) + 16 + Cf, hc₀pos, by positivity, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E hE1 hE2 s s' hs hss hs' v v' X X' S 𝒬 vs τ τ' RealPair hP hP' vc vc' T Tt Tn Tn' Y Y' F F'
  have hτ : 0 < τ := by
    change 0 < 1 - s
    linarith
  have hτ' : 0 < τ' := by
    change 0 < 1 - s'
    linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hL : (1 - cplx S).PosSemidef := by
    obtain ⟨-, -, -, -, -, h, -⟩ := QD.Lib.Walk.walkMatrix_facts hc' hdeg
    exact h
  set ι : ℝ := τ' / τ with hι
  set ℰ := energyForm S τ 0 with hℰ
  set ℰ' := energyForm S τ' 0 with hℰ'
  have hℰ'n : ‖ℰ'‖ ≤ 1 := norm_energyForm_le hL hτ'
  -- the segment lemma with the reference `ℰ_τ`
  have Hseg := Hs Λ hΛ c hc hdeg 0 0 0 (by simp) (by simp) le_rfl zero_le_one s s' hs (by linarith) hss hs'.le
  dsimp only at Hseg
  have hΔ : specGap ⟨0, 0⟩ ⟨0, -0⟩ = 0 := by
    rw [neg_zero]
    simp [specGap]
  rw [hΔ, norm_zero] at Hseg
  replace Hseg := Hseg (by rw [zero_add]; exact hτ') false
  simp only [Bool.false_eq_true, ite_false] at Hseg
  obtain ⟨-, hℰΥ, -, hLip⟩ := Hseg
  -- the facts for one pair
  have one : ∀ (w : Λ → ℝ) (Z : Matrix Λ Λ ℝ), RealPair w Z →
      let Tw := transformT 𝒬 τ 0 vs fun x => (w x : ℂ)
      let Fw := transfer S τ (cplx Z)
      let Yw := continuation S (s' - s) (cplx Z)
      IsUnit Tw ∧ ‖Tw - 1‖ ≤ 1 / 4 ∧ (∀ x y, (Tw x y).im = 0) ∧ transformT 𝒬 τ' 0 vs (fun x => (w x : ℂ)) = Tw ∧
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx Z * cplx S)) ∧ IsUnit (1 + (τ' : ℂ) • (Yw * (1 - cplx S))) ∧
        transfer S τ' Yw = Fw * ((ι : ℂ) • 1 + ((1 - ι : ℝ) : ℂ) • Fw)⁻¹ ∧
        ‖Twᵀ * Tw - 1‖ ≤ 3 * ‖Tw - 1‖ ∧ relNorm ℰ (comparisonC Tw Fw - ℰ) ≤ ENNReal.ofReal (Cr * c₀) ∧
        ENNReal.ofReal ‖Twᵀ * Tw - 1‖ + relNorm ℰ (comparisonC Tw Fw - ℰ) ≤ ENNReal.ofReal cs := by
    intro w Z hZ Tw Fw Yw
    obtain ⟨hw, hZ0, hWard, hU, hsmall⟩ := hZ
    have hsm : relError S τ Tw (cplx Z) + ENNReal.ofReal (matOpNorm (Tw - 1)) ≤ ENNReal.ofReal c₀ := hsmall
    have hd : ‖Tw - 1‖ ≤ c₀ := (ENNReal.ofReal_le_ofReal_iff hc₀pos.le).1 (le_add_self.trans hsm)
    have hε : relError S τ Tw (cplx Z) ≤ 1 :=
      (le_self_add.trans hsm).trans (ENNReal.ofReal_le_one.2 (by linarith))
    obtain ⟨hTu, -, hrecb, -⟩ := Hr Λ hΛ c hc hdeg 𝒢 E hE1 hE2 s hs (by linarith) w Z hw hZ0 hWard hU
      (hsm.trans (ENNReal.ofReal_le_ofReal hc₀r))
    obtain ⟨hu1, hu2, -, htr, -⟩ := hcont.2 cstar hc0 hc1 Λ hΛ c hc hdeg 𝒢 E hE1 hE2 s s' hs hss hs' w Z hw hZ0 hWard
      hU hε
    have hT4 : ‖Tw - 1‖ ≤ 1 / 4 := hd.trans hc₀4
    have hTn : transformT 𝒬 τ' 0 vs (fun x => (w x : ℂ)) = Tw := by
      have h1 : ∀ t : ℝ, t ≠ 0 → (t : ℂ) / (0 + (t : ℂ) * vs) = vs⁻¹ := by
        intro t ht
        rw [zero_add, div_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ht)]
      simp only [Tw, transformT, h1 τ hτ.ne', h1 τ' hτ'.ne']
    have hPsi : ‖Twᵀ * Tw - 1‖ ≤ 3 * ‖Tw - 1‖ := by
      have e : Twᵀ * Tw - 1 = Twᵀ * (Tw - 1) + (Tw - 1)ᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one]
        abel
      have h54 := (QD.Lib.MatrixBasics.norm_transpose_le_self Tw).trans (near_one_bounds hTu hT4).1
      have t1 := QD.Lib.norm_mul_le_of h54 (le_refl ‖Tw - 1‖)
      have t2 := QD.Lib.MatrixBasics.norm_transpose_le_self (Tw - 1)
      have h0 := norm_nonneg (Tw - 1)
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have hrel : relNorm ℰ (comparisonC Tw Fw - ℰ) ≤ ENNReal.ofReal (Cr * c₀) := by
      rw [ENNReal.ofReal_mul hCr.le]
      exact (le_add_self.trans hrecb).trans (mul_le_mul' le_rfl hsm)
    refine ⟨hTu, hT4, fun x y => QD.Lib.Transforms.transformT_im 𝒢 τ _ w x y, hTn, hu1, hu2, htr, hPsi, hrel, ?_⟩
    refine (add_le_add (ENNReal.ofReal_le_ofReal (hPsi.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))) hrel).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hCr.le hc₀pos.le)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hTu, hT4, hTim, hTn, hu1, hu2, htr, hPsi, hrel, hnear⟩ := one v X hP
  obtain ⟨hTu', hT4', hTim', hTn', hu1', hu2', htr', hPsi', hrel', hnear'⟩ := one v' X' hP'
  change IsUnit T at hTu
  change ‖T - 1‖ ≤ 1 / 4 at hT4
  change ∀ x y, (T x y).im = 0 at hTim
  change Tn = T at hTn
  change IsUnit Tt at hTu'
  change ‖Tt - 1‖ ≤ 1 / 4 at hT4'
  change ∀ x y, (Tt x y).im = 0 at hTim'
  change Tn' = Tt at hTn'
  refine ⟨hu1, hu1', hu2, hu2', ?_⟩
  set Φ := comparisonC T (transfer S τ (cplx X)) with hΦ
  set Φ' := comparisonC Tt (transfer S τ (cplx X')) with hΦ'
  change relNorm ℰ (Φ - ℰ) ≤ _ at hrel
  change relNorm ℰ (Φ' - ℰ) ≤ _ at hrel'
  change ENNReal.ofReal ‖Tᵀ * T - 1‖ + relNorm ℰ (Φ - ℰ) ≤ _ at hnear
  change ENNReal.ofReal ‖Ttᵀ * Tt - 1‖ + relNorm ℰ (Φ' - ℰ) ≤ _ at hnear'
  have hC1 : Φ * (interpW ι Φ (Tᵀ * T))⁻¹ * (Tᵀ * T) = comparisonC T F := by
    have h := segment_fraction (F := transfer S τ (cplx X)) hTu ι
    rw [← htr] at h
    exact h
  have hC1' : Φ' * (interpW ι Φ' (Ttᵀ * Tt))⁻¹ * (Ttᵀ * Tt) = comparisonC Tt F' := by
    have h := segment_fraction (F := transfer S τ (cplx X')) hTu' ι
    rw [← htr'] at h
    exact h
  -- the finite distance `δ`
  set D : ℝ≥0∞ := relNorm ℰ (Φ - Φ') + ENNReal.ofReal (matOpNorm (T - Tt)) with hD
  have hDtop : D ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩
    have e : Φ - Φ' = (Φ - ℰ) + -(Φ' - ℰ) := by abel
    rw [e]
    refine ne_top_of_le_ne_top ?_ (QD.Lib.RelNorm.relNorm_add_le _ _ _)
    rw [QD.Lib.MatrixBasics.relNorm_neg]
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrel,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrel'⟩
  set δ : ℝ := D.toReal with hδ
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
  have hDδ : D = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hDtop).symm
  have hdT : ‖T - Tt‖ ≤ δ := by
    have h : ENNReal.ofReal ‖T - Tt‖ ≤ D := le_add_self
    rw [hDδ] at h
    exact (ENNReal.ofReal_le_ofReal_iff hδ0).1 h
  have hdΦ : relNorm ℰ (Φ - Φ') ≤ ENNReal.ofReal δ := hDδ ▸ le_self_add
  have hdΨ : ‖Tᵀ * T - Ttᵀ * Tt‖ ≤ 3 * δ := by
    have e : Tᵀ * T - Ttᵀ * Tt = Tᵀ * (T - Tt) + (T - Tt)ᵀ * Tt := by
      rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]
      abel
    have h54 := (QD.Lib.MatrixBasics.norm_transpose_le_self T).trans (near_one_bounds hTu hT4).1
    have t1 := QD.Lib.norm_mul_le_of h54 hdT
    have t2 := QD.Lib.norm_mul_le_of ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hdT)
      (near_one_bounds hTu' hT4').1
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  -- first bound
  have b1 : relNorm ℰ' (comparisonC T F - comparisonC Tt F') ≤ ENNReal.ofReal (4 * Cs * δ) := by
    have h := hLip Φ (Tᵀ * T) Φ' (Ttᵀ * Tt) hnear hnear'
    rw [hC1, hC1'] at h
    refine h.trans ((mul_le_mul' le_rfl (add_le_add hdΦ (ENNReal.ofReal_le_ofReal hdΨ))).trans ?_)
    rw [← ENNReal.ofReal_add hδ0 (by positivity), ← ENNReal.ofReal_mul hCs.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- comparison with the reference
  have bref : ‖comparisonC Tt F'‖ ≤ Cs * cs + 1 := by
    have h0 : relNorm ℰ (ℰ - ℰ) = 0 := by
      rw [sub_self, QD.Lib.Transforms.relNorm_zero]
    have hnear0 : ENNReal.ofReal (matOpNorm ((1 : Matrix Λ Λ ℂ) - 1)) + relNorm ℰ (ℰ - ℰ) ≤ ENNReal.ofReal cs := by
      rw [h0, sub_self]
      simp [matOpNorm]
    have h := hLip Φ' (Ttᵀ * Tt) ℰ 1 hnear' hnear0
    have e : ℰ * (interpW ι ℰ 1)⁻¹ * 1 = ℰ' := by
      rw [Matrix.mul_one]
      exact hℰΥ.symm
    rw [hC1', e] at h
    have h' : relNorm ℰ' (comparisonC Tt F' - ℰ') ≤ ENNReal.ofReal (Cs * cs) := by
      rw [ENNReal.ofReal_mul hCs.le]
      refine h.trans (mul_le_mul' le_rfl ?_)
      rw [add_comm]
      exact hnear'
    have h2 := norm_le_of_relNorm hℰ'n (mul_nonneg hCs.le hcs.le) h'
    have h3 := norm_add_le (comparisonC Tt F' - ℰ') ℰ'
    rw [sub_add_cancel] at h3
    linarith
  -- second bound
  have b2 : ‖F - F'‖ ≤ (16 * Cs + 16 * (Cs * cs + 1)) * δ := by
    have h1 : ‖comparisonC T F - comparisonC Tt F'‖ ≤ 4 * Cs * δ :=
      norm_le_of_relNorm hℰ'n (by positivity) b1
    have h2 := norm_conj_sub_le hTu hTu' hT4 hT4' h1 bref
    rw [← eq_conj_comparisonC (F := F) hTu, ← eq_conj_comparisonC (F := F') hTu'] at h2
    have h3 : 16 * (Cs * cs + 1) * ‖T - Tt‖ ≤ 16 * (Cs * cs + 1) * δ :=
      mul_le_mul_of_nonneg_left hdT (by positivity)
    linarith
  -- third bound
  have b3 : relNorm ℰ' ((comparisonC T F - refU S τ' T) - (comparisonC Tt F' - refU S τ' Tt)) ≤
      ENNReal.ofReal (4 * Cs * δ + Cf * δ) := by
    have e : (comparisonC T F - refU S τ' T) - (comparisonC Tt F' - refU S τ' Tt) =
        (comparisonC T F - comparisonC Tt F') + -(refU S τ' T - refU S τ' Tt) := by abel
    obtain ⟨-, -, hU, -⟩ := Hf Λ hΛ c hc hdeg τ' hτ' T Tt hTim hTim' hT4 hT4'
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans (add_le_add b1 ?_)
    rw [QD.Lib.MatrixBasics.relNorm_neg]
    exact hU.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdT hCf.le))
  rw [hTn, hTn', hDδ, ← ENNReal.ofReal_mul (by positivity)]
  refine (add_le_add (add_le_add b1 (ENNReal.ofReal_le_ofReal b2)) b3).trans ?_
  have h12 : 0 ≤ (16 * Cs + 16 * (Cs * cs + 1)) * δ := by positivity
  rw [← ENNReal.ofReal_add (by positivity) h12, ← ENNReal.ofReal_add (add_nonneg (by positivity) h12) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end QD.M1Two
