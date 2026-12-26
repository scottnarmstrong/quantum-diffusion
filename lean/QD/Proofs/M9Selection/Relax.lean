module

public import QD.Defs.M9.Event
public import QD.Defs.M6.Initial
public import QD.Defs.M3.Band
public import QD.Lib.DistChain
public import QD.Lib.ExcessLipschitz
public import QD.Lib.ImaginaryTools
public import QD.Lib.MatrixBasics
public import QD.Lib.OrbitalNorms
public import QD.Lib.Walk

/-!
# Lemma 14.6: passing from the strict inequalities to the relaxed ones

"After subtraction we have changed the strict input by at most `J_-^{-B₀}`. Proposition 12.3 bounds the changes in the initial
estimates and in the deterministic transfer matrix by `C J_-^{-100}`. For the
additional boxes, the quantities of (G2) are functions of the diagonal blocks. … each block `G_{xx}` changes by at most
`C J_-^{-100}` in norm. Hence `gₓ` and `‖G_{xx}‖` change by at most `C J_-^{-100}`, and `(Im gₓ)^{-1}` by at most
`C J_-^{2ν₀-100}`, by the lower bounds on `Im gₓ` before and after the change. A root mean square on a box and an `L^{1000}` norm
of a positive part change by at most the largest change at a site. All these changes fit in the stated margins."
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate ENNReal

namespace QD.M9Selection

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The cells of a grid of level `ℓ` have diameter at most `3ℓ`. -/
lemma gridDiameter_le {ℓ : ℕ} {𝒢 : Finpartition Λ} (h : IsGridOfLevel ℓ Λ 𝒢) : M3.gridDiameter 𝒢 ≤ 3 * ℓ := by
  obtain ⟨a, n, -, P, hP, hparts⟩ := h
  refine Finset.sup_le fun Q hQ => Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
  rw [hparts, Finset.mem_image] at hQ
  obtain ⟨I, hI, rfl⟩ := hQ
  rw [Fintype.mem_piFinset] at hI hx hy
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨⟨u, v, he⟩, -, hc⟩ := hP i (I i) (hI i)
  have hx' := hx i
  have hy' := hy i
  rw [he, Finset.mem_Icc] at hx' hy'
  rw [he, Int.card_Icc] at hc
  omega

/-- A Hermitian matrix of norm at most `c` lies between `-c` and `c`. -/
lemma posSemidef_of_norm_le {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) {c : ℝ} (hc : 0 < c) (h : ‖D‖ ≤ c) :
    ((c : ℂ) • 1 - D).PosSemidef ∧ ((c : ℂ) • 1 + D).PosSemidef := by
  have hci : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc.le
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  set H : Matrix (Fin M) (Fin M) ℂ := ((c⁻¹ : ℝ) : ℂ) • D with hH
  have hHh : H.IsHermitian := IsSelfAdjoint.smul (Complex.conj_ofReal _) hD
  have hHn : ‖H‖ ≤ 1 := by
    rw [hH, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact h
  have e : (c : ℂ) • H = D := by
    rw [hH, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hcne, one_smul]
  obtain ⟨h1, h2⟩ := QD.Lib.Walk.posSemidef_one_add_sub hHh hHn
  refine ⟨?_, ?_⟩
  · have := h2.smul hci
    rwa [smul_sub, e] at this
  · have := h1.smul hci
    rwa [smul_add, e] at this

/-- The crude bounds survive a change by `e`, with the constant enlarged by the margin. -/
lemma crude_relax {Cpr q J R R' e : ℝ} {H H₂ G G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G)
    (h1 : |matOpNorm H₂ - matOpNorm H| ≤ e) (h3 : ∀ x y, matOpNorm (block (G₂ - G) x y) ≤ e * profile Cpr q J x.1 y.1)
    (h4 : ∀ x, matOpNorm (matImPart (block G₂ x x) - matImPart (block G x x)) ≤ e)
    (hp : ∀ x y : Λ, 0 ≤ profile Cpr q J x.1 y.1) (he : 0 < e) (hR : R + e ≤ R') (hRi : R'⁻¹ + e ≤ R⁻¹) :
    CrudeBoundsCore Cpr q J R' H₂ G₂ := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨?_, fun x => ?_, fun x y => ?_⟩
  · linarith [(abs_le.1 h1).2]
  · set A := matImPart (block G x x) with hA
    set A₂ := matImPart (block G₂ x x) with hA₂
    have hD : (A₂ - A).IsHermitian :=
      (QD.Lib.ImaginaryTools.isHermitian_matImPart _).sub (QD.Lib.ImaginaryTools.isHermitian_matImPart _)
    obtain ⟨p1, p2⟩ := posSemidef_of_norm_le hD he (h4 x)
    have s1 : ((R⁻¹ - R'⁻¹ - e : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
      Matrix.PosSemidef.one.smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ R⁻¹ - R'⁻¹ - e))
    have s2 : ((R' - R - e : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
      Matrix.PosSemidef.one.smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ R' - R - e))
    refine ⟨?_, ?_⟩
    · have := ((c2 x).1.add p2).add s1
      convert this using 1
      simp only [Complex.ofReal_sub, sub_smul]
      abel
    · have := ((c2 x).2.add p1).add s2
      convert this using 1
      simp only [Complex.ofReal_sub, sub_smul]
      abel
  · have e1 : block G₂ x y = block G x y + block (G₂ - G) x y := by
      ext a b
      exact (add_sub_cancel _ _).symm
    have t : ‖block G₂ x y‖ ≤ ‖block G x y‖ + ‖block (G₂ - G) x y‖ := by
      rw [e1]
      exact norm_add_le _ _
    have a1 : ‖block G x y‖ ≤ R * profile Cpr q J x.1 y.1 := c3 x y
    have a2 : ‖block (G₂ - G) x y‖ ≤ e * profile Cpr q J x.1 y.1 := h3 x y
    refine le_trans t ?_
    refine le_trans (add_le_add a1 a2) ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hR (hp x y)

/-- The crude bounds are monotone in the constant. -/
lemma crude_mono {Cpr q J R R' : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G)
    (hp : ∀ x y : Λ, 0 ≤ profile Cpr q J x.1 y.1) (hR0 : 0 < R) (hR : R ≤ R') : CrudeBoundsCore Cpr q J R' H G := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨c1.trans hR, fun x => ?_, fun x y => (c3 x y).trans (mul_le_mul_of_nonneg_right hR (hp x y))⟩
  have s1 : ((R⁻¹ - R'⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 (inv_anti₀ hR0 hR))
  have s2 : ((R' - R : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hR)
  refine ⟨?_, ?_⟩
  · have := (c2 x).1.add s1
    convert this using 1
    simp only [Complex.ofReal_sub, sub_smul]
    abel
  · have := (c2 x).2.add s2
    convert this using 1
    simp only [Complex.ofReal_sub, sub_smul]
    abel

/-- A change of both excess norms by at most `e`. -/
lemma excess_relax {Cemp μ μ' e : ℝ} {Q : Finset (Fin 3 → ℤ)} {G G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₂ : Λ → ℂ}
    (h : ExcessesAtMost Cemp μ Q G g)
    (h1 : |excessNorm Q Cemp (fun x => matOpNorm (block G₂ x x)) - excessNorm Q Cemp (fun x => matOpNorm (block G x x))| ≤ e)
    (h2 : |excessNorm Q Cemp (fun x => ((g₂ x).im)⁻¹) - excessNorm Q Cemp (fun x => ((g x).im)⁻¹)| ≤ e)
    (hμ : μ + e ≤ μ') : ExcessesAtMost Cemp μ' Q G₂ g₂ :=
  ⟨by linarith [h.1, (abs_le.1 h1).2], by linarith [h.2, (abs_le.1 h2).2]⟩

/-- A lower bound `c ≤ Im G_{xx}` gives `c ≤ Im gₓ`. -/
lemma le_im_of_posSemidef {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {x : Λ} {c : ℝ} (hM : 0 < M)
    (h : (matImPart (block G x x) - ((c : ℝ) : ℂ) • 1).PosSemidef) (hg : g x = siteTrace G x) : c ≤ (g x).im := by
  have hd : ∀ a : Fin M, c ≤ (G (x, a) (x, a)).im := by
    intro a
    have h0 := h.diag_nonneg (i := a)
    rw [Matrix.sub_apply, QD.Lib.matImPart_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg] at h0
    exact h0
  have hMp : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have e : (g x).im = (M : ℝ)⁻¹ * ∑ a : Fin M, (G (x, a) (x, a)).im := by
    rw [hg, siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  have hs : (M : ℝ) * c ≤ ∑ a : Fin M, (G (x, a) (x, a)).im := by
    have := Finset.sum_le_sum (s := Finset.univ) fun a _ => hd a
    simpa using this
  rw [e, le_inv_mul_iff₀ hMp]
  exact hs

/-- A positive branch exists only with `M ≥ 1` orbitals (on a nonempty set of sites). -/
lemma pos_of_positiveBranch {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s E : ℝ} {g : Λ → ℂ}
    (h : IsPositiveBranch H S s E g) (x : Λ) : 0 < M := by
  rcases Nat.eq_zero_or_pos M with h0 | h0
  swap
  · exact h0
  subst h0
  have hg : (fun y => (g y).im) = 0 := by
    funext y
    rw [h.2.1.2 y]
    simp [siteTrace]
  have := h.2.2.1 x
  rw [hg, Matrix.mulVec_zero] at this
  exact absurd this (lt_irrefl _)

/-- The box tests (G2) survive a change of the diagonal blocks and of the trace field by `e`, given the lower bound `r` on `Im g`
before and after the change. -/
lemma regularG2_relax {S : Matrix Λ Λ ℝ} {Cemp J E a a' e r : ℝ} {H H₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g g₂ : Λ → ℂ} (h : RegularG2 S Cemp J E a H g) (he : 0 ≤ e) (hg : ∀ x, ‖g₂ x - g x‖ ≤ e)
    (hG : ∀ x, ‖block (shiftedResolvent H₂ S (timeOf J) (E : ℂ) g₂ - shiftedResolvent H S (timeOf J) (E : ℂ) g) x x‖ ≤ e)
    (hr : 0 < r) (hlo : ∀ x, r ≤ (g x).im) (hlo₂ : ∀ x, r ≤ (g₂ x).im) (ha : a + e ≤ a') (ha' : a + e / r ^ 2 ≤ a') :
    RegularG2 S Cemp J E a' H₂ g₂ := by
  intro Q hQ hbox
  obtain ⟨h1, h2, h3⟩ := h Q hQ hbox
  refine ⟨?_, ?_, ?_⟩
  · have := QD.Lib.ExcessLipschitz.abs_rmsDeviation_sub_le Q (mscBoundary E) he hg
    linarith [(abs_le.1 this).2]
  · have := QD.Lib.ExcessLipschitz.abs_excessNorm_sub_le Q Cemp
      (f := fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g) x x))
      (f' := fun x => matOpNorm (block (shiftedResolvent H₂ S (timeOf J) (E : ℂ) g₂) x x)) he
      fun x => by
        have hm : ∀ A : Matrix (Fin M) (Fin M) ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
        rw [hm, hm]
        exact (abs_norm_sub_norm_le _ _).trans (hG x)
    linarith [(abs_le.1 this).2]
  · have := QD.Lib.ExcessLipschitz.abs_excessNorm_sub_le Q Cemp
      (f := fun x => ((g x).im)⁻¹) (f' := fun x => ((g₂ x).im)⁻¹) (δ := e / r ^ 2) (by positivity) fun x => by
      have p1 : 0 < (g x).im := hr.trans_le (hlo x)
      have p2 : 0 < (g₂ x).im := hr.trans_le (hlo₂ x)
      have hd : |(g x).im - (g₂ x).im| ≤ e := by
        rw [abs_sub_comm, ← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans (hg x)
      rw [inv_sub_inv p2.ne' p1.ne', abs_div, abs_of_pos (mul_pos p2 p1), sq]
      exact div_le_div₀ he hd (mul_pos hr hr) (mul_le_mul (hlo₂ x) (hlo x) hr.le p2.le)
    linarith [(abs_le.1 this).2]

/-- The distance from the walk after a change of the data. -/
lemma distFromWalk_relax {S : Matrix Λ Λ ℝ} {𝒬 X X₂ : Matrix Λ Λ ℂ} {s τ μ μ' e : ℝ} {z₁ z₂ m₁ m₂ : ℂ}
    {g₁ g₂ h₁ h₂ : Λ → ℂ} (hτ : 1 - s = τ) (hτ0 : 0 ≤ τ) (h : distFromWalk S 𝒬 s z₁ z₂ m₁ m₂ g₁ g₂ X ≤ ENNReal.ofReal μ)
    (hc : distOpp S 𝒬 τ (specGap z₁ z₂) (vStarPair m₁ m₂) (traceGap h₁ h₂) X₂ (traceGap g₁ g₂) X ≤ ENNReal.ofReal e)
    (hμ0 : 0 ≤ μ) (he : 0 ≤ e) (hμ : μ + e ≤ μ') :
    distFromWalk S 𝒬 s z₁ z₂ m₁ m₂ h₁ h₂ X₂ ≤ ENNReal.ofReal μ' := by
  subst hτ
  unfold distFromWalk at h ⊢
  refine (QD.Lib.distOpp_triangle S 𝒬 _ _ (add_nonneg hτ0 (norm_nonneg _)) _ _ (traceGap g₁ g₂) X _ _).trans ?_
  refine (add_le_add hc h).trans ?_
  rw [← ENNReal.ofReal_add he hμ0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The transpose defect of the continued transfer after a change by `e`. -/
lemma norm_sub_transpose_le {F F₂ : Matrix Λ Λ ℂ} {κ e : ℝ} (h : ‖F - Fᵀ‖ ≤ κ) (hc : ‖F₂ - F‖ ≤ e) :
    ‖F₂ - F₂ᵀ‖ ≤ κ + 2 * e := by
  have e1 : F₂ - F₂ᵀ = (F₂ - F) + (F - Fᵀ) + (F - F₂)ᵀ := by
    rw [Matrix.transpose_sub]
    abel
  have t : ‖(F - F₂)ᵀ‖ ≤ e := by
    refine (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans ?_
    rwa [norm_sub_rev]
  rw [e1]
  refine (norm_add₃_le).trans ?_
  linarith

end QD.M9Selection
