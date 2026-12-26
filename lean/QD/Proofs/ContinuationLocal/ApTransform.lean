module

public import QD.Proofs.ContinuationLocal.Formulas
public import QD.Lib.Approx

/-!
# Lemma 11.3: localization of the coefficients of `C°_{τ'}` and `𝒞_{τ'}`

Step 4 (proof of Lemma 11.3) for the transforms: if the state `(v, 𝒴)` and its undifferentiated factors have band
approximations and the direction `(v̇, 𝒴̇)` has approximations supported near a root, then so do the first and second
derivatives of `C°_{τ'}` and `𝒞_{τ'}` (`QD.ContinuationLocal.circFirst`, `circSecond`, `compFirst`, `compSecond`). The
differentiated diagonal is `τ'𝒬v̇/(Δ + τ'v_*)`, so no factor `‖𝟙‖` occurs.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)}

section Algebra

variable (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)

lemma transformDot_transpose (h𝒬 : 𝒬ᵀ = 𝒬) (w : Λ → ℂ) :
    (transformDot 𝒬 τ Δ vs w)ᵀ = ((τ : ℂ) / (Δ + τ * vs)) • (𝒬 * Matrix.diagonal w) := by
  rw [transformDot, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose, h𝒬]

lemma walkDot_transpose (hS : (cplx S)ᵀ = cplx S) (h𝒬 : 𝒬ᵀ = 𝒬) (w : Λ → ℂ) :
    (cplx S * transformDot 𝒬 τ Δ vs w)ᵀ = ((τ : ℂ) / (Δ + τ * vs)) • (𝒬 * Matrix.diagonal w * cplx S) := by
  rw [Matrix.transpose_mul, transformDot_transpose 𝒬 τ Δ vs h𝒬, hS, Matrix.smul_mul]

lemma colDiag_transformDot (h𝒬 : 𝒬ᵀ = 𝒬) (w : Λ → ℂ) :
    Matrix.diagonal ((transformDot 𝒬 τ Δ vs w)ᵀ *ᵥ fun _ => (1 : ℂ)) =
      ((τ : ℂ) / (Δ + τ * vs)) • Matrix.diagonal (𝒬 *ᵥ w) := by
  have e : (𝒬 * Matrix.diagonal w) *ᵥ (fun _ => (1 : ℂ)) = 𝒬 *ᵥ w := by
    rw [← Matrix.mulVec_mulVec]
    congr 1
    funext i
    simp [Matrix.mulVec_diagonal]
  rw [transformDot_transpose 𝒬 τ Δ vs h𝒬, Matrix.smul_mulVec, e, Matrix.diagonal_smul]

lemma transformS_transpose (hS : (cplx S)ᵀ = cplx S) (T : Matrix Λ Λ ℂ) :
    (transformS S T)ᵀ = 1 + (Tᵀ - 1) * cplx S := by
  rw [transformS, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hS, Matrix.transpose_sub,
    Matrix.transpose_one]

end Algebra

/-- The undifferentiated factors of the transforms at the state `p = (v, 𝒴)` have band approximations of width `U`. -/
structure StateAp (W δ U : ℝ) (a : ℕ) (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)
    (p : (Λ → ℂ) × (Λ → Λ → ℂ)) : Prop where
  hW : 2 ≤ W
  hδ : 0 ≤ δ
  hU : 0 ≤ U
  symS : (cplx S)ᵀ = cplx S
  symQ : 𝒬ᵀ = 𝒬
  apS : Ap W δ opn (Rng id U) a (cplx S)
  apQ : Ap W δ opn (Rng id U) a 𝒬
  apT : Ap W δ opn (Rng id U) a (transformT 𝒬 τ Δ vs p.1)
  apTt : Ap W δ opn (Rng id U) a (transformT 𝒬 τ Δ vs p.1)ᵀ
  apY : Ap W δ opn (Rng id U) a (Matrix.of p.2)
  normC : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ W ^ a
  normα : ‖alphaTau τ Δ vs‖ ≤ W ^ a
  normτ : ‖(τ : ℂ)‖ ≤ W ^ a

/-- The direction `q = (v̇, 𝒴̇)` has approximations supported within `D` of `x0`. -/
structure DirAp (W δ D : ℝ) (a : ℕ) (x0 : Λ) (q : (Λ → ℂ) × (Λ → Λ → ℂ)) : Prop where
  apw : Ap W δ l2S (VSupp x0 D) a q.1
  apZ : Ap W δ opn (Supp id x0 D) a (Matrix.of q.2)

section Pieces

variable {W δ U D : ℝ} {a : ℕ} {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ}
  {p q : (Λ → ℂ) × (Λ → Λ → ℂ)} {x0 : Λ}

lemma StateAp.one (h : StateAp W δ U a S 𝒬 τ Δ vs p) : Ap W δ opn (Rng id U) 0 (1 : Matrix Λ Λ ℂ) :=
  ap_one h.hW h.hδ h.hU

lemma StateAp.walkFactor (h : StateAp W δ U a S 𝒬 τ Δ vs p) :
    Ap W δ opn (Rng id (2 * U)) (3 * a + 3) (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) := by
  have h1 := ap_band_mul h.apY h.apS h.hW h.hδ (le_of_eq (two_mul U).symm) (M := 2 * a + 1) (by omega)
  have h2 := ap_csmul (M := 3 * a + 1) h1 h.hW h.hδ opn_smul h.normτ (fun _ => Rng.smul _) (by omega)
  exact (h.one.imp fun _ hz => hz.mono (by linarith [h.hU])).sub h2 h.hW h.hδ (fun _ _ => Rng.add) (fun _ => Rng.neg)
    (by omega) (by omega)

lemma StateAp.transposeS (h : StateAp W δ U a S 𝒬 τ Δ vs p) :
    Ap W δ opn (Rng id (2 * U)) (2 * a + 3) (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ := by
  rw [transformS_transpose S h.symS]
  have h1 := h.apTt.sub h.one h.hW h.hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (M := a + 1) (by omega) (by omega)
  have h2 := ap_band_mul h1 h.apS h.hW h.hδ (le_of_eq (two_mul U).symm) (M := 2 * a + 2) (by omega)
  exact (h.one.imp fun _ hz => hz.mono (by linarith [h.hU])).add h2 h.hW h.hδ (fun _ _ => Rng.add) (by omega)
    (by omega)

lemma DirAp.diag (hq : DirAp W δ D a x0 q) (h : StateAp W δ U a S 𝒬 τ Δ vs p) :
    Ap W δ opn (Supp id x0 D) a (Matrix.diagonal q.1) :=
  ap_diagonal hq.apw h.hW h.hδ le_rfl

/-- `Ṫ`, `Ṫᵗ` and `(SṪ)ᵗ` are supported near `x0`. -/
lemma DirAp.dot (hq : DirAp W δ D a x0 q) (h : StateAp W δ U a S 𝒬 τ Δ vs p) :
    Ap W δ opn (Supp id x0 (D + U)) (3 * a + 2) (transformDot 𝒬 τ Δ vs q.1) ∧
    Ap W δ opn (Supp id x0 (D + U)) (3 * a + 2) (transformDot 𝒬 τ Δ vs q.1)ᵀ ∧
    Ap W δ opn (Supp id x0 (D + U)) (4 * a + 2) (cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have hd := hq.diag h
  have h0 := h.one
  refine ⟨?_, ?_, ?_⟩
  · rw [transformDot]
    have h1 := ap_sand (E := D + U) h0 hd h.apQ hW hδ (by linarith) (le_refl (D + U)) (M := 2 * a + 2) (by omega)
    rw [Matrix.one_mul] at h1
    exact ap_csmul h1 hW hδ opn_smul h.normC (fun _ => Supp.smul _) (by omega)
  · rw [transformDot_transpose 𝒬 τ Δ vs h.symQ]
    have h1 := ap_sand (E := D + U) h.apQ hd h0 hW hδ (by linarith) (by linarith) (M := 2 * a + 2) (by omega)
    rw [Matrix.mul_one] at h1
    exact ap_csmul h1 hW hδ opn_smul h.normC (fun _ => Supp.smul _) (by omega)
  · rw [walkDot_transpose S 𝒬 τ Δ vs h.symS h.symQ]
    have h1 := ap_sand (E := D + U) h.apQ hd h.apS hW hδ (by linarith) (by linarith) (M := 3 * a + 2) (by omega)
    exact ap_csmul h1 hW hδ opn_smul h.normC (fun _ => Supp.smul _) (by omega)

/-- `-τ𝒴̇S` is supported near `x0`. -/
lemma DirAp.walkDot (hq : DirAp W δ D a x0 q) (h : StateAp W δ U a S 𝒬 τ Δ vs p) :
    Ap W δ opn (Supp id x0 (D + U)) (3 * a + 2) (-((τ : ℂ) • (Matrix.of q.2 * cplx S))) := by
  have h1 := ap_sand (E := D + U) h.one hq.apZ h.apS h.hW h.hδ (by linarith [h.hU]) le_rfl (M := 2 * a + 2) (by omega)
  rw [Matrix.one_mul] at h1
  exact (ap_csmul h1 h.hW h.hδ opn_smul h.normτ (fun _ => Supp.smul _) (by omega)).neg fun _ => Supp.neg

end Pieces

section Weaken

variable {W δ : ℝ} {N N' : ℕ} {A : Matrix Λ Λ ℂ} {x0 : Λ}

lemma Ap.upS {D D' : ℝ} (h : Ap W δ opn (Supp id x0 D) N A) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hD : D ≤ D') (hN : N ≤ N') :
    Ap W δ opn (Supp id x0 D') N' A :=
  (h.mono hW hδ hN).imp fun _ hz => hz.mono hD

lemma Ap.upR {w w' : ℝ} (h : Ap W δ opn (Rng id w) N A) (hW : 2 ≤ W) (hδ : 0 ≤ δ) (hw : w ≤ w') (hN : N ≤ N') :
    Ap W δ opn (Rng id w') N' A :=
  (h.mono hW hδ hN).imp fun _ hz => hz.mono hw

end Weaken

section Circ

variable {W δ U D : ℝ} {a : ℕ} {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ}
  {p q : (Λ → ℂ) × (Λ → Λ → ℂ)} {x0 : Λ}

/-- The noise of `C°_{τ'}` in a localized direction is localized. -/
lemma ap_circFirst (h : StateAp W δ U a S 𝒬 τ Δ vs p) (hq : DirAp W δ D a x0 q) :
    Ap W δ opn (Supp id x0 (D + 5 * U)) (30 * a + 30) (circFirst S 𝒬 τ Δ vs p q) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  obtain ⟨hB, -, hSB⟩ := hq.dot h
  have hL := h.walkFactor
  have hP := h.transposeS
  have hL' := hq.walkDot h
  have hLT := ap_band_mul (v := 3 * U) hL h.apT hW hδ (by linarith) (M := 4 * a + 4) (by omega)
  have hPL := ap_band_mul (v := 4 * U) hP hL hW hδ (by linarith) (M := 5 * a + 7) (by omega)
  have t1 := ap_sand (E := D + 5 * U) h.one hSB hLT hW hδ (by linarith) (by linarith) (M := 8 * a + 8) (by omega)
  have t2 := ap_sand (E := D + 5 * U) hP hL' h.apT hW hδ (by linarith) (by linarith) (M := 8 * a + 8) (by omega)
  have t3 := ap_sand (E := D + 5 * U) hPL hB h.one hW hδ (by linarith) (by linarith) (M := 9 * a + 12) (by omega)
  have t4 : Ap W δ opn (Supp id x0 (D + 5 * U)) (4 * a + 2)
      (alphaTau τ Δ vs • Matrix.diagonal ((transformDot 𝒬 τ Δ vs q.1)ᵀ *ᵥ fun _ => (1 : ℂ))) := by
    rw [colDiag_transformDot 𝒬 τ Δ vs h.symQ]
    have h1 := ap_mulVec h.apQ hq.apw hW hδ (le_refl (D + U)) (K := 2 * a + 1) (by omega)
    have h2 := ap_diagonal h1 hW hδ (le_refl _)
    have h3 := ap_csmul h2 hW hδ opn_smul h.normC (fun _ => Supp.smul _) (M := 3 * a + 1) (by omega)
    exact Ap.upS (ap_csmul h3 hW hδ opn_smul h.normα (fun _ => Supp.smul _) (M := 4 * a + 1) (by omega)) hW hδ
      (by linarith) (by omega)
  rw [Matrix.one_mul] at t1
  have e : circFirst S 𝒬 τ Δ vs p q =
      (cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * ((1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) * transformT 𝒬 τ Δ vs p.1) +
        (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ * -((τ : ℂ) • (Matrix.of q.2 * cplx S)) * transformT 𝒬 τ Δ vs p.1 +
        (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ * (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) *
          transformDot 𝒬 τ Δ vs q.1 * 1 -
        alphaTau τ Δ vs • Matrix.diagonal ((transformDot 𝒬 τ Δ vs q.1)ᵀ *ᵥ fun _ => (1 : ℂ)) := by
    rw [circFirst, Matrix.mul_one, Matrix.mul_assoc (cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ]
  rw [e]
  have t := ((t1.add t2 hW hδ (fun _ _ => Supp.add) (M := 9 * a + 9) (by omega) (by omega)).add t3 hW hδ
    (fun _ _ => Supp.add) (M := 9 * a + 13) (by omega) (by omega)).sub t4 hW hδ (fun _ _ => Supp.add)
    (fun _ => Supp.neg) (M := 9 * a + 14) (by omega) (by omega)
  exact Ap.mono t hW hδ (by omega)


/-- The second-order coefficient of `C°_{τ'}` in a localized direction is localized. -/
lemma ap_circSecond (h : StateAp W δ U a S 𝒬 τ Δ vs p) (hq : DirAp W δ D a x0 q) :
    Ap W δ opn (Supp id x0 (D + 5 * U)) (30 * a + 30) (circSecond S 𝒬 τ Δ vs p q) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  obtain ⟨hB, -, hSB⟩ := hq.dot h
  have hL := h.walkFactor
  have hP := h.transposeS
  have hL' := hq.walkDot h
  have h1n : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ W ^ 0 := by rw [pow_zero]; exact norm_one_le
  have m1 := ap_mid hSB h1n hL' hW hδ (M := 7 * a + 6) (by omega)
  have s1 := ap_sand (E := D + 5 * U) h.one m1 h.apT hW hδ (by linarith) (by linarith) (M := 8 * a + 8) (by omega)
  have s2 := ap_mid hSB hL.le hB hW hδ (M := 10 * a + 9) (by omega)
  have m3 := ap_mid hL' h1n hB hW hδ (M := 6 * a + 6) (by omega)
  have s3 := ap_sand (E := D + 5 * U) hP m3 h.one hW hδ (by linarith) (by linarith) (M := 8 * a + 11) (by omega)
  have s2' := Ap.upS s2 hW hδ (D' := D + 5 * U) (N' := 10 * a + 9) (by linarith) le_rfl
  have t := (s1.add s2' hW hδ (fun _ _ => Supp.add) (M := 10 * a + 10) (by omega) (by omega)).add s3 hW hδ
    (fun _ _ => Supp.add) (M := 10 * a + 12) (by omega) (by omega)
  have e : circSecond S 𝒬 τ Δ vs p q =
      (1 * ((cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * 1 * -((τ : ℂ) • (Matrix.of q.2 * cplx S))) * transformT 𝒬 τ Δ vs p.1 +
        (cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) * transformDot 𝒬 τ Δ vs q.1 +
        (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ * (-((τ : ℂ) • (Matrix.of q.2 * cplx S)) * 1 *
          transformDot 𝒬 τ Δ vs q.1) * 1) +
      (1 * ((cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * 1 * -((τ : ℂ) • (Matrix.of q.2 * cplx S))) * transformT 𝒬 τ Δ vs p.1 +
        (cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) * transformDot 𝒬 τ Δ vs q.1 +
        (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ * (-((τ : ℂ) • (Matrix.of q.2 * cplx S)) * 1 *
          transformDot 𝒬 τ Δ vs q.1) * 1) := by
    rw [circSecond, two_smul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [e]
  exact Ap.mono (t.add t hW hδ (fun _ _ => Supp.add) (M := 10 * a + 13) (by omega) (by omega)) hW hδ (by omega)

/-- The drift of `C°_{τ'}` at a root: the first derivative in a localized drift direction plus half the sum of the second
derivatives in localized noise directions. -/
lemma ap_circDrift {κ : Type*} (h : StateAp W δ U a S 𝒬 τ Δ vs p) {d : (Λ → ℂ) × (Λ → Λ → ℂ)}
    (hd : DirAp W δ D a x0 d) {A : Finset κ} {qs : κ → (Λ → ℂ) × (Λ → Λ → ℂ)} (hq : ∀ ι ∈ A, DirAp W δ D a x0 (qs ι))
    {m : ℕ} (hA : (A.card : ℝ) ≤ W ^ m) :
    Ap W δ opn (Supp id x0 (D + 5 * U)) (30 * a + 32 + m)
      (circFirst S 𝒬 τ Δ vs p d + (1 / 2 : ℝ) • ∑ ι ∈ A, circSecond S 𝒬 τ Δ vs p (qs ι)) := by
  have hW := h.hW
  have hδ := h.hδ
  have h1 := ap_circFirst h hd
  have h2 := Ap.sum (M := 30 * a + 30 + m) (fun ι hι => ap_circSecond h (hq ι hι)) hW hδ Supp.zero
    (fun _ _ => Supp.add) hA le_rfl
  have hhalf : ‖(((1 / 2 : ℝ)) : ℂ)‖ ≤ W ^ 0 := by
    rw [pow_zero, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have h3 := ap_csmul h2 hW hδ opn_smul hhalf (fun _ => Supp.smul _) (M := 30 * a + 30 + m) (by omega)
  rw [Complex.coe_smul] at h3
  exact h1.add h3 hW hδ (fun _ _ => Supp.add) (by omega) (by omega)

end Circ

section Comp

variable {W δ U D : ℝ} {a : ℕ} {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ}
  {p q : (Λ → ℂ) × (Λ → Λ → ℂ)} {x0 : Λ}

/-- The transfer and its derivatives, from a band approximation of the inverse of `1 + τ𝒴(1 - S)`. -/
lemma ap_transfer_derivs (h : StateAp W δ U a S 𝒬 τ Δ vs p)
    (hR : Ap W δ opn (Rng id U) a (transferArg S τ (Matrix.of p.2))⁻¹) (hq : DirAp W δ D a x0 q) :
    Ap W δ opn (Rng id (2 * U)) (3 * a + 2) (transfer S τ (Matrix.of p.2)) ∧
    Ap W δ opn (Supp id x0 (D + 3 * U)) (7 * a + 7) (transferDot S τ (Matrix.of p.2) (Matrix.of q.2)) ∧
    Ap W δ opn (Supp id x0 (D + 3 * U)) (11 * a + 13) (transferDDot S τ (Matrix.of p.2) (Matrix.of q.2)) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  set R := (transferArg S τ (Matrix.of p.2))⁻¹ with hRd
  have hτY := ap_csmul h.apY hW hδ opn_smul h.normτ (fun _ => Rng.smul _) (M := 2 * a) (by omega)
  have hRY := ap_band_mul (v := 2 * U) hR hτY hW hδ (by linarith) (M := 3 * a + 1) (by omega)
  have h1S := h.one.sub h.apS hW hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (M := a + 1) (by omega) (by omega)
  have hA0 := ap_sand (E := D + U) h.one hq.apZ h1S hW hδ (by linarith) le_rfl (M := 2 * a + 3) (by omega)
  rw [Matrix.one_mul] at hA0
  have hA' := ap_csmul hA0 hW hδ opn_smul h.normτ (fun _ => Supp.smul _) (M := 3 * a + 3) (by omega)
  have hτZ := Ap.upS (ap_csmul hq.apZ hW hδ opn_smul h.normτ (fun _ => Supp.smul _) (M := 2 * a) (by omega)) hW hδ
    (D' := D + U) (by linarith) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : transfer S τ (Matrix.of p.2) = 1 - R * ((τ : ℂ) • Matrix.of p.2) := rfl
    rw [e]
    exact (Ap.upR h.one hW hδ (w' := 2 * U) (N' := 0) (by linarith) le_rfl).sub hRY hW hδ (fun _ _ => Rng.add)
      (fun _ => Rng.neg) (by omega) (by omega)
  · have f1 := ap_sand (E := D + 3 * U) hR hA' hRY hW hδ (by linarith) (by linarith) (M := 7 * a + 6) (by omega)
    have f2 := ap_sand (E := D + 3 * U) hR hτZ h.one hW hδ (by linarith) (by linarith) (M := 3 * a + 2) (by omega)
    have e : transferDot S τ (Matrix.of p.2) (Matrix.of q.2) =
        R * ((τ : ℂ) • (Matrix.of q.2 * (1 - cplx S))) * (R * ((τ : ℂ) • Matrix.of p.2)) -
          R * ((τ : ℂ) • Matrix.of q.2) * 1 := by
      rw [transferDot, ← hRd, Matrix.mul_one, Matrix.mul_assoc _ R]
    rw [e]
    exact f1.sub f2 hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)
  · have m1 := ap_mid hA' hR.le hτZ hW hδ (M := 6 * a + 5) (by omega)
    have g1 := ap_sand (E := D + 3 * U) hR m1 h.one hW hδ (by linarith) (by linarith) (M := 7 * a + 7) (by omega)
    have m2 := ap_mid hA' hR.le hA' hW hδ (M := 7 * a + 8) (by omega)
    have g2 := ap_sand (E := D + 3 * U) hR m2 hRY hW hδ (by linarith) (by linarith) (M := 11 * a + 11) (by omega)
    have g := g1.sub g2 hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (M := 11 * a + 12) (by omega) (by omega)
    have e : transferDDot S τ (Matrix.of p.2) (Matrix.of q.2) =
        (R * ((τ : ℂ) • (Matrix.of q.2 * (1 - cplx S)) * R * ((τ : ℂ) • Matrix.of q.2)) * 1 -
          R * ((τ : ℂ) • (Matrix.of q.2 * (1 - cplx S)) * R * ((τ : ℂ) • (Matrix.of q.2 * (1 - cplx S)))) *
            (R * ((τ : ℂ) • Matrix.of p.2))) +
        (R * ((τ : ℂ) • (Matrix.of q.2 * (1 - cplx S)) * R * ((τ : ℂ) • Matrix.of q.2)) * 1 -
          R * ((τ : ℂ) • (Matrix.of q.2 * (1 - cplx S)) * R * ((τ : ℂ) • (Matrix.of q.2 * (1 - cplx S)))) *
            (R * ((τ : ℂ) • Matrix.of p.2))) := by
      rw [transferDDot, ← hRd, two_smul]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [e]
    exact g.add g hW hδ (fun _ _ => Supp.add) (by omega) (by omega)

/-- The noise of `𝒞_{τ'}` in a localized direction is localized. -/
lemma ap_compFirst (h : StateAp W δ U a S 𝒬 τ Δ vs p)
    (hR : Ap W δ opn (Rng id U) a (transferArg S τ (Matrix.of p.2))⁻¹) (hq : DirAp W δ D a x0 q) :
    Ap W δ opn (Supp id x0 (D + 5 * U)) (30 * a + 30) (compFirst S 𝒬 τ Δ vs p q) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  obtain ⟨hB, hBt, -⟩ := hq.dot h
  obtain ⟨hF, hF', -⟩ := ap_transfer_derivs h hR hq
  have hFT := ap_band_mul (v := 3 * U) hF h.apT hW hδ (by linarith) (M := 4 * a + 3) (by omega)
  have hTF := ap_band_mul (v := 3 * U) h.apTt hF hW hδ (by linarith) (M := 4 * a + 3) (by omega)
  have c1 := ap_sand (E := D + 5 * U) h.one hBt hFT hW hδ (by linarith) (by linarith) (M := 7 * a + 7) (by omega)
  have c2 := ap_sand (E := D + 5 * U) h.apTt hF' h.apT hW hδ (by linarith) (by linarith) (M := 9 * a + 9) (by omega)
  have c3 := ap_sand (E := D + 5 * U) hTF hB h.one hW hδ (by linarith) (by linarith) (M := 7 * a + 7) (by omega)
  have e : compFirst S 𝒬 τ Δ vs p q =
      1 * (transformDot 𝒬 τ Δ vs q.1)ᵀ * (transfer S τ (Matrix.of p.2) * transformT 𝒬 τ Δ vs p.1) +
        (transformT 𝒬 τ Δ vs p.1)ᵀ * transferDot S τ (Matrix.of p.2) (Matrix.of q.2) * transformT 𝒬 τ Δ vs p.1 +
        (transformT 𝒬 τ Δ vs p.1)ᵀ * transfer S τ (Matrix.of p.2) * transformDot 𝒬 τ Δ vs q.1 * 1 := by
    rw [compFirst, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc (transformDot 𝒬 τ Δ vs q.1)ᵀ]
  rw [e]
  exact Ap.mono ((c1.add c2 hW hδ (fun _ _ => Supp.add) (M := 9 * a + 10) (by omega) (by omega)).add c3 hW hδ
    (fun _ _ => Supp.add) (M := 9 * a + 11) (by omega) (by omega)) hW hδ (by omega)

/-- The second-order coefficient of `𝒞_{τ'}` in a localized direction is localized. -/
lemma ap_compSecond (h : StateAp W δ U a S 𝒬 τ Δ vs p)
    (hR : Ap W δ opn (Rng id U) a (transferArg S τ (Matrix.of p.2))⁻¹) (hq : DirAp W δ D a x0 q) :
    Ap W δ opn (Supp id x0 (D + 5 * U)) (30 * a + 30) (compSecond S 𝒬 τ Δ vs p q) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  obtain ⟨hB, hBt, -⟩ := hq.dot h
  obtain ⟨hF, hF', hF''⟩ := ap_transfer_derivs h hR hq
  have h1n : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ W ^ 0 := by rw [pow_zero]; exact norm_one_le
  have hBt3 := Ap.upS hBt hW hδ (D' := D + 3 * U) (by linarith) le_rfl
  have m1 := ap_mid hBt3 h1n hF' hW hδ (M := 10 * a + 11) (by omega)
  have d1 := ap_sand (E := D + 5 * U) h.one m1 h.apT hW hδ (by linarith) (by linarith) (M := 11 * a + 13) (by omega)
  have d2 := Ap.upS (ap_mid hBt hF.le hB hW hδ (M := 9 * a + 8) (by omega)) hW hδ (D' := D + 5 * U) (by linarith)
    le_rfl
  have m3 := ap_sand (E := D + 5 * U) h.apTt hF' h.one hW hδ (by linarith) (by linarith) (M := 8 * a + 9) (by omega)
  have hB5 := Ap.upS hB hW hδ (D' := D + 5 * U) (by linarith) le_rfl
  have d3 := ap_mid m3 h1n hB5 hW hδ (M := 11 * a + 13) (by omega)
  have d4 := ap_sand (E := D + 5 * U) h.apTt hF'' h.apT hW hδ (by linarith) (by linarith) (M := 13 * a + 15)
    (by omega)
  have t := (d1.add d2 hW hδ (fun _ _ => Supp.add) (M := 11 * a + 14) (by omega) (by omega)).add d3 hW hδ
    (fun _ _ => Supp.add) (M := 11 * a + 15) (by omega) (by omega)
  have t2 := (t.add t hW hδ (fun _ _ => Supp.add) (M := 11 * a + 16) (by omega) (by omega)).add d4 hW hδ
    (fun _ _ => Supp.add) (M := 13 * a + 17) (by omega) (by omega)
  have e : compSecond S 𝒬 τ Δ vs p q =
      ((1 * ((transformDot 𝒬 τ Δ vs q.1)ᵀ * 1 * transferDot S τ (Matrix.of p.2) (Matrix.of q.2)) *
            transformT 𝒬 τ Δ vs p.1 +
          (transformDot 𝒬 τ Δ vs q.1)ᵀ * transfer S τ (Matrix.of p.2) * transformDot 𝒬 τ Δ vs q.1 +
          (transformT 𝒬 τ Δ vs p.1)ᵀ * transferDot S τ (Matrix.of p.2) (Matrix.of q.2) * 1 * 1 *
            transformDot 𝒬 τ Δ vs q.1) +
        (1 * ((transformDot 𝒬 τ Δ vs q.1)ᵀ * 1 * transferDot S τ (Matrix.of p.2) (Matrix.of q.2)) *
            transformT 𝒬 τ Δ vs p.1 +
          (transformDot 𝒬 τ Δ vs q.1)ᵀ * transfer S τ (Matrix.of p.2) * transformDot 𝒬 τ Δ vs q.1 +
          (transformT 𝒬 τ Δ vs p.1)ᵀ * transferDot S τ (Matrix.of p.2) (Matrix.of q.2) * 1 * 1 *
            transformDot 𝒬 τ Δ vs q.1)) +
        (transformT 𝒬 τ Δ vs p.1)ᵀ * transferDDot S τ (Matrix.of p.2) (Matrix.of q.2) * transformT 𝒬 τ Δ vs p.1 := by
    rw [compSecond, two_smul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [e]
  exact Ap.mono t2 hW hδ (by omega)

/-- The drift of `𝒞_{τ'}` at a root. -/
lemma ap_compDrift {κ : Type*} (h : StateAp W δ U a S 𝒬 τ Δ vs p)
    (hR : Ap W δ opn (Rng id U) a (transferArg S τ (Matrix.of p.2))⁻¹) {d : (Λ → ℂ) × (Λ → Λ → ℂ)}
    (hd : DirAp W δ D a x0 d) {A : Finset κ} {qs : κ → (Λ → ℂ) × (Λ → Λ → ℂ)} (hq : ∀ ι ∈ A, DirAp W δ D a x0 (qs ι))
    {m : ℕ} (hA : (A.card : ℝ) ≤ W ^ m) :
    Ap W δ opn (Supp id x0 (D + 5 * U)) (30 * a + 32 + m)
      (compFirst S 𝒬 τ Δ vs p d + (1 / 2 : ℝ) • ∑ ι ∈ A, compSecond S 𝒬 τ Δ vs p (qs ι)) := by
  have hW := h.hW
  have hδ := h.hδ
  have h1 := ap_compFirst h hR hd
  have h2 := Ap.sum (M := 30 * a + 30 + m) (fun ι hι => ap_compSecond h hR (hq ι hι)) hW hδ Supp.zero
    (fun _ _ => Supp.add) hA le_rfl
  have hhalf : ‖(((1 / 2 : ℝ)) : ℂ)‖ ≤ W ^ 0 := by
    rw [pow_zero, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have h3 := ap_csmul h2 hW hδ opn_smul hhalf (fun _ => Supp.smul _) (M := 30 * a + 30 + m) (by omega)
  rw [Complex.coe_smul] at h3
  exact h1.add h3 hW hδ (fun _ _ => Supp.add) (by omega) (by omega)

end Comp

end QD.ContinuationLocal
