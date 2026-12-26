module

public import QD.Proofs.ContinuationLocal.Line
public import QD.Proofs.ContinuationLocal.CompSmooth
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import QD.Lib.TransformLine

/-!
# Lemma 11.3: the coefficients of `C°_{τ'}` and `𝒞_{τ'}` in closed form

The first and second derivatives of `C°_{τ'}` and `𝒞_{τ'}` as functions of `(v, 𝒴)` (proof of Lemma 11.3):
`T` is affine in `v`, so `C°_{τ'}` is a product of three affine factors, and `𝒞_{τ'} = Tᵗ𝓕T` with the derivatives of the inverse in
`𝓕 = 1 - (1 + τ'𝒴(1 - S))⁻¹τ'𝒴`. These are the expressions localized in Step 4.
-/

@[expose] public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace QD.ContinuationLocal

section Principle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first and second derivatives in the direction `q` from the derivatives along the line `p + t q`. -/
lemma fderiv_of_line (Φ : E → F) {U : Set E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) {p : E} (hp : p ∈ U) (q : E)
    (D : ℝ → F) (D₂ : F) (hD : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => Φ (p + t • q)) (D t) t) (hE : HasDerivAt D D₂ 0) :
    fderiv ℝ Φ p q = D 0 ∧ fderiv ℝ (fderiv ℝ Φ) p q q = D₂ := by
  have h1 := QD.Lib.LineCurve.eventually_hasDerivAt_line (f := Φ) hU hΦ hp q
  have heq : ∀ᶠ t in 𝓝 0, fderiv ℝ Φ (p + t • q) q = D t := (h1.and hD).mono fun t ht => ht.1.unique ht.2
  refine ⟨?_, ?_⟩
  · have h := heq.self_of_nhds
    rwa [zero_smul, add_zero] at h
  · exact (QD.Lib.LineCurve.hasDerivAt_fderiv_line (f := Φ) hU hΦ hp q).unique (hE.congr_of_eventuallyEq heq)

end Principle

variable {Λ : Finset (Fin 3 → ℤ)}

section Products

/-- The derivative of a product of three affine factors. -/
lemma hasDerivAt_mul3 (a a' b b' c c' : Matrix Λ Λ ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t • a') * (b + t • b') * (c + t • c'))
      (a' * (b + t • b') * (c + t • c') + (a + t • a') * b' * (c + t • c') + (a + t • a') * (b + t • b') * c') t := by
  have h := ((hasDerivAt_line a a' t).mul (hasDerivAt_line b b' t)).mul (hasDerivAt_line c c' t)
  exact h.congr_deriv (by rw [add_mul]; rfl)

/-- The derivative at `0` of the first derivative of a product of three affine factors. -/
lemma hasDerivAt_mul3_deriv (a a' b b' c c' : Matrix Λ Λ ℂ) :
    HasDerivAt (fun t : ℝ =>
        a' * (b + t • b') * (c + t • c') + (a + t • a') * b' * (c + t • c') + (a + t • a') * (b + t • b') * c')
      ((2 : ℝ) • (a' * b' * c + a' * b * c' + a * b' * c')) 0 := by
  have h1 := (((hasDerivAt_const (0 : ℝ) a').mul (hasDerivAt_line b b' 0)).mul (hasDerivAt_line c c' 0))
  have h2 := (((hasDerivAt_line a a' 0).mul (hasDerivAt_const (0 : ℝ) b')).mul (hasDerivAt_line c c' 0))
  have h3 := (((hasDerivAt_line a a' 0).mul (hasDerivAt_line b b' 0)).mul (hasDerivAt_const (0 : ℝ) c'))
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, add_zero, zero_mul, mul_zero, zero_add, two_smul, add_mul]
  abel

end Products

section Centred

variable (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)

/-- The derivative `Ṫ = τ/(Δ + τv_*) diag(v̇) 𝒬` of the transform in the direction `v̇`. -/
noncomputable def transformDot (w : Λ → ℂ) : Matrix Λ Λ ℂ :=
  ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal w * 𝒬)

/-- The first derivative of `C°_τ` at `(v, 𝒴)` in the direction `(v̇, 𝒴̇)`. -/
noncomputable def circFirst (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  (cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) * transformT 𝒬 τ Δ vs p.1 +
    (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ * (-((τ : ℂ) • (Matrix.of q.2 * cplx S))) * transformT 𝒬 τ Δ vs p.1 +
    (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ * (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) * transformDot 𝒬 τ Δ vs q.1 -
    alphaTau τ Δ vs • Matrix.diagonal ((transformDot 𝒬 τ Δ vs q.1)ᵀ *ᵥ fun _ => 1)

/-- The second derivative of `C°_τ` at `(v, 𝒴)` in the direction `(v̇, 𝒴̇)` twice. -/
noncomputable def circSecond (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  (2 : ℝ) • ((cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * (-((τ : ℂ) • (Matrix.of q.2 * cplx S))) * transformT 𝒬 τ Δ vs p.1 +
    (cplx S * transformDot 𝒬 τ Δ vs q.1)ᵀ * (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) * transformDot 𝒬 τ Δ vs q.1 +
    (transformS S (transformT 𝒬 τ Δ vs p.1))ᵀ * (-((τ : ℂ) • (Matrix.of q.2 * cplx S))) * transformDot 𝒬 τ Δ vs q.1)

lemma transformT_line (v w : Λ → ℂ) (t : ℝ) :
    transformT 𝒬 τ Δ vs (v + t • w) = transformT 𝒬 τ Δ vs v + t • transformDot 𝒬 τ Δ vs w := by
  ext i j
  simp only [transformT, transformDot, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

lemma transformS_line (T B : Matrix Λ Λ ℂ) (t : ℝ) :
    transformS S (T + t • B) = transformS S T + t • (cplx S * B) := by
  simp only [transformS, Matrix.mul_smul, add_sub_right_comm, Matrix.mul_add]
  abel

lemma transpose_line (A B : Matrix Λ Λ ℂ) (t : ℝ) : (A + t • B)ᵀ = Aᵀ + t • Bᵀ := by
  rw [Matrix.transpose_add, Matrix.transpose_smul]

lemma walkFactor_line (Y Z : Matrix Λ Λ ℂ) (t : ℝ) :
    1 - (τ : ℂ) • ((Y + t • Z) * cplx S) = (1 - (τ : ℂ) • (Y * cplx S)) + t • (-((τ : ℂ) • (Z * cplx S))) := by
  rw [Matrix.add_mul, smul_add, Matrix.smul_mul, smul_comm, smul_neg]
  abel

lemma colDiag_line (T B : Matrix Λ Λ ℂ) (t : ℝ) :
    Matrix.diagonal ((Tᵀ + t • Bᵀ) *ᵥ fun _ => (1 : ℂ)) =
      Matrix.diagonal (Tᵀ *ᵥ fun _ => (1 : ℂ)) + t • Matrix.diagonal (Bᵀ *ᵥ fun _ => (1 : ℂ)) := by
  have h := colDiagL.map_add T (t • B)
  rw [colDiagL.map_smul] at h
  rw [← transpose_line]
  exact h

/-- The noise and second-order coefficients of `C°_τ` in closed form. -/
lemma centredCircMap_derivs (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) :
    fderiv ℝ (M7.centredCircMap S 𝒬 τ Δ vs) p q = Matrix.of.symm (circFirst S 𝒬 τ Δ vs p q) ∧
      fderiv ℝ (fderiv ℝ (M7.centredCircMap S 𝒬 τ Δ vs)) p q q = Matrix.of.symm (circSecond S 𝒬 τ Δ vs p q) := by
  set T := transformT 𝒬 τ Δ vs p.1
  set B := transformDot 𝒬 τ Δ vs q.1
  set P := transformS S T
  set L := 1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)
  set L' := -((τ : ℂ) • (Matrix.of q.2 * cplx S))
  set K := Matrix.diagonal (Tᵀ *ᵥ fun _ => (1 : ℂ))
  set K' := Matrix.diagonal (Bᵀ *ᵥ fun _ => (1 : ℂ))
  set α := alphaTau τ Δ vs
  have hline : ∀ t : ℝ, M7.centredCircMap S 𝒬 τ Δ vs (p + t • q) =
      siteToPiL ((Pᵀ + t • (cplx S * B)ᵀ) * (L + t • L') * (T + t • B) - α • (K + t • K')) := by
    intro t
    have h1 : transformT 𝒬 τ Δ vs (p + t • q).1 = T + t • B := transformT_line 𝒬 τ Δ vs p.1 q.1 t
    have h2 : Matrix.of (p + t • q).2 = Matrix.of p.2 + t • Matrix.of q.2 := rfl
    simp only [M7.centredCircMap, centredCirc, centredC, h1, h2, transformS_line, transpose_line, walkFactor_line,
      colDiag_line]
    rfl
  set D : ℝ → Matrix Λ Λ ℂ := fun t =>
    (cplx S * B)ᵀ * (L + t • L') * (T + t • B) + (Pᵀ + t • (cplx S * B)ᵀ) * L' * (T + t • B) +
      (Pᵀ + t • (cplx S * B)ᵀ) * (L + t • L') * B - α • K' with hD
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => M7.centredCircMap S 𝒬 τ Δ vs (p + t • q)) (siteToPiL (D t)) t := by
    intro t
    have h := (hasDerivAt_mul3 Pᵀ (cplx S * B)ᵀ L L' T B t).sub ((hasDerivAt_line K K' t).const_smul α)
    have h' := siteToPiL.hasFDerivAt.comp_hasDerivAt t h
    simp only [Function.comp_def] at h'
    simp only [hline]
    convert h' using 2
  have hsec : HasDerivAt (fun t => siteToPiL (D t)) (siteToPiL (circSecond S 𝒬 τ Δ vs p q)) 0 := by
    have h := (hasDerivAt_mul3_deriv Pᵀ (cplx S * B)ᵀ L L' T B).sub (hasDerivAt_const (0 : ℝ) (α • K'))
    have h' := siteToPiL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    simp only [Function.comp_def] at h'
    convert h' using 2
    simp only [circSecond, sub_zero]
    rfl
  obtain ⟨e1, e2⟩ := fderiv_of_line (M7.centredCircMap S 𝒬 τ Δ vs) isOpen_univ
    (contDiff_centredCircMap S 𝒬 τ Δ vs).contDiffOn (Set.mem_univ p) q (fun t => siteToPiL (D t)) _
    (Eventually.of_forall hderiv) hsec
  refine ⟨e1.trans ?_, e2⟩
  simp only [hD, zero_smul, add_zero, circFirst]
  rfl

end Centred

section Comparison

variable (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)

/-- The derivative of a product of three factors. -/
lemma hasDerivAt_mul3' {f g h : ℝ → Matrix Λ Λ ℂ} {f' g' h' : Matrix Λ Λ ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => f t * g t * h t) (f' * g t * h t + f t * g' * h t + f t * g t * h') t :=
  ((hf.mul hg).mul hh).congr_deriv (by rw [add_mul]; rfl)

/-- The argument `1 + τ𝒴(1 - S)` of the transfer. -/
noncomputable def transferArg (Y : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  1 + (τ : ℂ) • (Y * (1 - cplx S))

/-- The derivative of the transfer `𝓕 = 1 - A⁻¹τ𝒴` in the direction `𝒴̇`: `A⁻¹ Ȧ A⁻¹ τ𝒴 - A⁻¹ τ𝒴̇`, `Ȧ = τ𝒴̇(1 - S)`. -/
noncomputable def transferDot (Y Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  (transferArg S τ Y)⁻¹ * ((τ : ℂ) • (Z * (1 - cplx S))) * (transferArg S τ Y)⁻¹ * ((τ : ℂ) • Y) -
    (transferArg S τ Y)⁻¹ * ((τ : ℂ) • Z)

/-- The second derivative of the transfer in the direction `𝒴̇` twice. -/
noncomputable def transferDDot (Y Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  (2 : ℝ) • ((transferArg S τ Y)⁻¹ * ((τ : ℂ) • (Z * (1 - cplx S))) * (transferArg S τ Y)⁻¹ * ((τ : ℂ) • Z) -
    (transferArg S τ Y)⁻¹ * ((τ : ℂ) • (Z * (1 - cplx S))) * (transferArg S τ Y)⁻¹ * ((τ : ℂ) • (Z * (1 - cplx S))) *
      (transferArg S τ Y)⁻¹ * ((τ : ℂ) • Y))

/-- The first derivative of `𝒞_τ` at `(v, 𝒴)` in the direction `(v̇, 𝒴̇)`. -/
noncomputable def compFirst (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  (transformDot 𝒬 τ Δ vs q.1)ᵀ * transfer S τ (Matrix.of p.2) * transformT 𝒬 τ Δ vs p.1 +
    (transformT 𝒬 τ Δ vs p.1)ᵀ * transferDot S τ (Matrix.of p.2) (Matrix.of q.2) * transformT 𝒬 τ Δ vs p.1 +
    (transformT 𝒬 τ Δ vs p.1)ᵀ * transfer S τ (Matrix.of p.2) * transformDot 𝒬 τ Δ vs q.1

/-- The second derivative of `𝒞_τ` at `(v, 𝒴)` in the direction `(v̇, 𝒴̇)` twice. -/
noncomputable def compSecond (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  (2 : ℝ) • ((transformDot 𝒬 τ Δ vs q.1)ᵀ * transferDot S τ (Matrix.of p.2) (Matrix.of q.2) * transformT 𝒬 τ Δ vs p.1 +
    (transformDot 𝒬 τ Δ vs q.1)ᵀ * transfer S τ (Matrix.of p.2) * transformDot 𝒬 τ Δ vs q.1 +
    (transformT 𝒬 τ Δ vs p.1)ᵀ * transferDot S τ (Matrix.of p.2) (Matrix.of q.2) * transformDot 𝒬 τ Δ vs q.1) +
    (transformT 𝒬 τ Δ vs p.1)ᵀ * transferDDot S τ (Matrix.of p.2) (Matrix.of q.2) * transformT 𝒬 τ Δ vs p.1

lemma transferArg_line (Y Z : Matrix Λ Λ ℂ) (t : ℝ) :
    transferArg S τ (Y + t • Z) = transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))) := by
  rw [transferArg, transferArg, Matrix.add_mul, smul_add, Matrix.smul_mul, smul_comm]
  abel

lemma hasDerivAt_transfer_line (Y Z : Matrix Λ Λ ℂ) (t : ℝ) (hu : IsUnit (transferArg S τ (Y + t • Z))) :
    HasDerivAt (fun t : ℝ => transfer S τ (Y + t • Z)) (transferDot S τ (Y + t • Z) Z) t := by
  have he : ∀ t : ℝ, transfer S τ (Y + t • Z) = 1 - (transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))))⁻¹ *
      ((τ : ℂ) • Y + t • ((τ : ℂ) • Z)) := by
    intro t
    rw [transfer, ← transferArg_line, transferArg, smul_add, smul_comm]
  have hd : transferDot S τ (Y + t • Z) Z =
      (transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))))⁻¹ * ((τ : ℂ) • (Z * (1 - cplx S))) *
        (transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))))⁻¹ * ((τ : ℂ) • Y + t • ((τ : ℂ) • Z)) -
      (transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))))⁻¹ * ((τ : ℂ) • Z) := by
    rw [transferDot, transferArg_line, smul_add, smul_comm (τ : ℂ) t]
  rw [transferArg_line] at hu
  rw [funext he, hd]
  generalize transferArg S τ Y = A at *
  generalize (τ : ℂ) • (Z * (1 - cplx S)) = A' at *
  have h := ((QD.Lib.TransformLine.hasDerivAt_inv_line (M := A) (E := A') (x := t) hu).mul (hasDerivAt_line ((τ : ℂ) • Y) ((τ : ℂ) • Z) t)).const_sub 1
  refine h.congr_deriv ?_
  rw [neg_mul, neg_add, neg_neg, sub_eq_add_neg]

/-- The derivative at `0` of `t ↦ 𝓕̇(𝒴 + t𝒴̇)[𝒴̇]`. -/
lemma hasDerivAt_transferDot_line (Y Z : Matrix Λ Λ ℂ) (hu : IsUnit (transferArg S τ Y)) :
    HasDerivAt (fun t : ℝ => transferDot S τ (Y + t • Z) Z) (transferDDot S τ Y Z) 0 := by
  have he : ∀ t : ℝ, transferDot S τ (Y + t • Z) Z =
      (transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))))⁻¹ * ((τ : ℂ) • (Z * (1 - cplx S))) *
        (transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))))⁻¹ * ((τ : ℂ) • Y + t • ((τ : ℂ) • Z)) -
      (transferArg S τ Y + t • ((τ : ℂ) • (Z * (1 - cplx S))))⁻¹ * ((τ : ℂ) • Z) := by
    intro t
    rw [transferDot, transferArg_line, smul_add, smul_comm (τ : ℂ) t]
  rw [funext he, transferDDot]
  generalize transferArg S τ Y = A at *
  generalize (τ : ℂ) • (Z * (1 - cplx S)) = A' at *
  have hR := QD.Lib.TransformLine.hasDerivAt_inv_line (M := A) (E := A') (x := 0) (by rwa [zero_smul, add_zero])
  have h := ((((hR.mul (hasDerivAt_const (0 : ℝ) A')).mul hR).mul
    (hasDerivAt_line ((τ : ℂ) • Y) ((τ : ℂ) • Z) 0))).sub (hR.mul (hasDerivAt_const (0 : ℝ) ((τ : ℂ) • Z)))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, add_zero, mul_zero, two_smul, neg_mul, mul_neg, add_mul, mul_assoc]
  abel

/-- The noise and second-order coefficients of `𝒞_τ` in closed form, where the transfer is defined. -/
lemma comparisonMap_derivs (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) (hp : p ∈ compSet S τ) :
    fderiv ℝ (M7.comparisonMap S 𝒬 τ Δ vs) p q = Matrix.of.symm (compFirst S 𝒬 τ Δ vs p q) ∧
      fderiv ℝ (fderiv ℝ (M7.comparisonMap S 𝒬 τ Δ vs)) p q q = Matrix.of.symm (compSecond S 𝒬 τ Δ vs p q) := by
  set T := transformT 𝒬 τ Δ vs p.1
  set B := transformDot 𝒬 τ Δ vs q.1
  set Y := Matrix.of p.2
  set Z := Matrix.of q.2
  have hline : ∀ t : ℝ, M7.comparisonMap S 𝒬 τ Δ vs (p + t • q) =
      siteToPiL ((Tᵀ + t • Bᵀ) * transfer S τ (Y + t • Z) * (T + t • B)) := by
    intro t
    have h1 : transformT 𝒬 τ Δ vs (p + t • q).1 = T + t • B := transformT_line 𝒬 τ Δ vs p.1 q.1 t
    have h2 : Matrix.of (p + t • q).2 = Y + t • Z := rfl
    simp only [M7.comparisonMap, comparisonC, h1, h2, transpose_line]
    rfl
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (transferArg S τ (Y + t • Z)) :=
    eventually_line_mem (isOpen_compSet S τ) hp q
  set D : ℝ → Matrix Λ Λ ℂ := fun t =>
    Bᵀ * transfer S τ (Y + t • Z) * (T + t • B) + (Tᵀ + t • Bᵀ) * transferDot S τ (Y + t • Z) Z * (T + t • B) +
      (Tᵀ + t • Bᵀ) * transfer S τ (Y + t • Z) * B with hD
  have hderiv : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => M7.comparisonMap S 𝒬 τ Δ vs (p + t • q)) (siteToPiL (D t)) t := by
    refine hev.mono fun t ht => ?_
    have h := hasDerivAt_mul3' (hasDerivAt_line Tᵀ Bᵀ t) (hasDerivAt_transfer_line S τ Y Z t ht) (hasDerivAt_line T B t)
    have h' := siteToPiL.hasFDerivAt.comp_hasDerivAt t h
    simp only [Function.comp_def] at h'
    rw [show (fun t : ℝ => M7.comparisonMap S 𝒬 τ Δ vs (p + t • q)) = _ from funext hline]
    exact h'
  have hu0 : IsUnit (transferArg S τ Y) := hp
  have hFd := hasDerivAt_transferDot_line S τ Y Z hu0
  have hsec : HasDerivAt (fun t => siteToPiL (D t)) (siteToPiL (compSecond S 𝒬 τ Δ vs p q)) 0 := by
    have hF : HasDerivAt (fun t : ℝ => transfer S τ (Y + t • Z)) (transferDot S τ Y Z) 0 := by
      have h := hasDerivAt_transfer_line S τ Y Z 0 (by rw [zero_smul, add_zero]; exact hu0)
      rwa [zero_smul, add_zero] at h
    have h1 := hasDerivAt_mul3' (hasDerivAt_const (0 : ℝ) Bᵀ) hF (hasDerivAt_line T B 0)
    have h2 := hasDerivAt_mul3' (hasDerivAt_line Tᵀ Bᵀ 0) hFd (hasDerivAt_line T B 0)
    have h3 := hasDerivAt_mul3' (hasDerivAt_line Tᵀ Bᵀ 0) hF (hasDerivAt_const (0 : ℝ) B)
    have h := siteToPiL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((h1.add h2).add h3)
    simp only [Function.comp_def] at h
    refine h.congr_deriv ?_
    congr 1
    simp only [compSecond, zero_smul, add_zero, zero_mul, mul_zero, zero_add, two_smul, smul_add]
    abel
  obtain ⟨e1, e2⟩ := fderiv_of_line (M7.comparisonMap S 𝒬 τ Δ vs) (isOpen_compSet S τ)
    (contDiffOn_comparisonMap S 𝒬 τ Δ vs) hp q (fun t => siteToPiL (D t)) _ hderiv hsec
  refine ⟨e1.trans ?_, e2⟩
  simp only [hD, zero_smul, add_zero, compFirst]
  rfl

end Comparison

end QD.ContinuationLocal
