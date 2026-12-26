module

public import QD.Proofs.M5Minors.Moments
public import QD.Lib.ItoTools
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The moment of `ς(Y)`: telescoping over the sites of `Ω`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M5Minors

open QD.Lib.GaussMatrix

section Measurable

variable {X : Type*} [MeasurableSpace X] {n m l : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype l]

omit [Fintype m] in
lemma measurable_entries_det {A : X → Matrix n n ℂ} (hA : ∀ i j, Measurable fun x => A x i j) :
    Measurable fun x => (A x).det :=
  QD.Lib.ItoTools.measurable_matdet hA

lemma measurable_entries_inv {A : X → Matrix n n ℂ} (hA : ∀ i j, Measurable fun x => A x i j) :
    ∀ i j, Measurable fun x => (A x)⁻¹ i j := by
  intro i j
  have h := QD.Lib.ItoTools.measurable_matinv (A := A) (Measurable.of_eval fun i => Measurable.of_eval fun j => hA i j)
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)

omit [DecidableEq n] [Fintype m] [Fintype l] in
lemma measurable_entries_mul {A : X → Matrix m n ℂ} {B : X → Matrix n l ℂ} (hA : ∀ i j, Measurable fun x => A x i j)
    (hB : ∀ i j, Measurable fun x => B x i j) : ∀ i j, Measurable fun x => (A x * B x) i j := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ => (hA i k).mul (hB k j)

end Measurable

section Schur

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The Schur complement of an accretive matrix is accretive. -/
lemma accretive_schur {P : Matrix β β ℂ} {Q : Matrix β γ ℂ} {R : Matrix γ β ℂ} {T : Matrix γ γ ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hT : IsUnit T.det)
    (h : (-matImPart (Matrix.fromBlocks P Q R T) - (c : ℂ) • (1 : Matrix (β ⊕ γ) (β ⊕ γ) ℂ)).PosSemidef) :
    (-matImPart (P - Q * T⁻¹ * R) - (c : ℂ) • (1 : Matrix β β ℂ)).PosSemidef := by
  set M := Matrix.fromBlocks P Q R T with hM
  set W : Matrix γ β ℂ := -(T⁻¹ * R) with hW
  set V : Matrix (β ⊕ γ) β ℂ := Matrix.fromRows 1 W with hV
  set S := P - Q * T⁻¹ * R with hS
  have hMV : M * V = Matrix.fromRows S 0 := by
    rw [hM, hV, Matrix.fromBlocks_mul_fromRows]
    congr 1
    · rw [Matrix.mul_one, hW, Matrix.mul_neg, ← Matrix.mul_assoc, hS, sub_eq_add_neg]
    · rw [Matrix.mul_one, hW, Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left _ _ hT, add_neg_cancel]
  have hVMV : Vᴴ * M * V = S := by
    rw [Matrix.mul_assoc, hMV, hV, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_zero, add_zero]
  have hVMV' : Vᴴ * Mᴴ * V = Sᴴ := by
    rw [← hVMV]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have him : Vᴴ * matImPart M * V = matImPart S := by
    rw [matImPart, matImPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hVMV, hVMV']
  have hVV : Vᴴ * V = 1 + Wᴴ * W := by
    rw [hV, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
      Matrix.conjTranspose_one, Matrix.one_mul]
  have e : -matImPart S - (c : ℂ) • (1 : Matrix β β ℂ) =
      Vᴴ * (-matImPart M - (c : ℂ) • 1) * V + (c : ℂ) • (Wᴴ * W) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, him, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hVV, smul_add]
    abel
  rw [e]
  exact (h.conjTranspose_mul_mul_same V).add
    ((Matrix.posSemidef_conjTranspose_mul_self W).smul (Complex.zero_le_real.2 hc))

end Schur

/-- The Hermitian and anti-Hermitian parts. -/
lemma herm_split {n : Type*} (E : Matrix n n ℂ) :
    (E + Complex.I • -matImPart E).IsHermitian ∧ (-matImPart E).IsHermitian := by
  have h : (matImPart E)ᴴ = matImPart E := by
    rw [matImPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      star_inv₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat, mul_neg, inv_neg, neg_smul, ← smul_neg,
      neg_sub]
  have h2 : (-matImPart E)ᴴ = -matImPart E := by rw [Matrix.conjTranspose_neg, h]
  refine ⟨?_, h2⟩
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h2, Complex.star_def, Complex.conj_I]
  have e : Eᴴ = E - (2 * Complex.I) • matImPart E := by
    rw [matImPart, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul, sub_sub_cancel]
  rw [e]
  module

lemma card_orbitals {σ : Type*} (M : ℕ) (Ω : Finset σ) : Fintype.card (orbitalsOf M Ω) = M * Ω.card := by
  rw [Fintype.card_coe, orbitalsOf, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- From a moment of order `1/8` to the mean of the logarithm. -/
lemma integral_log_le {X : Type*} {mX : MeasurableSpace X} {P : Measure X} [IsProbabilityMeasure P] (ρ : X → ℝ)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 < ρ x) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ x, ENNReal.ofReal (ρ x ^ (1 / 8 : ℝ)) ∂P ≤ ENNReal.ofReal (Real.exp b)) :
    ∫ x, Real.log (ρ x) ∂P ≤ 8 * b := by
  by_cases hint : Integrable (fun x => Real.log (ρ x)) P
  swap
  · rw [integral_undef hint]
    positivity
  have hr8 : ∀ x, 0 ≤ ρ x ^ (1 / 8 : ℝ) := fun x => Real.rpow_nonneg (hρ0 x).le _
  have hri : Integrable (fun x => ρ x ^ (1 / 8 : ℝ)) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hρm.pow_const _).aestronglyMeasurable (ae_of_all _ hr8)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hle : ∫ x, ρ x ^ (1 / 8 : ℝ) ∂P ≤ Real.exp b := by
    rw [← ofReal_integral_eq_lintegral_ofReal hri (ae_of_all _ hr8)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h
  have pt : ∀ x, Real.log (ρ x) ≤ 8 * Real.exp (-b) * ρ x ^ (1 / 8 : ℝ) + 8 * (b - 1) := by
    intro x
    have h2 := Real.log_le_sub_one_of_pos (mul_pos (Real.rpow_pos_of_pos (hρ0 x) (1 / 8)) (Real.exp_pos (-b)))
    rw [Real.log_mul (Real.rpow_pos_of_pos (hρ0 x) _).ne' (Real.exp_pos _).ne', Real.log_rpow (hρ0 x),
      Real.log_exp] at h2
    linarith
  have hgi : Integrable (fun x => 8 * Real.exp (-b) * ρ x ^ (1 / 8 : ℝ) + 8 * (b - 1)) P :=
    (hri.const_mul _).add (integrable_const _)
  refine (integral_mono hint hgi pt).trans ?_
  rw [integral_add (hri.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul]
  have h3 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8 * Real.exp (-b))
  have h4 : 8 * Real.exp (-b) * Real.exp b = 8 := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

section OneSite

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} {Ω : Finset σ}

/-- Lemma 9.8 for the block of one site, as an integral over the noise of `Ω`. -/
lemma block_moment {cg Cg : ℝ} {G : SimpleGraph σ} {sd : σ × Fin M → σ × Fin M → ℝ} (hsd : ∀ a b, sd a b = sd b a)
    (hlaw : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd)) {Cb : ℝ}
    (hB : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) (μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ)),
      M5.IsBlockGaussianLaw G cg Cg M μ → ∀ (x : σ) (Ψ Φ : Matrix (orbitalsOf M {x}) (orbitalsOf M {x}) ℂ),
      Ψ.IsHermitian → Φ.PosSemidef →
      ∫⁻ H, (‖(Ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ - Complex.I • (1 : Matrix _ _ ℂ)).det‖ₑ /
          ‖(Ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ).det‖ₑ) ^ (1 / 8 : ℝ) ∂μ ≤
        ENNReal.ofReal (Real.exp (Cb * M)))
    {x : σ} (hx : x ∈ Ω) (E : Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ) {c : ℝ}
    (hc : 0 < c) (hE : (-matImPart E - (c : ℂ) • 1).PosSemidef)
    (Ax : (orbitalsOf M Ω × orbitalsOf M Ω → ℝ) →
      Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ)
    (hAx : ∀ h, Ax h = (gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h).submatrix Subtype.val Subtype.val)
    (ρ : (orbitalsOf M Ω × orbitalsOf M Ω → ℝ) → ℝ)
    (hρ : ∀ h, ρ h = ‖(Ax h + E - Complex.I • 1).det‖ / ‖(Ax h + E).det‖) :
    Measurable ρ ∧ (∀ h, 0 < ρ h) ∧
      ∫⁻ h, ENNReal.ofReal (ρ h ^ (1 / 8 : ℝ)) ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) ≤
        ENNReal.ofReal (Real.exp (Cb * M)) := by
  have hAm : ∀ i j : {a : orbitalsOf M Ω // a.1.1 = x}, Measurable fun h => Ax h i j := fun i j => by
    simp only [hAx, Matrix.submatrix_apply]
    exact measurable_gauss _ _ _
  have hρm : Measurable ρ := by
    have e : ρ = fun h => ‖(Ax h + E - Complex.I • 1).det‖ / ‖(Ax h + E).det‖ := funext hρ
    rw [e]
    refine Measurable.div ?_ ?_
    · exact (measurable_entries_det fun i j => ((hAm i j).add_const _).sub_const _).norm
    · exact (measurable_entries_det fun i j => (hAm i j).add_const _).norm
  have hacc : ∀ h, (-matImPart (Ax h + E) - (c : ℂ) • 1).PosSemidef := by
    intro h
    have hh : (Ax h).IsHermitian := by
      rw [hAx]
      exact (gauss_isHermitian (fun a b : orbitalsOf M Ω => hsd a.1 b.1) h).submatrix _
    rwa [matImPart_add_isHermitian hh]
  have hn0 : ∀ h, (Ax h + E).det ≠ 0 := fun h => det_ne_zero_of_neg_im hc (hacc h)
  have hn1 : ∀ h, (Ax h + E - Complex.I • 1).det ≠ 0 := by
    intro h
    have h1 := accretive_sub (A := 0) (F := Ax h + E) Matrix.isHermitian_zero (hacc h) (fun _ => 1)
      fun _ => zero_le_one
    have e : (0 : Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ) +
        (Ax h + E - Complex.I • Matrix.diagonal fun _ => (((1 : ℝ)) : ℂ)) = Ax h + E - Complex.I • 1 := by
      rw [zero_add, Complex.ofReal_one, Matrix.diagonal_one]
    rw [e] at h1
    exact det_ne_zero_of_neg_im hc h1
  have hρ0 : ∀ h, 0 < ρ h := fun h => by
    rw [hρ]
    exact div_pos (norm_pos_iff.2 (hn1 h)) (norm_pos_iff.2 (hn0 h))
  refine ⟨hρm, hρ0, ?_⟩
  set incl : orbitalsOf M ({x} : Finset σ) → orbitalsOf M Ω := fun b => ⟨b.1, by
    have h1 := (Finset.mem_product.1 b.2).1
    rw [Finset.mem_singleton] at h1
    exact Finset.mem_product.2 ⟨by rwa [h1], Finset.mem_univ _⟩⟩ with hincl
  have hpi : ∀ b, (incl b).1.1 = x := fun b => by
    have h1 := (Finset.mem_product.1 b.2).1
    rwa [Finset.mem_singleton] at h1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : orbitalsOf M ({x} : Finset σ) ≃ {a : orbitalsOf M Ω // a.1.1 = x},
      ∀ b, (ψ b).1.1 = b.1 := by
    refine ⟨Equiv.ofBijective (fun b => ⟨incl b, hpi b⟩) ⟨fun a b hab => ?_, fun z => ?_⟩, fun b => rfl⟩
    · have := congrArg (fun z : {a : orbitalsOf M Ω // a.1.1 = x} => z.1.1) hab
      exact Subtype.ext this
    · exact ⟨⟨z.1.1, Finset.mem_product.2 ⟨Finset.mem_singleton.2 z.2, Finset.mem_univ _⟩⟩, rfl⟩
  set Φ : Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ := -matImPart E with hΦ
  set Ψ : Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ := E + Complex.I • Φ with hΨ
  have hΦp : Φ.PosSemidef := by
    have h2 := hE.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hc.le))
    rwa [sub_add_cancel] at h2
  have hΨh : Ψ.IsHermitian := (herm_split E).1
  have hEΨ : E = Ψ - Complex.I • Φ := by rw [hΨ, add_sub_cancel_right]
  have hb := hB σ G _ hlaw x (Ψ.submatrix ψ ψ) (Φ.submatrix ψ ψ) (hΨh.submatrix _) (hΦp.submatrix _)
  set f : Matrix (σ × Fin M) (σ × Fin M) ℂ → ℝ≥0∞ := fun H =>
    (‖(Ψ.submatrix ψ ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ.submatrix ψ ψ -
        Complex.I • (1 : Matrix _ _ ℂ)).det‖ₑ /
      ‖(Ψ.submatrix ψ ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ.submatrix ψ ψ).det‖ₑ) ^ (1 / 8 : ℝ)
    with hf
  have hfm : Measurable f := by
    have hent : ∀ i j : orbitalsOf M ({x} : Finset σ),
        Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => compress H (orbitalsOf M {x}) i j :=
      fun i j => (measurable_pi_apply j.1).comp (measurable_pi_apply i.1)
    refine (Measurable.div ?_ ?_).pow_const _
    · exact (measurable_entries_det fun i j => (((hent i j).const_add _).sub_const _).sub_const _).enorm
    · exact (measurable_entries_det fun i j => ((hent i j).const_add _).sub_const _).enorm
  have hmp := measurePreserving_restrict (ι' := orbitalsOf M Ω) (ι := σ × Fin M) (f := Subtype.val)
    Subtype.val_injective
  have hρf : ∀ g : (σ × Fin M) × (σ × Fin M) → ℝ, f (gaussMatOfNoise sd g) =
      ENNReal.ofReal (ρ (fun q => g (Prod.map Subtype.val Subtype.val q)) ^ (1 / 8 : ℝ)) := by
    intro g
    obtain ⟨h', hh'⟩ : ∃ h' : orbitalsOf M Ω × orbitalsOf M Ω → ℝ, h' = fun q => g (Prod.map Subtype.val Subtype.val q) :=
      ⟨_, rfl⟩
    rw [← hh']
    have hcomp : compress (gaussMatOfNoise sd g) (orbitalsOf M {x}) = (Ax h').submatrix ψ ψ := by
      ext i j
      have hi : ((ψ i).1.1 : σ × Fin M) = i.1 := hψ i
      have hj : ((ψ j).1.1 : σ × Fin M) = j.1 := hψ j
      simp only [hAx, hh', Matrix.submatrix_apply, compress, rectBlock, gaussMatOfNoise, Prod.map, hi, hj]
    have key : ∀ t : ℂ, (Ψ.submatrix ψ ψ + compress (gaussMatOfNoise sd g) (orbitalsOf M {x}) -
        Complex.I • Φ.submatrix ψ ψ - t • (1 : Matrix _ _ ℂ)).det = (Ax h' + E - t • 1).det := by
      intro t
      rw [← Matrix.det_submatrix_equiv_self ψ (Ax h' + E - t • 1), hcomp]
      congr 1
      conv_rhs => rw [hEΨ]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
        ψ.injective.eq_iff]
      ring
    have k0 := key 0
    rw [zero_smul, sub_zero, zero_smul, sub_zero] at k0
    simp only [hf]
    rw [key, k0, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos (norm_pos_iff.2 (hn0 h')),
      ← hρ, ENNReal.ofReal_rpow_of_nonneg (hρ0 h').le (by norm_num)]
  rw [← hmp.lintegral_comp (hρm.pow_const _).ennreal_ofReal]
  simp only [← hρf]
  rw [gaussMatLaw, lintegral_map hfm (continuous_gauss sd).measurable] at hb
  exact hb

/-- One term of the telescoping sum (9.23). -/
lemma one_site {cg Cg : ℝ} {G : SimpleGraph σ} {sd : σ × Fin M → σ × Fin M → ℝ} (hsd : ∀ a b, sd a b = sd b a)
    (hlaw : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd)) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hB : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) (μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ)),
      M5.IsBlockGaussianLaw G cg Cg M μ → ∀ (x : σ) (Ψ Φ : Matrix (orbitalsOf M {x}) (orbitalsOf M {x}) ℂ),
      Ψ.IsHermitian → Φ.PosSemidef →
      ∫⁻ H, (‖(Ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ - Complex.I • (1 : Matrix _ _ ℂ)).det‖ₑ /
          ‖(Ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ).det‖ₑ) ^ (1 / 8 : ℝ) ∂μ ≤
        ENNReal.ofReal (Real.exp (Cb * M)))
    {x : σ} (hx : x ∈ Ω) (B₀ B₁ : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ)
    (hB1 : B₁ = B₀ - Complex.I • Matrix.diagonal fun a : orbitalsOf M Ω => if a.1.1 = x then 1 else 0) {c : ℝ}
    (hc : 0 < c)
    (hacc : ∀ h, (-matImPart (gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h + B₀) -
      (c : ℂ) • 1).PosSemidef)
    (hdet1 : ∀ h, (gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h + B₁).det ≠ 0)
    (hi0 : Integrable (ld (fun a b : orbitalsOf M Ω => sd a.1 b.1) B₀)
      (stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω)))
    (hi1 : Integrable (ld (fun a b : orbitalsOf M Ω => sd a.1 b.1) B₁)
      (stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω))) :
    ∫ h, ld (fun a b : orbitalsOf M Ω => sd a.1 b.1) B₁ h ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) -
        ∫ h, ld (fun a b : orbitalsOf M Ω => sd a.1 b.1) B₀ h
          ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) ≤ 8 * (Cb * M) := by
  obtain ⟨sdα, hsdα⟩ : ∃ sdα : orbitalsOf M Ω → orbitalsOf M Ω → ℝ, sdα = fun a b => sd a.1 b.1 := ⟨_, rfl⟩
  rw [← hsdα]
  simp only [← hsdα] at hacc hdet1 hi0 hi1
  have hdet0 : ∀ h, (gaussMatOfNoise sdα h + B₀).det ≠ 0 := fun h => det_ne_zero_of_neg_im hc (hacc h)
  have hΔi : Integrable (fun h => ld sdα B₁ h - ld sdα B₀ h) (stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω)) :=
    hi1.sub hi0
  rw [← integral_sub hi1 hi0]
  obtain ⟨p, hp⟩ : ∃ p : orbitalsOf M Ω → Prop, p = fun a => a.1.1 = x := ⟨_, rfl⟩
  have _ : DecidablePred p := fun a => by
    rw [hp]
    infer_instance
  obtain ⟨S, hS⟩ : ∃ S : Finset (orbitalsOf M Ω × orbitalsOf M Ω), S = (Finset.univ.filter fun a : orbitalsOf M Ω => a.1.1 = x) ×ˢ
        (Finset.univ.filter fun a : orbitalsOf M Ω => a.1.1 = x) :=
    ⟨_, rfl⟩
  obtain ⟨hri, hr⟩ := integral_resample S hΔi
  rw [hr]
  refine (integral_mono hri (integrable_const (8 * (Cb * M))) fun h => ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  set e : {a : orbitalsOf M Ω // a.1.1 = x} ⊕ {a : orbitalsOf M Ω // ¬ a.1.1 = x} ≃ orbitalsOf M Ω :=
    Equiv.sumCompl fun a : orbitalsOf M Ω => a.1.1 = x with he
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = gaussMatOfNoise sdα h + B₀ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // ¬ a.1.1 = x} ℂ,
      Q = M0.submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Matrix {a : orbitalsOf M Ω // ¬ a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ,
      R = M0.submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix {a : orbitalsOf M Ω // ¬ a.1.1 = x} {a : orbitalsOf M Ω // ¬ a.1.1 = x} ℂ,
      D = M0.submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ,
      E = B₀.submatrix Subtype.val Subtype.val - Q * D⁻¹ * R := ⟨_, rfl⟩
  obtain ⟨Ax, hAx⟩ : ∃ Ax : (orbitalsOf M Ω × orbitalsOf M Ω → ℝ) →
      Matrix {a : orbitalsOf M Ω // a.1.1 = x} {a : orbitalsOf M Ω // a.1.1 = x} ℂ,
      Ax = fun h' => (gaussMatOfNoise sdα h').submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  have haccM : (-matImPart M0 - (c : ℂ) • 1).PosSemidef := hM0 ▸ hacc h
  have hDacc : (-matImPart D - (c : ℂ) • 1).PosSemidef := by
    have h1 := haccM.submatrix (Subtype.val : {a : orbitalsOf M Ω // ¬ a.1.1 = x} → orbitalsOf M Ω)
    have e1 : (-matImPart M0 - (c : ℂ) • (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ)).submatrix
        (Subtype.val : {a : orbitalsOf M Ω // ¬ a.1.1 = x} → orbitalsOf M Ω) Subtype.val =
          -matImPart D - (c : ℂ) • 1 := by
      ext a b
      simp only [hD, matImPart, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.val_inj]
    rwa [e1] at h1
  have hDd : D.det ≠ 0 := det_ne_zero_of_neg_im hc hDacc
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 hDd
  have hblock : ∀ (h' : orbitalsOf M Ω × orbitalsOf M Ω → ℝ) (t : ℂ),
      (gaussMatOfNoise sdα (S.piecewise h' h) + B₀ -
          t • Matrix.diagonal (fun a : orbitalsOf M Ω => if a.1.1 = x then 1 else 0)).submatrix e e =
        Matrix.fromBlocks (Ax h' + B₀.submatrix Subtype.val Subtype.val - t • 1) Q R D := by
    intro h' t
    have hmem : ∀ a b : orbitalsOf M Ω, a.1.1 = x → b.1.1 = x →
        gaussMatOfNoise sdα (S.piecewise h' h) a b = gaussMatOfNoise sdα h' a b := by
      intro a b ha hb
      have h1 : a ∈ Finset.univ.filter (fun a : orbitalsOf M Ω => a.1.1 = x) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
      have h2 : b ∈ Finset.univ.filter (fun a : orbitalsOf M Ω => a.1.1 = x) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
      rw [hS]
      exact gauss_piecewise_mem sdα (Finset.mem_product.2 ⟨h1, h2⟩) (Finset.mem_product.2 ⟨h2, h1⟩) h h'
    have hnot : ∀ a b : orbitalsOf M Ω, ¬ a.1.1 = x ∨ ¬ b.1.1 = x →
        gaussMatOfNoise sdα (S.piecewise h' h) a b = gaussMatOfNoise sdα h a b := by
      intro a b hab
      have hm : ∀ u v : orbitalsOf M Ω, (u, v) ∈ S → u.1.1 = x ∧ v.1.1 = x := by
        intro u v huv
        rw [hS] at huv
        have h1 := Finset.mem_product.1 huv
        exact ⟨(Finset.mem_filter.1 h1.1).2, (Finset.mem_filter.1 h1.2).2⟩
      refine gauss_piecewise_notMem sdα (fun h1 => ?_) (fun h1 => ?_) h h'
      · exact hab.elim (fun k => k (hm _ _ h1).1) fun k => k (hm _ _ h1).2
      · exact hab.elim (fun k => k (hm _ _ h1).2) fun k => k (hm _ _ h1).1
    ext (a | a) (b | b)
    · have h1 : (a.1 = b.1) = (a = b) := propext Subtype.val_inj
      simp only [he, hAx, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Equiv.sumCompl_apply_inl, hmem a.1 b.1 a.2 b.2, Matrix.one_apply, Matrix.diagonal_apply,
        h1, a.2, ite_true]
    · have h1 : a.1 ≠ b.1 := fun h => b.2 (h ▸ a.2)
      simp only [he, hQ, hM0, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, hnot a.1 b.1 (Or.inr b.2),
        Matrix.diagonal_apply_ne _ h1, smul_zero, sub_zero]
    · have h1 : a.1 ≠ b.1 := fun h => a.2 (h.symm ▸ b.2)
      simp only [he, hR, hM0, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, hnot a.1 b.1 (Or.inl a.2),
        Matrix.diagonal_apply_ne _ h1, smul_zero, sub_zero]
    · have h0 : (Matrix.diagonal fun a : orbitalsOf M Ω => if a.1.1 = x then (1 : ℂ) else 0) a.1 b.1 = 0 := by
        rw [Matrix.diagonal_apply]
        split_ifs with k1 k2
        · exact absurd k2 a.2
        all_goals rfl
      simp only [he, hD, hM0, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Equiv.sumCompl_apply_inr, hnot a.1 b.1 (Or.inl a.2), h0, smul_zero, sub_zero]
  have hschur : ∀ (h' : orbitalsOf M Ω × orbitalsOf M Ω → ℝ) (t : ℂ),
      (gaussMatOfNoise sdα (S.piecewise h' h) + B₀ -
          t • Matrix.diagonal (fun a : orbitalsOf M Ω => if a.1.1 = x then 1 else 0)).det =
        D.det * (Ax h' + E - t • 1).det := by
    intro h' t
    have := Matrix.invertibleOfIsUnitDet D hDu
    rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
    congr 2
    rw [hE]
    abel
  have h0 : ∀ h', (gaussMatOfNoise sdα (S.piecewise h' h) + B₀).det = D.det * (Ax h' + E).det := by
    intro h'
    have := hschur h' 0
    rwa [zero_smul, sub_zero, zero_smul, sub_zero] at this
  have h1 : ∀ h', (gaussMatOfNoise sdα (S.piecewise h' h) + B₁).det = D.det * (Ax h' + E - Complex.I • 1).det := by
    intro h'
    rw [hB1, ← add_sub_assoc, hschur]
  have hn0 : ∀ h', (Ax h' + E).det ≠ 0 := fun h' hz => hdet0 (S.piecewise h' h) (by rw [h0, hz, mul_zero])
  have hn1 : ∀ h', (Ax h' + E - Complex.I • 1).det ≠ 0 := fun h' hz =>
    hdet1 (S.piecewise h' h) (by rw [h1, hz, mul_zero])
  have hEacc : (-matImPart E - (c : ℂ) • 1).PosSemidef := by
    have h2 := haccM.submatrix e
    have e1 : (-matImPart M0 - (c : ℂ) • (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ)).submatrix e e =
        -matImPart (M0.submatrix e e) - (c : ℂ) • 1 := by
      ext a b
      simp only [matImPart, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff]
    have e2 : M0.submatrix e e = Matrix.fromBlocks (M0.submatrix Subtype.val Subtype.val) Q R D := by
      rw [hQ, hR, hD]
      ext (a | a) (b | b) <;> rfl
    rw [e1, e2] at h2
    have h3 := accretive_schur hc.le hDu h2
    have e3 : M0.submatrix Subtype.val Subtype.val - Q * D⁻¹ * R = Ax h + E := by
      have : M0.submatrix (Subtype.val : {a : orbitalsOf M Ω // a.1.1 = x} → orbitalsOf M Ω) Subtype.val =
          Ax h + B₀.submatrix Subtype.val Subtype.val := by
        rw [hM0, hAx]
        rfl
      rw [this, hE]
      abel
    have hAxh : (Ax h).IsHermitian := by
      rw [hAx]
      exact (gauss_isHermitian (fun a b => by rw [hsdα]; exact hsd _ _) h).submatrix _
    rwa [e3, matImPart_add_isHermitian hAxh] at h3
  obtain ⟨hρm, hρ0, hint⟩ := block_moment (Ω := Ω) hsd hlaw hB hx E hc hEacc Ax
    (fun h' => by rw [hAx, hsdα]) (fun h' => ‖(Ax h' + E - Complex.I • 1).det‖ / ‖(Ax h' + E).det‖) fun _ => rfl
  have hΔρ : ∀ h', ld sdα B₁ (S.piecewise h' h) - ld sdα B₀ (S.piecewise h' h) =
      Real.log (‖(Ax h' + E - Complex.I • 1).det‖ / ‖(Ax h' + E).det‖) := by
    intro h'
    unfold ld
    rw [h0, h1, norm_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hDd) (norm_ne_zero_iff.2 (hn1 h')),
      Real.log_mul (norm_ne_zero_iff.2 hDd) (norm_ne_zero_iff.2 (hn0 h')),
      Real.log_div (norm_ne_zero_iff.2 (hn1 h')) (norm_ne_zero_iff.2 (hn0 h'))]
    ring
  simp only [hΔρ]
  exact integral_log_le _ hρm hρ0 (mul_nonneg hCb (Nat.cast_nonneg _)) hint

end OneSite

/-- **The core of the moment bound for `ς(Y)`**: an imaginary shift of a determinant on all of `Ω`, uniformly in the
accretive offset. -/
lemma shift_moment (hBlock : QD.M5Block.Stmt) (hGroups : QD.M5Groups.Stmt) (cg Cg : ℝ) (hcg : 0 < cg) (hC : cg ≤ Cg) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ)
      (sd : σ × Fin M → σ × Fin M → ℝ), M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd) →
      ∀ (Ω : Finset σ) (F : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ) (c : ℝ), 0 < c →
      (-matImPart F - (c : ℂ) • (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ)).PosSemidef →
      (∀ a b : σ × Fin M, sd a b = sd b a) →
      ∫⁻ h, (‖(gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h + F - Complex.I • 1).det‖ₑ /
          ‖(gaussMatOfNoise (fun a b : orbitalsOf M Ω => sd a.1 b.1) h + F).det‖ₑ) ^ (1 / 8 : ℝ)
          ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) ≤
        ENNReal.ofReal (Real.exp (C * (M * Ω.card))) := by
  obtain ⟨Cb, hCb, M₀, hB⟩ := hBlock cg Cg hcg hC
  obtain ⟨Ca, hCa, hG⟩ := hGroups (1 / 4) (by norm_num) (by norm_num)
  have hlog : 0 ≤ Real.log (max 1 Ca) := Real.log_nonneg (le_max_left _ _)
  refine ⟨Cb + Ca / 8 + Real.log (max 1 Ca), by positivity, M₀, ?_⟩
  intro M hM σ _ _ G sd hlaw Ω F c hc hF hsd
  obtain ⟨sdα, hsdα⟩ : ∃ sdα : orbitalsOf M Ω → orbitalsOf M Ω → ℝ, sdα = fun a b => sd a.1 b.1 := ⟨_, rfl⟩
  rw [← hsdα]
  have hsdα' : ∀ a b, sdα a b = sdα b a := fun a b => by
    rw [hsdα]
    exact hsd _ _
  obtain ⟨B, hBdef⟩ : ∃ B : Finset σ → Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ, B = fun T =>
      F - Complex.I • Matrix.diagonal (fun a : orbitalsOf M Ω => (((if a.1.1 ∈ T then 1 else 0) : ℝ) : ℂ)) :=
    ⟨_, rfl⟩
  have hacc : ∀ h T, (-matImPart (gaussMatOfNoise sdα h + B T) - (c : ℂ) • 1).PosSemidef := by
    intro h T
    rw [hBdef]
    exact accretive_sub (gauss_isHermitian hsdα' h) hF _ fun a => by split_ifs <;> norm_num
  have hdet : ∀ h T, (gaussMatOfNoise sdα h + B T).det ≠ 0 := fun h T => det_ne_zero_of_neg_im hc (hacc h T)
  have hdetB : ∀ T, (B T).det ≠ 0 := by
    intro T
    have h := hdet 0 T
    have h0 : gaussMatOfNoise sdα 0 = 0 := by
      ext a b
      simp [gaussMatOfNoise]
    rwa [h0, zero_add] at h
  have hgd := fun T => groups_det (α := orbitalsOf M Ω) (hG := hG) sdα (B T) (hdetB T)
  have hsum : ∀ (T : Finset σ) a b, Measurable fun h => (gaussMatOfNoise sdα h + B T) a b :=
    fun T a b => (measurable_gauss sdα a b).add_const _
  have step : ∀ x ∈ Ω, ∀ T : Finset σ, x ∉ T →
      ∫ h, ld sdα (B (insert x T)) h ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) -
        ∫ h, ld sdα (B T) h ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) ≤ 8 * (Cb * M) := by
    intro x hx T hxT
    obtain ⟨_, _, _, _, hi1, _, _⟩ := hgd (insert x T)
    obtain ⟨_, _, _, _, hi0, _, _⟩ := hgd T
    have hins : B (insert x T) = B T - Complex.I • Matrix.diagonal
        (fun a : orbitalsOf M Ω => if a.1.1 = x then 1 else 0) := by
      have e1 : (Matrix.diagonal fun a : orbitalsOf M Ω => (((if a.1.1 ∈ insert x T then 1 else 0) : ℝ) : ℂ)) =
          (Matrix.diagonal fun a : orbitalsOf M Ω => (((if a.1.1 ∈ T then 1 else 0) : ℝ) : ℂ)) +
            Matrix.diagonal fun a : orbitalsOf M Ω => if a.1.1 = x then 1 else 0 := by
        rw [Matrix.diagonal_add]
        congr 1
        funext a
        by_cases h1 : a.1.1 = x
        · simp [h1, hxT]
        · simp [h1]
      simp only [hBdef]
      rw [e1, smul_add]
      abel
    subst hsdα
    exact one_site hsd hlaw hCb.le (hB M hM) hx (B T) (B (insert x T)) hins hc (fun h => hacc h T)
      (fun h => hdet h (insert x T)) hi0 hi1
  have tele : ∀ T : Finset σ, T ⊆ Ω →
      ∫ h, ld sdα (B T) h ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) -
        ∫ h, ld sdα (B ∅) h ∂stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω) ≤ 8 * (Cb * M) * T.card := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert x T hx ih =>
      intro hsub
      have h1 := step x (hsub (Finset.mem_insert_self _ _)) T hx
      have h2 := ih ((Finset.subset_insert _ _).trans hsub)
      rw [Finset.card_insert_of_notMem hx, Nat.cast_add_one]
      linarith
  obtain ⟨N1, hN1, hf2, _, _, hlow, _⟩ := hgd Ω
  obtain ⟨N0, hN0, _, hinv, _, _, hup⟩ := hgd ∅
  have hcard : Fintype.card (orbitalsOf M Ω) = M * Ω.card := card_orbitals M Ω
  have hBΩ : B Ω = F - Complex.I • 1 := by
    simp only [hBdef]
    congr 2
    rw [← Matrix.diagonal_one]
    congr 1
    funext a
    rw [ite_eq_left (Finset.mem_product.1 a.2).1, Complex.ofReal_one]
  have hB0 : B ∅ = F := by
    simp [hBdef]
  have htele := tele Ω subset_rfl
  have hN : N1 / N0 ≤ Real.exp ((8 * Cb + Ca) * (M * Ω.card : ℕ)) := by
    have h1 : Real.log N1 - Real.log N0 ≤ (8 * Cb + Ca) * (M * Ω.card : ℕ) := by
      rw [hcard] at hlow
      have e : 8 * (Cb * M) * Ω.card = 8 * Cb * (M * Ω.card : ℕ) := by
        push_cast
        ring
      linarith
    rw [← Real.log_le_iff_le_exp (div_pos hN1 hN0), Real.log_div hN1.ne' hN0.ne']
    exact h1
  have hq := quotient_bound (P := stdGaussianVec (orbitalsOf M Ω × orbitalsOf M Ω))
    (fun h => ‖(gaussMatOfNoise sdα h + B Ω).det‖ₑ) (fun h => ‖(gaussMatOfNoise sdα h + B ∅).det‖ₑ)
    (measurable_entries_det (hsum Ω)).enorm (measurable_entries_det (hsum ∅)).enorm
    (fun h => enorm_ne_zero.2 (hdet h ∅)) (fun _ => enorm_ne_top) (fun _ => enorm_ne_top) hN1 hN0
    (pow_nonneg hCa.le (Fintype.card (orbitalsOf M Ω))) hf2 hinv
  simp only [add_sub_assoc, ← hBΩ]
  rw [← hB0]
  refine hq.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcard]
  have h1 : (N1 / N0) ^ (1 / 8 : ℝ) ≤ Real.exp ((8 * Cb + Ca) * (M * Ω.card : ℕ) / 8) := by
    refine (Real.rpow_le_rpow (div_pos hN1 hN0).le hN (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul, mul_one_div]
  have h2 : (1 + Ca ^ (M * Ω.card)) / 2 ≤ Real.exp (Real.log (max 1 Ca) * (M * Ω.card : ℕ)) := by
    have h3 : Real.exp (Real.log (max 1 Ca) * (M * Ω.card : ℕ)) = max 1 Ca ^ (M * Ω.card) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    have h4 : Ca ^ (M * Ω.card) ≤ max 1 Ca ^ (M * Ω.card) := pow_le_pow_left₀ hCa.le (le_max_right _ _) _
    have h5 : (1 : ℝ) ≤ max 1 Ca ^ (M * Ω.card) := one_le_pow₀ (le_max_left _ _)
    rw [h3]
    linarith
  refine (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

end QD.M5Minors
