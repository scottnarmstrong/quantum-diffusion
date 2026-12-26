module

public import QD.Proofs.PHomresp.StatSide
public import QD.Proofs.PHomresp.Gradient
public import QD.Lib.StatField

/-!
# Proposition 16.3: the corrector fields at the sample and the rows of `B_J` on `q` (proof of Proposition 16.3)

The corrected fields `p̃^{(i)} = (eᵢ + ∂v^{(i)}, w^{(i)})` of `QD.M11Correctors.Stmt` (`ptOf`) at the shifted samples are the
fields `corrField` of the trial pair (`corrField_eq`), so `q = ∑ᵢ Ψ̃_{r,i} p̃^{(i)}` is `qField` (`qField_eq`). With the residual
equations (16.26) and the translation covariance of the kernel, the complex rows of `B_J` on `q` are
`∑ᵢ ψᵢ (Aeᵢ + ∂*·Σᵢ + Yᵢ)` plus the commutators (`capply_qField`); the sesquilinear stationary form against a test field follows
(`sesq_statFormB_qField`).
-/

@[expose] public section

namespace QD.PHomresp


variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M}

open QD.Lib.StatField
open scoped Matrix

/-- The corrected fields `p̃^{(i)}` (the expression of `QD.M11Correctors.Stmt`). -/
noncomputable def ptOf (v w : Fin 3 → Input M → ℝ) : Fin 3 → Input M → Option (Fin 3) → ℝ := fun i ω c =>
  match c with
  | some i' => (Pi.single i 1 : Fin 3 → ℝ) i' + fieldGrad inputShift (v i) ω i'
  | none => w i ω

/-- A stationary scalar field at the shifted samples. -/
def atS (F : Input M → ℝ) (ω : Input M) (x : Site) : ℝ := F (inputShift x ω)

lemma corrField_eq (v w : Fin 3 → Input M → ℝ) (ω : Input M) (i : Fin 3) (x : Site) (c : Option (Fin 3)) :
    corrField (fun i => atS (v i) ω) (fun i => atS (w i) ω) i x c = (liftField (ptOf v w i) ω x c : ℂ) := by
  cases c with
  | none => rfl
  | some i' =>
    simp only [corrField, liftField, ptOf, atS, fieldGrad, LinearMap.coe_mk, AddHom.coe_mk, shift_shift, Pi.single_apply]
    by_cases h : i = i'
    · subst h
      simp
      ring
    · simp [h, Ne.symm h]

lemma qField_eq (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (v w : Fin 3 → Input M → ℝ) (ω : Input M) :
    qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω) =
      fun x c => ∑ i, psiD r Ψ i x * (liftField (ptOf v w i) ω x c : ℂ) := by
  funext x c
  simp only [qField, corrField_eq]

variable {R : ℕ}

lemma capply_sum (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (F : Fin 3 → CField) : capply sol E J ω (fun x c => ∑ i, F i x c) = fun x c => ∑ i, capply sol E J ω (F i) x c := by
  have hre : reF (fun x c => ∑ i, F i x c) = ∑ i, reF (F i) := by
    funext x c
    simp [reF, Complex.re_sum]
  have him : imF (fun x c => ∑ i, F i x c) = ∑ i, imF (F i) := by
    funext x c
    simp [imF, Complex.im_sum]
  funext x c
  rw [capply, hre, him, statApplyLattice_sum hrange, statApplyLattice_sum hrange]
  simp only [Finset.sum_apply, capply]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The complex commutator of `ψ` with the rows on `P`. -/
noncomputable def commC (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (ψ : Site → ℂ) (P : EdgeScalarField Site) : CField :=
  fun x c => (comm sol E J ω (fun y => (ψ y).re) P x c : ℂ) + Complex.I * (comm sol E J ω (fun y => (ψ y).im) P x c : ℂ)

/-- The main part of the residual of the `i`-th corrector at `ω'`. -/
noncomputable def mainRes (A : Matrix (Fin 3) (Fin 3) ℝ) (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (i : Fin 3) (ω' : Input M) :
    Option (Fin 3) → ℝ := fun c =>
  match c with
  | some i' => (A *ᵥ Pi.single i 1) i' + tensorDiv inputShift (Sig i) ω' i'
  | none => 0

/-- **The complex rows of `B_J` on `q`.** -/
theorem capply_qField (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (v w : Fin 3 → Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c) (x : Site) (c : Option (Fin 3)) :
    capply sol E J ω (qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) x c =
      ∑ i, (psiD r Ψ i x * ((mainRes A Sig i (inputShift x ω) c + Y i (inputShift x ω) c : ℝ) : ℂ) +
        commC sol E J ω (psiD r Ψ i) (liftField (ptOf v w i) ω) x c) := by
  rw [qField_eq, capply_sum hrange]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [capply_mul, statApplyLattice_lift hcov, hres]
  rfl

end QD.PHomresp
