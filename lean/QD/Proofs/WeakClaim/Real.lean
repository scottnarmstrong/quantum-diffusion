module

public import QD.Defs.M11.Cube
public import QD.Defs.Setting.Inputs
public import QD.Lib.Resolvent
public import QD.Lib.ModDirection
public import QD.Lib.SmoothForm

/-!
# Claim `WeakClaim`: the matrices of §16 are real (§16 to §16.1, §16.2, §16.3)

At a real energy the comparison matrix `𝒞` is fixed by complex conjugation: the average, the transform, the walk and
`X⁺ = 𝒳(G, G^*)` are real, and conjugation commutes with the matrix inverse. The energy `ℰ_τ` of the cube walk is symmetric and
has zero row sums.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.WeakClaim

variable {Λ : Finset Site}

/-- The comparison matrix `𝒞` of the cube has real entries. -/
lemma slidingComparison_im {M : ℕ} (S : Matrix Λ Λ ℝ) (ℓ : ℕ) (τ vstar : ℝ) (g : Λ → ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    (slidingComparison S (slidingAverage Λ ℓ) τ vstar g G x y).im = 0 := by
  set f : Matrix Λ Λ ℂ →+* Matrix Λ Λ ℂ := (starRingEnd ℂ).mapMatrix with hf
  have hinv : ∀ A : Matrix Λ Λ ℂ, f A⁻¹ = (f A)⁻¹ := fun A => (QD.Lib.map_star_inv A).symm
  have htr : ∀ A, f Aᵀ = (f A)ᵀ := fun _ => rfl
  have hsmul : ∀ (t : ℝ) (A : Matrix Λ Λ ℂ), f ((t : ℂ) • A) = (t : ℂ) • f A := fun t A => by
    ext i j
    simp [hf]
  have h𝒬 : f (slidingAverage Λ ℓ) = slidingAverage Λ ℓ := by
    ext i j
    simp only [hf, RingHom.mapMatrix_apply, Matrix.map_apply, slidingAverage]
    split_ifs
    · rw [map_inv₀, map_natCast]
    · rw [map_zero]
  have hD : f (Matrix.diagonal fun x => ((massRatio g vstar x : ℝ) : ℂ) - 1) =
      Matrix.diagonal fun x => ((massRatio g vstar x : ℝ) : ℂ) - 1 := by
    rw [hf, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    simp only [map_sub, map_one, Complex.conj_ofReal]
  have hS : f (cplx S) = cplx S := by
    ext i j
    simp [hf, cplx]
  have hX : f (twoRes G Gᴴ) = twoRes G Gᴴ := by
    ext i j
    rw [hf, RingHom.mapMatrix_apply, Matrix.map_apply, QD.Lib.Resolvent.twoRes_conjTranspose, Complex.conj_ofReal]
  have h : f (slidingComparison S (slidingAverage Λ ℓ) τ vstar g G) =
      slidingComparison S (slidingAverage Λ ℓ) τ vstar g G := by
    unfold slidingComparison comparisonC slidingTransform transfer
    simp only [map_mul, map_sub, map_add, map_one, htr, hinv, hsmul, h𝒬, hD, hS, hX]
  exact Complex.conj_eq_iff_im.1 (congrFun (congrFun h x) y)

/-- The energy `ℰ_τ` of the cube walk is symmetric and `ℰ_τ 𝟙 = 0`. -/
lemma energyForm_symm_one {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J : ℝ} (hJ : 0 < J) :
    (energyForm (walkMatrix c Λ) (tauOf J) 0)ᵀ = energyForm (walkMatrix c Λ) (tauOf J) 0 ∧
      energyForm (walkMatrix c Λ) (tauOf J) 0 *ᵥ (fun _ => 1) = 0 := by
  have hS := QD.Lib.Smooth.isWalk_walkMatrix (Λ := Λ) c hc hdeg
  rw [QD.Lib.Smooth.energyForm_eq_phi hS hJ]
  constructor
  · have hsymm : (cplx (walkMatrix c Λ))ᵀ = cplx (walkMatrix c Λ) := by
      ext x y
      simp [cplx, hS.symm x y]
    rw [QD.Lib.Smooth.phi, QD.Lib.Smooth.smo, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_nonsing_inv,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hsymm]
  · rw [QD.Lib.Smooth.phi_mulVec, QD.Lib.Smooth.smo_one hS, sub_self]

end QD.WeakClaim
