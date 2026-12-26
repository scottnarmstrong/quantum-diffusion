module

public import QD.Lib.Coeff
public import QD.Lib.Resolvent
public import QD.Lib.ModDirection
public import QD.Lib.MatrixBasics
public import QD.Lib.LocalityData

/-!
# Lemma 10.7, Step 3 (generic): the Jacobian has a bounded condition number (proof of Lemma 10.7)

"Indeed, `‖G‖ ≤ Ch² ≤ CM^{2b}`, and the matrices inverted after `G` in (10.12), (10.26) and (10.28) and
their inverses have bounded norms."

For the Jacobian `Z = 1 - τX⁺⁺S` of (10.12) the inverse bound `‖𝓘‖ ≤ C` and `τ‖X⁺‖ ≤ C` are (10.13)
(`M6ToStopClaim`). The matrix itself is bounded by the Hilbert–Schmidt comparison `|X⁺⁺_{xy}| ≤ (X⁺_{xy} + X⁺_{yx})/2`,
which
gives `‖X⁺⁺‖ ≤ ‖X⁺‖` (`norm_twoRes_self_le`). The adjoint orientation `1 - τ𝒳(G^*, G^*)S` is the entrywise conjugate.

* `norm_le_of_entry_le`: entrywise domination by a nonnegative real kernel bounds the operator norm.
* `norm_twoRes_self_le : ‖twoRes G G‖ ≤ ‖twoRes G Gᴴ‖`.
* `normInv_of_le`: `‖Z‖, ‖Z⁻¹‖ ≤ A ≤ W^K` gives `NormInv W K A Z` (for the continuation and transfer factors).
* `normInv_jacobian`: `QD.Lib.Locality.NormInv W K (1 + C)` of `1 - τ𝒳(G', G')S` for `G' ∈ {G, G^*}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Entrywise domination by a real kernel bounds the operator norm. -/
lemma norm_le_of_entry_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (K : Matrix n n ℝ)
    (hK : ∀ x y, ‖A x y‖ ≤ K x y) : ‖A‖ ≤ ‖cplx K‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 fun y => ((‖v.ofLp y‖ : ℝ) : ℂ) with hw
  have hwv : ‖w‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [hw, Complex.norm_real, norm_norm]
  have hpt : ∀ x, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ≤
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K) w).ofLp x‖ := by
    intro x
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, hw, cplx, Matrix.map_apply]
    have e : ∑ y, ((K x y : ℝ) : ℂ) * ((‖v.ofLp y‖ : ℝ) : ℂ) = ((∑ y, K x y * ‖v.ofLp y‖ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ =>
      mul_nonneg ((norm_nonneg _).trans (hK x y)) (norm_nonneg _))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK x y) (norm_nonneg _)
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K) w‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2)
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K)‖ * ‖w‖ := (Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K)).le_opNorm w
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K)‖ * ‖v‖ := by rw [hwv]

/-- `‖𝒳(G, G)‖ ≤ ‖𝒳(G, G^*)‖`, from `|𝒳(G,G)_{xy}| ≤ (𝒳(G,G^*)_{xy} + 𝒳(G,G^*)_{yx})/2`. -/
lemma norm_twoRes_self_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ‖twoRes G G‖ ≤ ‖twoRes G Gᴴ‖ := by
  set P : Matrix Λ Λ ℝ := fun x y => Lib.Resolvent.blockSq G x y with hP
  have eP : cplx P = twoRes G Gᴴ := by
    ext x y
    rw [Lib.Resolvent.twoRes_conjTranspose]
    rfl
  have hK : ∀ x y, ‖twoRes G G x y‖ ≤ (1 / 2 : ℝ) * (P x y + P y x) := by
    intro x y
    refine (Lib.Resolvent.norm_twoRes_le G G x y).trans ?_
    have h1 := Lib.Resolvent.blockSq_nonneg G x y
    have h2 := Lib.Resolvent.blockSq_nonneg G y x
    have s1 := Real.sq_sqrt h1
    have s2 := Real.sq_sqrt h2
    nlinarith [sq_nonneg (√(Lib.Resolvent.blockSq G x y) - √(Lib.Resolvent.blockSq G y x))]
  have h := norm_le_of_entry_le (twoRes G G) (fun x y => (1 / 2 : ℝ) * (P x y + P y x)) hK
  have e : cplx (fun x y => (1 / 2 : ℝ) * (P x y + P y x) : Matrix Λ Λ ℝ) =
      ((1 / 2 : ℝ) : ℂ) • (cplx P + (cplx P)ᵀ) := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    change ((1 / 2 * (P x y + P y x) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (((P x y : ℝ) : ℂ) + ((P y x : ℝ) : ℂ))
    push_cast
    ring
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), eP] at h
  refine h.trans ?_
  have := norm_add_le (twoRes G Gᴴ) (twoRes G Gᴴ)ᵀ
  have := Lib.MatrixBasics.norm_transpose_le_self (twoRes G Gᴴ)
  linarith

/-- `‖A.map star‖ ≤ ‖A‖`. -/
lemma norm_map_star_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ‖A.map star‖ ≤ ‖A‖ := by
  have e : A.map star = Aᴴᵀ := by
    ext
    simp
  rw [e]
  exact (Lib.MatrixBasics.norm_transpose_le_self _).trans (Matrix.l2_opNorm_conjTranspose A).le

/-- A unit `Z` with `‖Z‖, ‖Z⁻¹‖ ≤ A ≤ W^K` is a normalized inverse (`l = 1`); for `1 - (s'-s)X⁺S`, `1 - (s'-s)SX⁺`
(`continuation_bounds`) and `1 + τ'𝒴(1 - S)` (`transfer_inverse_bounds`). -/
lemma normInv_of_le {Z : Matrix Λ Λ ℂ} {A W K : ℝ} (hU : IsUnit Z) (hZ : ‖Z‖ ≤ A) (hI : ‖Z⁻¹‖ ≤ A) (hW : A ≤ W ^ K) :
    Lib.Locality.NormInv W K A Z := by
  refine ⟨hU, hI.trans hW, 1, one_pos, ?_, ?_⟩
  · simp only [inv_one, Complex.ofReal_one, one_smul]
    exact hZ
  · simp only [Complex.ofReal_one, one_smul]
    exact hI

/-- `1 - τ𝒳(G, G)S` with `‖·⁻¹‖ ≤ C` and `τ‖𝒳(G, G^*)‖ ≤ C`: the matrix is at most `1 + C`. -/
lemma norm_jacobian_le {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ C : ℝ} (hτ : 0 ≤ τ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hX : τ * ‖twoRes G Gᴴ‖ ≤ C) :
    ‖(1 : Matrix Λ Λ ℂ) - (τ : ℂ) • (twoRes G G * cplx S)‖ ≤ 1 + C := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  have h1 := Lib.Coeff.norm_one_le (Λ := Λ)
  have h2 : ‖twoRes G G * cplx S‖ ≤ ‖twoRes G Gᴴ‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_twoRes_self_le G) hS (norm_nonneg _) (norm_nonneg _)).trans
      (le_of_eq (mul_one _)))
  nlinarith [mul_le_mul_of_nonneg_left h2 hτ]

/-- **The Jacobian and its adjoint orientation are normalized inverses** (`NormInv` of Lemma 7.10) from the bounds
`‖𝓘‖ ≤ C`, `τ‖X⁺‖ ≤ C` of (10.13). -/
theorem normInv_jacobian {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ C W K : ℝ} (hτ : 0 ≤ τ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hU : IsUnit (1 - (τ : ℂ) • (twoRes G G * cplx S)))
    (hI : matOpNorm (1 - (τ : ℂ) • (twoRes G G * cplx S))⁻¹ ≤ C) (hX : τ * ‖twoRes G Gᴴ‖ ≤ C) (hW : C ≤ W ^ K) :
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      Lib.Locality.NormInv W K (1 + C) (1 - (τ : ℂ) • (twoRes G' G' * cplx S)) := by
  have hC : 0 ≤ C := (mul_nonneg hτ (norm_nonneg _)).trans hX
  have hZ := norm_jacobian_le hS hτ G hX
  have one : ∀ Z : Matrix Λ Λ ℂ, (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Z = Z := fun Z => by simp
  have one' : ∀ Z : Matrix Λ Λ ℂ, (((1 : ℝ) : ℝ) : ℂ) • Z = Z := fun Z => by simp
  rintro G' (rfl | rfl)
  · refine ⟨hU, hI.trans hW, 1, one_pos, ?_, ?_⟩
    · rw [one]
      exact hZ
    · rw [one']
      exact hI.trans (by linarith)
  · have e : (1 : Matrix Λ Λ ℂ) - (τ : ℂ) • (twoRes Gᴴ Gᴴ * cplx S) =
        ((1 : Matrix Λ Λ ℂ) - (τ : ℂ) • (twoRes G G * cplx S)).map star := by
      rw [Lib.twoRes_conjTranspose, Lib.one_sub_map_star]
    have e' : ∀ A : Matrix Λ Λ ℂ, A.map star = Aᴴᵀ := fun A => by
      ext
      simp
    have ei : (((1 : Matrix Λ Λ ℂ) - (τ : ℂ) • (twoRes G G * cplx S)).map star)⁻¹ =
        ((1 - (τ : ℂ) • (twoRes G G * cplx S))⁻¹).map star := by
      rw [e', e', ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]
    have hU' : IsUnit (((1 : Matrix Λ Λ ℂ) - (τ : ℂ) • (twoRes G G * cplx S)).map star) := by
      rw [e', Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_conjTranspose]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hU).star
    have hI' : matOpNorm (((1 : Matrix Λ Λ ℂ) - (τ : ℂ) • (twoRes G G * cplx S)).map star)⁻¹ ≤ C := by
      rw [ei]
      exact (norm_map_star_le _).trans hI
    rw [e]
    refine ⟨hU', hI'.trans hW, 1, one_pos, ?_, ?_⟩
    · rw [one]
      exact (norm_map_star_le _).trans hZ
    · rw [one']
      exact hI'.trans (by linarith)

end QD.M6Relative
