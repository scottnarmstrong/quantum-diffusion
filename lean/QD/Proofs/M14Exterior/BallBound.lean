module

public import QD.Statements.M14.GaussBallClaim
public import QD.Proofs.M14Exterior.Circ
public import QD.Proofs.M14Exterior.EntrySchur

/-!
# Lemma 19.6, Step 4: the Gaussian ball estimate on a frame

For a standard circular Gaussian vector `ξ` and an orthonormal frame `V` with `k`
columns on which `Y Y^*` is at least `v`, the probability that `|V^* Y ξ|² < ε` is at most `(eε/(kv))^k`: this is
`GaussBallClaim` ((19.3)) for the vector `V V^* Y ξ`, whose covariance is at least `v` on the columns of `V`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- `∑ ‖x_i‖² = Re(x^* x)`. -/
lemma sum_norm_sq_eq {κ : Type*} [Fintype κ] (x : κ → ℂ) : ∑ i, ‖x i‖ ^ 2 = (star x ⬝ᵥ x).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

omit [DecidableEq R] in
/-- An isometry preserves the Euclidean norm. -/
lemma sum_norm_sq_isometry {k : ℕ} {V : Matrix R (Fin k) ℂ} (hV : Vᴴ * V = 1) (u : Fin k → ℂ) :
    ∑ r, ‖(V *ᵥ u) r‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [sum_norm_sq_eq, sum_norm_sq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV,
    Matrix.one_mulVec]

/-- The adjoint of an isometry does not increase the Euclidean norm. -/
lemma sum_norm_sq_adjoint_le {k : ℕ} {V : Matrix R (Fin k) ℂ} (hV : Vᴴ * V = 1) (x : R → ℂ) :
    ∑ i, ‖(Vᴴ *ᵥ x) i‖ ^ 2 ≤ ∑ r, ‖x r‖ ^ 2 := by
  set P := 1 - V * Vᴴ with hP
  have hPP : Pᴴ * P = P := by
    have h1 : Pᴴ = P := by
      rw [hP, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [h1, hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    abel
  have hpos : (P).PosSemidef := hPP ▸ Matrix.posSemidef_conjTranspose_mul_self P
  have h0 := hpos.re_dotProduct_nonneg x
  rw [sum_norm_sq_eq, sum_norm_sq_eq, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hP, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h0
  simp only [RCLike.re_to_complex, Complex.sub_re] at h0
  linarith

omit [DecidableEq R] in
/-- Reindexing the coordinates of a product of laws. -/
lemma map_pi_reindex {n : ℕ} (e : Fin n ≃ R) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin n => μ).map (fun η r => η (e.symm r)) = Measure.pi fun _ : R => μ := by
  have hm : Measurable fun (η : Fin n → ℂ) (r : R) => η (e.symm r) :=
    Measurable.of_eval fun r => measurable_pi_apply _
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun (η : Fin n → ℂ) (r : R) => η (e.symm r)) ⁻¹' Set.univ.pi s = Set.univ.pi fun a => s (e a) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h a => ?_, fun h r => ?_⟩
    · simpa using h (e a)
    · simpa using h (e.symm r)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact Fintype.prod_equiv e _ _ fun a => rfl

omit [DecidableEq R] in
/-- **The Gaussian ball estimate on a frame** ((19.3)). -/
lemma ball_bound (hGB : QD.GaussBallClaim.Stmt) {k : ℕ} (hk : 1 ≤ k) {V : Matrix R (Fin k) ℂ} (hV : Vᴴ * V = 1)
    (Y : Matrix R R ℂ) {v : ℝ} (hv : 0 < v) (hY : (Vᴴ * Y * Yᴴ * V - (v : ℂ) • 1).PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : R => circLaw) {ξ | ∑ i, ‖(Vᴴ *ᵥ (Y *ᵥ ξ)) i‖ ^ 2 < ε} ≤
      ENNReal.ofReal ((Real.exp 1 * ε / (k * v)) ^ k) := by
  classical
  set n := Fintype.card R with hn
  set e : Fin n ≃ R := (Fintype.equivFin R).symm with he
  set X : Matrix R R ℂ := V * Vᴴ * Y with hX
  set Rn : Matrix (Fin n) (Fin n) ℂ := X.submatrix e e with hRn
  set Vn : Matrix (Fin n) (Fin k) ℂ := V.submatrix e id with hVndef
  have hVn : Vnᴴ * Vn = 1 := by
    rw [hVndef, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV]
    exact Matrix.submatrix_id_id 1
  have hXX : Vᴴ * X * Xᴴ * V = Vᴴ * Y * Yᴴ * V := by
    rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, Matrix.mul_one]
  have hcov : (Vnᴴ * (Rn * Rnᴴ) * Vn - (v : ℂ) • 1).PosSemidef := by
    have e1 : Vnᴴ * (Rn * Rnᴴ) * Vn = Vᴴ * X * Xᴴ * V := by
      rw [hVndef, hRn, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
      simp only [Matrix.mul_assoc]
    rw [e1, hXX]
    exact hY
  have hGB' := hGB n k (Rn * Rnᴴ) Rn v rfl hk hv ⟨Vn, hVn, hcov⟩ 0 (√ε) (Real.sqrt_nonneg ε)
  simp only at hGB'
  obtain ⟨hA, hB⟩ := hGB'
  -- the law of `GaussBallClaim` is the image of `circLaw` vectors
  set law : Measure (Fin n → ℂ) := (Measure.pi fun _ : Fin n => circLaw).map fun g => Rn *ᵥ g with hlaw
  have hball : MeasurableSet {z : Fin n → ℂ | vecNorm2 (z - 0) ≤ √ε} := by
    refine measurableSet_le ?_ measurable_const
    unfold vecNorm2
    fun_prop
  have hmv : Measurable fun g : Fin n → ℂ => Rn *ᵥ g := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hfin : law {z | vecNorm2 (z - 0) ≤ √ε} ≠ ∞ := by
    rw [hlaw]
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => circLaw).map fun g => Rn *ᵥ g) :=
      (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2 inferInstance
    exact measure_ne_top _ _
  -- the event is inside the ball
  have hopen : MeasurableSet {ξ : R → ℂ | ∑ i, ‖(Vᴴ *ᵥ (Y *ᵥ ξ)) i‖ ^ 2 < ε} := by
    refine measurableSet_lt ?_ measurable_const
    fun_prop
  have hmr : Measurable fun (η : Fin n → ℂ) (r : R) => η (e.symm r) :=
    Measurable.of_eval fun r => measurable_pi_apply _
  rw [← map_pi_reindex e circLaw, Measure.map_apply hmr hopen]
  have hsub : (fun (η : Fin n → ℂ) (r : R) => η (e.symm r)) ⁻¹' {ξ | ∑ i, ‖(Vᴴ *ᵥ (Y *ᵥ ξ)) i‖ ^ 2 < ε} ⊆
      (fun g => Rn *ᵥ g) ⁻¹' {z | vecNorm2 (z - 0) ≤ √ε} := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hη ⊢
    set ξ : R → ℂ := fun r => η (e.symm r) with hξ
    have hR : ∀ a, (Rn *ᵥ η) a = (X *ᵥ ξ) (e a) := by
      intro a
      simp only [hRn, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, hξ]
      exact Fintype.sum_equiv e _ _ fun b => by simp
    have h1 : ∑ a, ‖(Rn *ᵥ η - 0) a‖ ^ 2 = ∑ r, ‖(X *ᵥ ξ) r‖ ^ 2 := by
      simp only [sub_zero, hR]
      exact Fintype.sum_equiv e _ _ fun a => rfl
    have h2 : X *ᵥ ξ = V *ᵥ (Vᴴ *ᵥ (Y *ᵥ ξ)) := by
      rw [hX, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [vecNorm2, h1, h2, sum_norm_sq_isometry hV]
    exact Real.sqrt_le_sqrt hη.le
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply hmv hball, ← hlaw, ← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (hA.trans (hB.trans_eq ?_))
  rw [Real.sq_sqrt hε]

end QD.M14Exterior
