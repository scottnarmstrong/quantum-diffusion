module

public import QD.Defs.M1.Matrices
public import QD.Lib.EnergyForm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The relative norm of a nonnegative form: finiteness and value

For `A ⪰ 0` the relative norm `‖Y‖_A` is finite exactly when `Y` and `Yᴴ` annihilate `ker A`, and then it is the operator norm of
`A^{-1/2} Y A^{-1/2}`, the inverse powers being extended by zero on the kernel.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace QD.EnergyFormClaim

open QD.Lib.EnergyForm

variable {n : Type*} [Fintype n] [DecidableEq n] {A Y : Matrix n n ℂ}

omit [DecidableEq n] in
/-- Moving a matrix across the sesquilinear pairing. -/
lemma star_mulVec_dot (B : Matrix n n ℂ) (f v : n → ℂ) : star (B *ᵥ f) ⬝ᵥ v = star f ⬝ᵥ (Bᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

omit [DecidableEq n] in
/-- `√(u^* u)` is the Euclidean norm. -/
lemma sqrt_re_star_dot_self (u : n → ℂ) : √((star u ⬝ᵥ u).re) = ‖WithLp.toLp 2 u‖ := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm

/-- The bilinear bound by the operator norm. -/
lemma norm_dot_mulVec_le (M : Matrix n n ℂ) (u v : n → ℂ) :
    ‖star u ⬝ᵥ (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm ‖M‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)) (norm_nonneg _)

omit [DecidableEq n] in
/-- A finite relative norm: `Y` and `Yᴴ` annihilate the kernel. -/
lemma annihilates_of_relNorm_lt_top (h : relNorm A Y < ⊤) {g : n → ℂ} (hg : A *ᵥ g = 0) :
    Y *ᵥ g = 0 ∧ Yᴴ *ᵥ g = 0 := by
  constructor
  · exact dotProduct_star_self_eq_zero.1 (dot_eq_zero_of_relNorm_lt_top h (Or.inr hg))
  · refine dotProduct_star_self_eq_zero.1 ?_
    rw [star_mulVec_dot, Matrix.conjTranspose_conjTranspose]
    exact dot_eq_zero_of_relNorm_lt_top h (Or.inl hg)

/-- If `Y` and `Yᴴ` annihilate the kernel of `A ⪰ 0`, then `‖Y‖_A = ‖A^{-1/2} Y A^{-1/2}‖`. -/
lemma relNorm_eq_of_annihilates (hA : A.PosSemidef)
    (hY : ∀ g, A *ᵥ g = 0 → Y *ᵥ g = 0 ∧ Yᴴ *ᵥ g = 0) :
    let P := cfc (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) A
    relNorm A Y = ENNReal.ofReal ‖P * Y * P‖ := by
  intro P
  have hsa : IsSelfAdjoint A := hA.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ A) := fun g =>
    (Matrix.finite_real_spectrum (A := A)).continuousOn g
  have hnn : ∀ x ∈ spectrum ℝ A, 0 ≤ x := fun x hx =>
    spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hA) hx
  have hinv : ∀ x : ℝ, 0 < x → x ^ (-(1 / 2 : ℝ)) * √x = 1 := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  set Q := cfc Real.sqrt A with hQ
  have hPh : Pᴴ = P := cfc_predicate (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) A
  have hQh : Qᴴ = Q := cfc_predicate Real.sqrt A
  have hQQ : Q * Q = A := by
    rw [hQ, ← cfc_mul _ _ A (hc _) (hc _)]
    conv_rhs => rw [← cfc_id' ℝ A hsa]
    exact cfc_congr fun x hx => Real.mul_self_sqrt (hnn x hx)
  set E := P * Q with hE
  have hEcfc : E = cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * √x) A := (cfc_mul _ _ A (hc _) (hc _)).symm
  have hQP : Q * P = E := (cfc_commute_cfc Real.sqrt (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) A).eq
  have hEh : Eᴴ = E := by
    rw [hEcfc]
    exact cfc_predicate (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * √x) A
  have hAE : A * E = A := by
    have h : cfc (fun x : ℝ => x) A * E = cfc (fun x : ℝ => x) A := by
      rw [hEcfc, ← cfc_mul _ _ A (hc _) (hc _)]
      refine cfc_congr fun x hx => ?_
      rcases (hnn x hx).lt_or_eq with h | h
      · rw [hinv x h, mul_one]
      · simp [← h]
    rwa [cfc_id' ℝ A hsa] at h
  have hker : ∀ v, A *ᵥ ((1 - E) *ᵥ v) = 0 := by
    intro v
    rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hAE, sub_self, Matrix.zero_mulVec]
  have hann : ∀ Z : Matrix n n ℂ, (∀ v, Z *ᵥ ((1 - E) *ᵥ v) = 0) → Z * E = Z := by
    intro Z hZ
    have : Z * (1 - E) = 0 := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← Matrix.mulVec_mulVec, hZ, Matrix.zero_mulVec]
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hYE : Y * E = Y := hann Y fun v => (hY _ (hker v)).1
  have hEY : E * Y = Y := by
    have h := congrArg Matrix.conjTranspose (hann Yᴴ fun v => (hY _ (hker v)).2)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hEh] at h
  have hYdec : Y = Q * (P * Y * P) * Q := by
    have h : Q * (P * Y * P) * Q = (Q * P) * Y * (P * Q) := by simp only [mul_assoc]
    rw [h, hQP, ← hE, hEY, hYE]
  have hPAP : (1 - P * A * P).PosSemidef := by
    have h : P * A * P = cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * x * x ^ (-(1 / 2 : ℝ))) A := by
      rw [cfc_mul _ _ A (hc _) (hc _), cfc_mul _ _ A (hc _) (hc _), cfc_id' ℝ A hsa]
    rw [← Matrix.le_iff, h]
    refine cfc_le_one _ A fun x hx => ?_
    rcases (hnn x hx).lt_or_eq with h0 | h0
    · refine le_of_eq ?_
      calc x ^ (-(1 / 2 : ℝ)) * x * x ^ (-(1 / 2 : ℝ))
          = (x ^ (-(1 / 2 : ℝ)) * √x) * (x ^ (-(1 / 2 : ℝ)) * √x) := by
            conv_lhs => arg 1; arg 2; rw [← Real.mul_self_sqrt h0.le]
            ring
        _ = 1 := by rw [hinv x h0, one_mul]
    · simp [← h0]
  have hQnorm : ∀ f : n → ℂ, ‖WithLp.toLp 2 (Q *ᵥ f)‖ = √((star f ⬝ᵥ (A *ᵥ f)).re) := by
    intro f
    rw [← sqrt_re_star_dot_self, star_mulVec_dot, hQh, Matrix.mulVec_mulVec, hQQ]
  refine le_antisymm (sInf_le fun f w => ?_) (le_sInf fun C hC => ?_)
  · have hdot : star f ⬝ᵥ (Y *ᵥ w) = star (Q *ᵥ f) ⬝ᵥ ((P * Y * P) *ᵥ (Q *ᵥ w)) := by
      conv_lhs => rw [hYdec]
      rw [star_mulVec_dot, hQh]
      simp only [Matrix.mulVec_mulVec, mul_assoc]
    rw [← hQnorm, ← hQnorm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_norm, hdot]
    exact ENNReal.ofReal_le_ofReal (norm_dot_mulVec_le _ _ _)
  · rcases eq_or_ne C ⊤ with rfl | hCt
    · exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun v => ?_
    have hPle : ∀ u : n → ℂ, √((star (P *ᵥ u) ⬝ᵥ (A *ᵥ (P *ᵥ u))).re) ≤ ‖WithLp.toLp 2 u‖ := by
      intro u
      rw [← sqrt_re_star_dot_self u, star_mulVec_dot, hPh, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      refine Real.sqrt_le_sqrt ?_
      have h := hPAP.re_dotProduct_nonneg u
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h
      exact h
    set u : n → ℂ := (P * Y * P) *ᵥ v.ofLp with hu
    change ‖WithLp.toLp 2 u‖ ≤ C.toReal * ‖v‖
    have hsq : ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ ≤ C.toReal * ‖v‖ * ‖WithLp.toLp 2 u‖ := by
      have hpair : star (P *ᵥ u) ⬝ᵥ (Y *ᵥ (P *ᵥ v.ofLp)) = star u ⬝ᵥ u := by
        conv_rhs => arg 2; rw [hu]
        rw [star_mulVec_dot, hPh]
        simp only [Matrix.mulVec_mulVec, mul_assoc]
      have h := ENNReal.toReal_mono (by finiteness) (hC (P *ᵥ u) (P *ᵥ v.ofLp))
      rw [hpair, toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
      have hself : ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ ≤ ‖star u ⬝ᵥ u‖ := by
        rw [← sqrt_re_star_dot_self, Real.mul_self_sqrt]
        · exact Complex.re_le_norm _
        · exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg u)).1
      refine hself.trans (h.trans ?_)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hPle u) ENNReal.toReal_nonneg) (hPle v.ofLp) (Real.sqrt_nonneg _)
        (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).trans_eq (mul_right_comm _ _ _)
    rcases (norm_nonneg (WithLp.toLp 2 u)).lt_or_eq with h0 | h0
    · exact le_of_mul_le_mul_right hsq h0
    · rw [← h0]
      positivity

/-- For `A ⪰ 0` the relative norm is finite exactly when `Y` and `Yᴴ` annihilate `ker A`. -/
lemma relNorm_lt_top_iff (hA : A.PosSemidef) :
    relNorm A Y < ⊤ ↔ ∀ g, A *ᵥ g = 0 → Y *ᵥ g = 0 ∧ Yᴴ *ᵥ g = 0 := by
  refine ⟨fun h g hg => annihilates_of_relNorm_lt_top h hg, fun h => ?_⟩
  rw [relNorm_eq_of_annihilates hA h]
  exact ENNReal.ofReal_lt_top

end QD.EnergyFormClaim
