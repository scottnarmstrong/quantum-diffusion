module

public import QD.Statements.M1.M1Variational
public import QD.Statements.P1.FormsFactsClaim
public import QD.Lib.Walk
public import QD.Lib.Cplx
public import QD.Lib.RefForm

/-!
# Proof of Lemma 5.11

The minimizer of (5.46) by the normal equation, the factorisation
`1 - S + τ TᵗT = Tᵗ(𝒦 + τ)T`, and the comparison of the two objectives at each `w`.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder

namespace QD.M1Variational

open QD.Lib.Cplx QD.Lib.RefForm

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma cplx_det (A : Matrix n n ℝ) : (cplx A).det = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

lemma isUnit_of_isUnit_cplx {A : Matrix n n ℝ} (h : IsUnit (cplx A)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h ⊢
  rw [cplx_det] at h
  exact_mod_cast h

lemma posSemidef_cplx_of_form {A : Matrix n n ℝ} (hA : Aᵀ = A) (h : ∀ f : n → ℝ, 0 ≤ f ⬝ᵥ (A *ᵥ f)) :
    (cplx A).PosSemidef := by
  refine posSemidef_cplx (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun f => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  · rw [star_trivial]
    exact h f

/-- The real matrix of the minimum in (5.46). -/
noncomputable def minForm (S : Matrix n n ℝ) (τ : ℝ) (Ψ : Matrix n n ℝ) : Matrix n n ℝ :=
  Ψ - τ • (Ψ * (1 - S + τ • Ψ)⁻¹ * Ψ)

section General

variable {S Ψ : Matrix n n ℝ} {τ : ℝ} (hS : Sᵀ = S) (hS1 : (1 - S).PosSemidef) (hτ : 0 < τ) (hΨ : Ψ.PosDef)

omit [Fintype n] in
include hS1 hτ hΨ in
lemma posDef_normal : (1 - S + τ • Ψ).PosDef :=
  Matrix.PosDef.posSemidef_add hS1 (hΨ.smul hτ)

omit [Fintype n] [DecidableEq n] in
include hΨ in
lemma transpose_of_posDef : Ψᵀ = Ψ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hΨ.isHermitian

omit [Fintype n] in
include hS hΨ in
lemma transpose_normal : (1 - S + τ • Ψ)ᵀ = 1 - S + τ • Ψ := by
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hS,
    transpose_of_posDef hΨ]

include hS hΨ in
lemma transpose_minForm : (minForm S τ Ψ)ᵀ = minForm S τ Ψ := by
  unfold minForm
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, transpose_normal hS hΨ, transpose_of_posDef hΨ, Matrix.mul_assoc]

include hS1 hτ hΨ in
lemma normal_eq (f : n → ℝ) : (1 - S + τ • Ψ) *ᵥ generalMinimizer S τ Ψ f = τ • (Ψ *ᵥ f) := by
  have h := (posDef_normal hS1 hτ hΨ).isUnit
  rw [generalMinimizer, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h), Matrix.one_mulVec]

include hS hS1 hτ hΨ in
/-- Completing the square around the solution of the normal equation. -/
lemma objective_eq (f w : n → ℝ) :
    generalMinObjective S τ Ψ f w = f ⬝ᵥ (minForm S τ Ψ *ᵥ f) +
      τ⁻¹ * ((w - generalMinimizer S τ Ψ f) ⬝ᵥ ((1 - S + τ • Ψ) *ᵥ (w - generalMinimizer S τ Ψ f))) := by
  have hn := normal_eq hS1 hτ hΨ f
  have hmin : f ⬝ᵥ (minForm S τ Ψ *ᵥ f) = f ⬝ᵥ (Ψ *ᵥ f) - generalMinimizer S τ Ψ f ⬝ᵥ (Ψ *ᵥ f) := by
    have h2 : (Ψ * (1 - S + τ • Ψ)⁻¹ * Ψ) *ᵥ f = Ψ *ᵥ ((1 - S + τ • Ψ)⁻¹ *ᵥ (Ψ *ᵥ f)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [minForm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, h2, dotProduct_smul,
      dot_symm (transpose_of_posDef hΨ) f ((1 - S + τ • Ψ)⁻¹ *ᵥ (Ψ *ᵥ f)), generalMinimizer, smul_dotProduct]
  rw [hmin]
  set w0 := generalMinimizer S τ Ψ f
  have h1 : w0 ⬝ᵥ ((1 - S + τ • Ψ) *ᵥ w) = τ * (w ⬝ᵥ (Ψ *ᵥ f)) := by
    rw [dot_symm (transpose_normal hS hΨ), hn, dotProduct_smul, smul_eq_mul]
  have h2 : w ⬝ᵥ ((1 - S + τ • Ψ) *ᵥ w) = w ⬝ᵥ ((1 - S) *ᵥ w) + τ * (w ⬝ᵥ (Ψ *ᵥ w)) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : (f - w) ⬝ᵥ (Ψ *ᵥ (f - w)) = f ⬝ᵥ (Ψ *ᵥ f) - 2 * (w ⬝ᵥ (Ψ *ᵥ f)) + w ⬝ᵥ (Ψ *ᵥ w) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dot_symm (transpose_of_posDef hΨ) f w]
    ring
  have h4 : (w - w0) ⬝ᵥ ((1 - S + τ • Ψ) *ᵥ (w - w0)) =
      w ⬝ᵥ ((1 - S + τ • Ψ) *ᵥ w) - 2 * (τ * (w ⬝ᵥ (Ψ *ᵥ f))) + τ * (w0 ⬝ᵥ (Ψ *ᵥ f)) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1,
      dot_symm (transpose_normal hS hΨ) w w0, h1, hn, dotProduct_smul, smul_eq_mul]
    ring
  rw [generalMinObjective, h3, h4, h2]
  field_simp
  ring

include hS hS1 hτ hΨ in
lemma objective_minimizer (f : n → ℝ) :
    generalMinObjective S τ Ψ f (generalMinimizer S τ Ψ f) = f ⬝ᵥ (minForm S τ Ψ *ᵥ f) := by
  rw [objective_eq hS hS1 hτ hΨ, sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]

include hS hS1 hτ hΨ in
lemma isMin (f : n → ℝ) : IsGeneralMinimizer S τ Ψ f (generalMinimizer S τ Ψ f) := by
  intro w
  rw [objective_minimizer hS hS1 hτ hΨ, objective_eq hS hS1 hτ hΨ f w]
  have h := (posDef_normal hS1 hτ hΨ).posSemidef.dotProduct_mulVec_nonneg (w - generalMinimizer S τ Ψ f)
  rw [star_trivial] at h
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hτ.le) h)

include hS hS1 hτ hΨ in
lemma isMin_unique (f w : n → ℝ) (hw : IsGeneralMinimizer S τ Ψ f w) : w = generalMinimizer S τ Ψ f := by
  by_contra hne
  have h := (posDef_normal hS1 hτ hΨ).dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  rw [star_trivial] at h
  have h' := hw (generalMinimizer S τ Ψ f)
  rw [objective_minimizer hS hS1 hτ hΨ, objective_eq hS hS1 hτ hΨ f w] at h'
  exact absurd h' (not_le.2 (lt_add_of_pos_right _ (mul_pos (inv_pos.2 hτ) h)))

include hS1 hτ hΨ in
lemma generalMinForm_cplx : generalMinForm S τ (cplx Ψ) = cplx (minForm S τ Ψ) := by
  have h := (posDef_normal hS1 hτ hΨ).isUnit
  rw [generalMinForm, minForm, cplx_sub, cplx_smul, cplx_mul, cplx_mul, ← cplx_inv, cplx_add, cplx_sub, cplx_one,
    cplx_smul]

end General

/-- The squared Euclidean length of `TR u` is within the factors `(1 ± ‖TR - 1‖)²` of that of `u`. -/
lemma sq_bounds (TR : Matrix n n ℝ) (u : n → ℝ) :
    u ⬝ᵥ ((TRᵀ * TR) *ᵥ u) ≤ (1 + matOpNorm (cplx TR - 1)) ^ 2 * (u ⬝ᵥ u) ∧
      (matOpNorm (cplx TR - 1) ≤ 1 →
        (1 - matOpNorm (cplx TR - 1)) ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((TRᵀ * TR) *ᵥ u)) := by
  set d := matOpNorm (cplx TR - 1) with hd
  set a : EuclideanSpace ℂ n := WithLp.toLp 2 (fun x => (u x : ℂ)) with ha
  set b : EuclideanSpace ℂ n := WithLp.toLp 2 (fun x => ((TR *ᵥ u) x : ℂ)) with hb
  have hnorm : ∀ v : n → ℝ, ‖(WithLp.toLp 2 (fun x => (v x : ℂ)) : EuclideanSpace ℂ n)‖ ^ 2 = v ⬝ᵥ v := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [sq]
  have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx TR - 1) a = b - a := by
    rw [ha, hb, Matrix.toEuclideanCLM_toLp, Matrix.sub_mulVec, Matrix.one_mulVec, cplx_mulVec, WithLp.toLp_sub]
  have hle : ‖b - a‖ ≤ d * ‖a‖ := by
    rw [← hsub]
    exact ContinuousLinearMap.le_opNorm _ _
  have hb2 : ‖b‖ ^ 2 = u ⬝ᵥ ((TRᵀ * TR) *ᵥ u) := by
    rw [hb, hnorm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u TRᵀ, Matrix.vecMul_transpose]
  have ha2 : ‖a‖ ^ 2 = u ⬝ᵥ u := hnorm u
  rw [← hb2, ← ha2, ← mul_pow, ← mul_pow]
  have hd0 : 0 ≤ d := norm_nonneg _
  constructor
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have := norm_le_norm_add_norm_sub' b a
    linarith
  · intro h1
    refine pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 h1) (norm_nonneg _)) ?_ 2
    have := norm_le_norm_add_norm_sub' a b
    rw [norm_sub_rev] at this
    linarith

lemma energyForm_eq_cplx {S : Matrix n n ℝ} {τ : ℝ} (hS1 : (1 - S).PosSemidef) (hτ : 0 < τ) :
    energyForm S τ 0 = cplx (minForm S τ 1) := by
  have hA := (posDef_normal (Ψ := 1) hS1 hτ Matrix.PosDef.one).isUnit
  have hB : (1 - cplx S + ((0 + τ : ℝ) : ℂ) • 1) = cplx (1 - S + τ • 1) := by
    rw [cplx_add, cplx_sub, cplx_smul, cplx_one, zero_add]
  have hN : 1 - cplx S + ((0 : ℝ) : ℂ) • 1 = cplx (1 - S + τ • 1) - (τ : ℂ) • 1 := by
    rw [cplx_add, cplx_sub, cplx_smul, cplx_one, Complex.ofReal_zero, zero_smul, add_zero, add_sub_cancel_right]
  have hAd := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_cplx hA)
  rw [energyForm, hB, hN, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hAd, Matrix.smul_mul, Matrix.one_mul,
    minForm, cplx_sub, cplx_smul, Matrix.one_mul, Matrix.mul_one, cplx_one, ← cplx_inv]

theorem proof : QD.FormsFactsClaim.Stmt → QD.M1Variational.Stmt := by
  intro _ cstar hc _ Λ _ c hlow hdeg τ hτ S cv
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc.le.trans (hlow x j)
  have hS : Sᵀ = S := by
    ext x y
    exact QD.Lib.Walk.walkMatrix_symm y x
  have hrow : S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact QD.Lib.Walk.walkMatrix_row_sum x
  have hS1 : (1 - S).PosSemidef := by
    obtain ⟨_, -, -, -, -, h, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun f => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_one, hS]
    · have h' := h.dotProduct_mulVec_nonneg (fun x => (f x : ℂ))
      have hstar : star (fun x => (f x : ℂ)) = fun x => (f x : ℂ) := by
        funext x
        exact Complex.conj_ofReal _
      have hc' : 1 - cplx S = cplx (1 - S) := by rw [cplx_sub, cplx_one]
      change 0 ≤ star (fun x => (f x : ℂ)) ⬝ᵥ ((1 - cplx S) *ᵥ fun x => (f x : ℂ)) at h'
      rw [hstar, hc', cplx_form] at h'
      rw [star_trivial]
      exact Complex.zero_le_real.1 h'
  refine ⟨fun Ψ hΨ => ⟨(posDef_normal hS1 hτ hΨ).isUnit, fun f =>
    ⟨isMin hS hS1 hτ hΨ f, isMin_unique hS hS1 hτ hΨ f, ?_⟩⟩, ?_⟩
  · rw [objective_minimizer hS hS1 hτ hΨ, generalMinForm_cplx hS1 hτ hΨ]
    exact (cplx_form _ f).symm
  intro T hreal hT TR U ℰ d
  have hTR : T = cplx TR := by
    ext x y
    exact Complex.ext (by simp [cplx, TR]) (by simp [cplx, hreal x y])
  have hTRu : IsUnit TR := isUnit_of_isUnit_cplx (hTR ▸ hT)
  set Ψ := TRᵀ * TR with hΨdef
  have hΨ : Ψ.PosDef := by
    rw [hΨdef, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self TR (Matrix.mulVec_injective_of_isUnit hTRu)
  have hA := (posDef_normal hS1 hτ hΨ).isUnit
  have hTT : Tᵀ * T = cplx Ψ := by rw [hΨdef, cplx_mul, cplx_transpose, ← hTR]
  have hAc : IsUnit (1 - cplx S + (τ : ℂ) • (Tᵀ * T)) := by
    have := isUnit_cplx hA
    rwa [cplx_add, cplx_sub, cplx_one, cplx_smul, ← hTT] at this
  have hUF : U = formU S τ T := refU_eq_generalMinForm S τ T hT hAc
  have hU : U = cplx (minForm S τ Ψ) := by
    rw [hUF, formU, formP, hTT, generalMinForm_cplx hS1 hτ hΨ]
  have hsymm := transpose_minForm (τ := τ) hS hΨ
  have hsymm1 := transpose_minForm (τ := τ) hS (Matrix.PosDef.one (n := Λ) (R := ℝ))
  have hℰ : ℰ = cplx (minForm S τ 1) := energyForm_eq_cplx hS1 hτ
  have henergy : ∀ w : Λ → ℝ, 0 ≤ τ⁻¹ * (w ⬝ᵥ ((1 - S) *ᵥ w)) := by
    intro w
    have h := hS1.dotProduct_mulVec_nonneg w
    rw [star_trivial] at h
    exact mul_nonneg (inv_nonneg.2 hτ.le) h
  have hsq : ∀ u : Λ → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun x _ => mul_self_nonneg (u x)
  have hd : d = matOpNorm (cplx TR - 1) := by rw [← hTR]
  have hd0 : 0 ≤ d := norm_nonneg _
  refine ⟨hAc, hUF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU, ← cplx_transpose, hsymm]
  · rw [hU]
    refine posSemidef_cplx_of_form hsymm fun f => ?_
    rw [← objective_minimizer hS hS1 hτ hΨ]
    have h := hΨ.posSemidef.dotProduct_mulVec_nonneg (f - generalMinimizer S τ Ψ f)
    rw [star_trivial] at h
    exact add_nonneg h (henergy _)
  · have hone : minForm S τ Ψ *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      have h1 : (1 - S + τ • Ψ) *ᵥ (fun _ => (1 : ℝ)) = τ • (Ψ *ᵥ fun _ => 1) := by
        rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hrow, sub_self, zero_add, Matrix.smul_mulVec]
      have h2 : (1 - S + τ • Ψ)⁻¹ *ᵥ (τ • (Ψ *ᵥ fun _ => 1)) = fun _ => 1 := by
        rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA),
          Matrix.one_mulVec]
      have h3 : (Ψ * (1 - S + τ • Ψ)⁻¹ * Ψ) *ᵥ (fun _ => (1 : ℝ)) =
          Ψ *ᵥ ((1 - S + τ • Ψ)⁻¹ *ᵥ (Ψ *ᵥ fun _ => 1)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [minForm, Matrix.sub_mulVec, Matrix.smul_mulVec, h3, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, h2,
        sub_self]
    have h := cplx_mulVec (minForm S τ Ψ) (fun _ => 1)
    rw [hone] at h
    simp only [Complex.ofReal_one, Pi.zero_apply, Complex.ofReal_zero] at h
    rw [hU]
    exact h
  · intro f
    refine ⟨generalMinimizer S τ Ψ f, isMin hS hS1 hτ hΨ f, ?_⟩
    rw [objective_minimizer hS hS1 hτ hΨ, hU]
    exact cplx_form _ f
  · have h : ((1 + d) ^ 2 : ℝ) • ℰ - U = cplx ((1 + d) ^ 2 • minForm S τ 1 - minForm S τ Ψ) := by
      rw [cplx_sub, cplx_smul, hℰ, hU, Complex.coe_smul]
    rw [h]
    refine posSemidef_cplx_of_form (by rw [Matrix.transpose_sub, Matrix.transpose_smul, hsymm, hsymm1]) fun f => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg,
      ← objective_minimizer hS hS1 hτ hΨ, ← objective_minimizer hS hS1 hτ Matrix.PosDef.one]
    set w := generalMinimizer S τ 1 f
    refine (isMin hS hS1 hτ hΨ f w).trans ?_
    rw [generalMinObjective, generalMinObjective, Matrix.one_mulVec, mul_add, hd]
    refine add_le_add (sq_bounds TR (f - w)).1 (le_mul_of_one_le_left (henergy w) ?_)
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  · intro hd1
    have h : U - ((1 - d) ^ 2 : ℝ) • ℰ = cplx (minForm S τ Ψ - (1 - d) ^ 2 • minForm S τ 1) := by
      rw [cplx_sub, cplx_smul, hℰ, hU, Complex.coe_smul]
    rw [h]
    refine posSemidef_cplx_of_form (by rw [Matrix.transpose_sub, Matrix.transpose_smul, hsymm, hsymm1]) fun f => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg,
      ← objective_minimizer hS hS1 hτ hΨ, ← objective_minimizer hS hS1 hτ Matrix.PosDef.one]
    set w := generalMinimizer S τ Ψ f
    refine (mul_le_mul_of_nonneg_left (isMin hS hS1 hτ Matrix.PosDef.one f w) (sq_nonneg _)).trans ?_
    rw [generalMinObjective, generalMinObjective, Matrix.one_mulVec, mul_add, hd]
    refine add_le_add ((sq_bounds TR (f - w)).2 (hd ▸ hd1)) (mul_le_of_le_one_left (henergy w) ?_)
    exact pow_le_one₀ (sub_nonneg.2 (hd ▸ hd1)) (sub_le_self _ (norm_nonneg _))

end QD.M1Variational
