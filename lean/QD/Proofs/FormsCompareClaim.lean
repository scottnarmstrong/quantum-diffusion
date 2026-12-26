module

public import QD.Statements.M1.FormsCompareClaim
public import QD.Lib.Walk
public import QD.Lib.Cplx

/-!
# Proof of the text claim `FormsCompareClaim` ((5.47), (5.48))

§5.8: the two objectives of (5.44) are compared at the minimiser of one of them. The
relative norm of the difference of the two forms is bounded through `𝒰 - 𝒰' = Rᴴ (Ψ - Ψ') R'` with `R = (L + τΨ)⁻¹ L`.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace ENNReal

namespace QD.FormsCompareClaim

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sesquilinear form `x^* A y`. -/
noncomputable def sform (A : Matrix n n ℂ) (x y : n → ℂ) : ℂ := star x ⬝ᵥ (A *ᵥ y)

/-- `R = (L + τΨ)⁻¹ L`. -/
noncomputable def resR (L Ψ : Matrix n n ℂ) (τ : ℝ) : Matrix n n ℂ := (L + (τ : ℂ) • Ψ)⁻¹ * L

/-- The minimum form `Ψ R`. -/
noncomputable def resU (L Ψ : Matrix n n ℂ) (τ : ℝ) : Matrix n n ℂ := Ψ * resR L Ψ τ

omit [DecidableEq n] in
lemma sform_herm {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : n → ℂ) : star (A *ᵥ x) ⬝ᵥ y = sform A x y := by
  rw [Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
  rfl

section Forms

variable {L Ψ : Matrix n n ℂ} {τ : ℝ} (hL : L.PosSemidef) (hΨ : Ψ.PosDef) (hτ : 0 < τ)

include hL hΨ hτ

lemma isUnit_det_normal : IsUnit (L + (τ : ℂ) • Ψ).det :=
  (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.PosDef.posSemidef_add hL (hΨ.smul (Complex.zero_lt_real.2 hτ))).isUnit

lemma resR_eq : resR L Ψ τ = 1 - (τ : ℂ) • ((L + (τ : ℂ) • Ψ)⁻¹ * Ψ) := by
  have h := Matrix.nonsing_inv_mul _ (isUnit_det_normal hL hΨ hτ)
  rw [Matrix.mul_add, Matrix.mul_smul] at h
  unfold resR
  exact eq_sub_of_add_eq h

lemma resU_eq : resU L Ψ τ = Ψ - (τ : ℂ) • (Ψ * (L + (τ : ℂ) • Ψ)⁻¹ * Ψ) := by
  rw [resU, resR_eq hL hΨ hτ, Matrix.mul_sub, mul_one, Matrix.mul_smul, Matrix.mul_assoc]

lemma resU_eq' : resU L Ψ τ = L * (L + (τ : ℂ) • Ψ)⁻¹ * Ψ := by
  have h := Matrix.mul_nonsing_inv _ (isUnit_det_normal hL hΨ hτ)
  rw [Matrix.add_mul, Matrix.smul_mul] at h
  rw [resU_eq hL hΨ hτ, eq_sub_of_add_eq h, Matrix.sub_mul, one_mul, Matrix.smul_mul]

lemma resU_herm : (resU L Ψ τ).IsHermitian := by
  have hM : (L + (τ : ℂ) • Ψ).IsHermitian :=
    hL.isHermitian.add (hΨ.smul (Complex.zero_lt_real.2 hτ)).isHermitian
  rw [Matrix.IsHermitian, resU_eq hL hΨ hτ, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.inv.eq, hΨ.isHermitian.eq, Matrix.mul_assoc,
    Complex.star_def, Complex.conj_ofReal]

lemma resU_adj : resU L Ψ τ = (resR L Ψ τ)ᴴ * Ψ := by
  conv_lhs => rw [← (resU_herm hL hΨ hτ).eq]
  rw [resU, Matrix.conjTranspose_mul, hΨ.isHermitian.eq]

lemma euler (f : n → ℂ) :
    L *ᵥ (f - resR L Ψ τ *ᵥ f) = (τ : ℂ) • (Ψ *ᵥ (resR L Ψ τ *ᵥ f)) := by
  have h : (L + (τ : ℂ) • Ψ) * resR L Ψ τ = L := by
    rw [resR, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_normal hL hΨ hτ)]
  have h' := congrArg (· *ᵥ f) h
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec] at h'
  rw [Matrix.mulVec_sub, sub_eq_iff_eq_add']
  exact h'.symm

/-- The value of the form is the objective at the minimiser. -/
lemma resU_value (f : n → ℂ) :
    sform (resU L Ψ τ) f f = sform Ψ (resR L Ψ τ *ᵥ f) (resR L Ψ τ *ᵥ f) +
      (τ : ℂ)⁻¹ * sform L (f - resR L Ψ τ *ᵥ f) (f - resR L Ψ τ *ᵥ f) := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have h1 : sform (resU L Ψ τ) f f = star f ⬝ᵥ (Ψ *ᵥ (resR L Ψ τ *ᵥ f)) := by
    rw [sform, resU, Matrix.mulVec_mulVec]
  set g := resR L Ψ τ *ᵥ f with hg
  have h2 : sform L (f - g) (f - g) = (τ : ℂ) * sform Ψ (f - g) g := by
    unfold sform
    rw [hg, euler hL hΨ hτ f, dotProduct_smul, smul_eq_mul]
  rw [h1, h2, inv_mul_cancel_left₀ hτ']
  unfold sform
  rw [star_sub, sub_dotProduct]
  ring

/-- The form is at most the objective at every point. -/
lemma resU_le (f w : n → ℂ) :
    (sform (resU L Ψ τ) f f).re ≤ (sform Ψ (f - w) (f - w)).re + τ⁻¹ * (sform L w w).re := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  set g := resR L Ψ τ *ᵥ f with hg
  set h := f - g with hh
  set z := w - h with hz
  have hfw : f - w = g - z := by rw [hz, hh]; abel
  have hw : w = h + z := by rw [hz]; abel
  have hLh : L *ᵥ h = (τ : ℂ) • (Ψ *ᵥ g) := by rw [hh, hg]; exact euler hL hΨ hτ f
  have c1 : sform L z h = (τ : ℂ) * sform Ψ z g := by
    unfold sform
    rw [hLh, dotProduct_smul, smul_eq_mul]
  have c2 : sform L h z = (τ : ℂ) * sform Ψ g z := by
    unfold sform
    rw [Matrix.dotProduct_mulVec, ← hL.isHermitian.eq, ← Matrix.star_mulVec, hLh, star_smul, smul_dotProduct,
      Complex.star_def, Complex.conj_ofReal, sform_herm hΨ.isHermitian, smul_eq_mul]
    rfl
  have key : sform Ψ (f - w) (f - w) + (τ : ℂ)⁻¹ * sform L w w =
      sform (resU L Ψ τ) f f + (sform Ψ z z + (τ : ℂ)⁻¹ * sform L z z) := by
    have e1 : sform Ψ (g - z) (g - z) = sform Ψ g g - sform Ψ g z - sform Ψ z g + sform Ψ z z := by
      unfold sform
      simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    have e2 : sform L (h + z) (h + z) = sform L h h + sform L h z + sform L z h + sform L z z := by
      unfold sform
      simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
      ring
    have v := resU_value hL hΨ hτ f
    rw [← hg, ← hh] at v
    rw [v, hfw, hw, e1, e2, c1, c2]
    field_simp
    ring
  have k := congrArg Complex.re key
  rw [← Complex.ofReal_inv] at k
  simp only [Complex.add_re, Complex.re_ofReal_mul] at k
  have p1 : 0 ≤ (sform Ψ z z).re := hΨ.posSemidef.re_dotProduct_nonneg z
  have p2 : 0 ≤ τ⁻¹ * (sform L z z).re := mul_nonneg (inv_nonneg.2 hτ.le) (hL.re_dotProduct_nonneg z)
  linarith

lemma resU_ge (f : n → ℂ) :
    (sform Ψ (resR L Ψ τ *ᵥ f) (resR L Ψ τ *ᵥ f)).re ≤ (sform (resU L Ψ τ) f f).re := by
  rw [resU_value hL hΨ hτ f, ← Complex.ofReal_inv, Complex.add_re, Complex.re_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hτ.le) (hL.re_dotProduct_nonneg _))

lemma resU_nonneg (f : n → ℂ) : 0 ≤ (sform (resU L Ψ τ) f f).re :=
  (hΨ.posSemidef.re_dotProduct_nonneg _).trans (resU_ge hL hΨ hτ f)

/-- Comparison of the minima. -/
lemma resU_mono {Ψ' : Matrix n n ℂ} (hΨ' : Ψ'.PosDef) {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ v, (sform Ψ' v v).re ≤ a * (sform Ψ v v).re) (f : n → ℂ) :
    (sform (resU L Ψ' τ) f f).re ≤ a * (sform (resU L Ψ τ) f f).re := by
  set g := resR L Ψ τ *ᵥ f with hg
  refine (resU_le hL hΨ' hτ f (f - g)).trans ?_
  rw [sub_sub_cancel, resU_value hL hΨ hτ f, ← hg, ← Complex.ofReal_inv, Complex.add_re, Complex.re_ofReal_mul,
    mul_add]
  have p : 0 ≤ τ⁻¹ * (sform L (f - g) (f - g)).re :=
    mul_nonneg (inv_nonneg.2 hτ.le) (hL.re_dotProduct_nonneg _)
  exact add_le_add (h g) (le_mul_of_one_le_left p ha)

lemma resU_posSemidef {Ψ' : Matrix n n ℂ} (hΨ' : Ψ'.PosDef) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ v, (sform Ψ' v v).re ≤ a * (sform Ψ v v).re) :
    ((b : ℂ) • resU L Ψ τ - resU L Ψ' τ).PosSemidef := by
  have hH : ((b : ℂ) • resU L Ψ τ - resU L Ψ' τ).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ (resU_herm hL hΨ' hτ)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (resU_herm hL hΨ hτ).eq, Complex.star_def,
      Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  refine Complex.nonneg_iff.2 ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul]
  have h1 := resU_mono hL hΨ hτ hΨ' ha h x
  have h2 := mul_le_mul_of_nonneg_right hab (resU_nonneg hL hΨ hτ x)
  unfold sform at h1 h2
  linarith

lemma resU_sub {Ψ' : Matrix n n ℂ} (hΨ' : Ψ'.PosDef) :
    resU L Ψ τ - resU L Ψ' τ = (resR L Ψ τ)ᴴ * (Ψ - Ψ') * resR L Ψ' τ := by
  have e1 : resR L Ψ' τ = 1 - (τ : ℂ) • ((L + (τ : ℂ) • Ψ')⁻¹ * Ψ') := resR_eq hL hΨ' hτ
  have e2 : (resR L Ψ τ)ᴴ = 1 - (τ : ℂ) • (Ψ * (L + (τ : ℂ) • Ψ)⁻¹) := by
    have hM : (L + (τ : ℂ) • Ψ).IsHermitian :=
      hL.isHermitian.add (hΨ.smul (Complex.zero_lt_real.2 hτ)).isHermitian
    rw [resR_eq hL hΨ hτ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hM.inv.eq, hΨ.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have key : resU L Ψ τ * ((L + (τ : ℂ) • Ψ')⁻¹ * Ψ') = Ψ * (L + (τ : ℂ) • Ψ)⁻¹ * resU L Ψ' τ := by
    have h1 : resU L Ψ τ = Ψ * (L + (τ : ℂ) • Ψ)⁻¹ * L := by
      rw [resU, resR, Matrix.mul_assoc]
    rw [resU_eq' hL hΨ' hτ, h1]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, ← resU_adj hL hΨ hτ, Matrix.sub_mul, Matrix.mul_assoc _ Ψ', ← resU]
  rw [e1, e2, Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, key]
  abel

end Forms

/-- The Euclidean length of `A x`. -/
noncomputable def len (A : Matrix n n ℂ) (x : n → ℂ) : ℝ := ‖WithLp.toLp 2 (A *ᵥ x)‖

lemma len_le (A : Matrix n n ℂ) (x : n → ℂ) : len A x ≤ matOpNorm A * len 1 x := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  rw [Matrix.toEuclideanCLM_toLp] at h
  simpa only [len, matOpNorm, Matrix.one_mulVec] using h

omit [DecidableEq n] in
lemma sform_gram (A B : Matrix n n ℂ) (x y : n → ℂ) :
    sform (Aᴴ * B) x y = ⟪WithLp.toLp 2 (A *ᵥ x), WithLp.toLp 2 (B *ᵥ y)⟫_ℂ := by
  rw [sform, EuclideanSpace.inner_toLp_toLp, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    dotProduct_comm, Matrix.star_mulVec]

omit [DecidableEq n] in
lemma re_sform_gram (A : Matrix n n ℂ) (x : n → ℂ) : (sform (Aᴴ * A) x x).re = len A x ^ 2 := by
  rw [sform_gram]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- What is used about a transform within `1/4` of the identity. -/
lemma transform_bounds {T : Matrix n n ℂ} (h : matOpNorm (T - 1) ≤ 1 / 4) (x : n → ℂ) :
    3 / 4 * len 1 x ≤ len T x ∧ len T x ≤ 5 / 4 * len 1 x := by
  have h1 : len (T - 1) x ≤ 1 / 4 * len 1 x :=
    (len_le _ x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have e : WithLp.toLp 2 ((T - 1) *ᵥ x) = WithLp.toLp 2 (T *ᵥ x) - WithLp.toLp 2 ((1 : Matrix n n ℂ) *ᵥ x) := by
    rw [Matrix.sub_mulVec, WithLp.toLp_sub]
  unfold len at h1 ⊢
  rw [e] at h1
  have a := norm_sub_norm_le (WithLp.toLp 2 (T *ᵥ x)) (WithLp.toLp 2 ((1 : Matrix n n ℂ) *ᵥ x))
  have b := norm_sub_norm_le (WithLp.toLp 2 ((1 : Matrix n n ℂ) *ᵥ x)) (WithLp.toLp 2 (T *ᵥ x))
  rw [norm_sub_rev] at b
  constructor <;> linarith

lemma posDef_gram {T : Matrix n n ℂ} (h : matOpNorm (T - 1) ≤ 1 / 4) : (Tᴴ * T).PosDef ∧ IsUnit T := by
  have inj : Function.Injective T.mulVec := by
    intro u v huv
    have h1 := (transform_bounds h (u - v)).1
    have h0 : len T (u - v) = 0 := by
      rw [len, Matrix.mulVec_sub, huv, sub_self, WithLp.toLp_zero, norm_zero]
    have h2 : len (1 : Matrix n n ℂ) (u - v) = 0 :=
      le_antisymm (by linarith) (norm_nonneg _)
    rw [len, Matrix.one_mulVec, norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero] at h2
    exact h2
  exact ⟨Matrix.PosDef.conjTranspose_mul_self T inj, Matrix.mulVec_injective_iff_isUnit.1 inj⟩

lemma gram_mono {T T' : Matrix n n ℂ} (h : matOpNorm (T - 1) ≤ 1 / 4) {δ : ℝ} (hδ : matOpNorm (T' - T) ≤ δ)
    (hδ1 : δ ≤ 1 / 2) (v : n → ℂ) : (sform (T'ᴴ * T') v v).re ≤ (1 + 4 * δ) * (sform (Tᴴ * T) v v).re := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  rw [re_sform_gram, re_sform_gram]
  have h1 : len (T' - T) v ≤ δ * len 1 v := (len_le _ v).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have h2 := (transform_bounds h v).1
  have h3 : len T' v ≤ len T v + len (T' - T) v := by
    unfold len
    rw [Matrix.sub_mulVec, WithLp.toLp_sub]
    exact norm_le_norm_add_norm_sub' _ _
  have h4 : len T' v ≤ (1 + 4 / 3 * δ) * len T v := by
    have := mul_le_mul_of_nonneg_left h2 hδ0
    linarith
  have h5 := pow_le_pow_left₀ (norm_nonneg _ : 0 ≤ len T' v) h4 2
  rw [mul_pow] at h5
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith

lemma norm_gram_sub_le {T T' : Matrix n n ℂ} (h : matOpNorm (T - 1) ≤ 1 / 4) (h' : matOpNorm (T' - 1) ≤ 1 / 4)
    {δ : ℝ} (hδ : matOpNorm (T - T') ≤ δ) (a b : n → ℂ) :
    ‖sform (Tᴴ * T - T'ᴴ * T') a b‖ ≤ 5 / 2 * δ * len 1 a * len 1 b := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have ha : len (T - T') a ≤ δ * len 1 a := (len_le _ a).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have hb : len (T - T') b ≤ δ * len 1 b := (len_le _ b).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have e : sform (Tᴴ * T - T'ᴴ * T') a b =
      ⟪WithLp.toLp 2 (T *ᵥ a), WithLp.toLp 2 ((T - T') *ᵥ b)⟫_ℂ +
        ⟪WithLp.toLp 2 ((T - T') *ᵥ a), WithLp.toLp 2 (T' *ᵥ b)⟫_ℂ := by
    have e0 : sform (Tᴴ * T - T'ᴴ * T') a b = sform (Tᴴ * T) a b - sform (T'ᴴ * T') a b := by
      unfold sform
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [e0, sform_gram, sform_gram, Matrix.sub_mulVec, Matrix.sub_mulVec, WithLp.toLp_sub, WithLp.toLp_sub,
      inner_sub_right, inner_sub_left]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have p1 : ‖⟪WithLp.toLp 2 (T *ᵥ a), WithLp.toLp 2 ((T - T') *ᵥ b)⟫_ℂ‖ ≤ 5 / 4 * len 1 a * (δ * len 1 b) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (transform_bounds h a).2 hb (norm_nonneg _)
      (mul_nonneg (by norm_num) (norm_nonneg _)))
  have p2 : ‖⟪WithLp.toLp 2 ((T - T') *ᵥ a), WithLp.toLp 2 (T' *ᵥ b)⟫_ℂ‖ ≤ δ * len 1 a * (5 / 4 * len 1 b) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul ha (transform_bounds h' b).2 (norm_nonneg _)
      (mul_nonneg hδ0 (norm_nonneg _)))
  linarith

/-- The length of `R x` is controlled by the form. -/
lemma len_resR_le {L T : Matrix n n ℂ} {τ : ℝ} (hL : L.PosSemidef) (hτ : 0 < τ) (h : matOpNorm (T - 1) ≤ 1 / 4)
    {Φ : Matrix n n ℂ} {k : ℝ} (hk : 0 ≤ k) (x : n → ℂ)
    (hx : (sform (resU L (Tᴴ * T) τ) x x).re ≤ k ^ 2 * (sform Φ x x).re) :
    len 1 (resR L (Tᴴ * T) τ *ᵥ x) ≤ 4 / 3 * k * √(sform Φ x x).re := by
  have h1 := resU_ge hL (posDef_gram h).1 hτ x
  rw [re_sform_gram] at h1
  have h2 := Real.sqrt_le_sqrt (h1.trans hx)
  have h0 : 0 ≤ len T (resR L (Tᴴ * T) τ *ᵥ x) := norm_nonneg _
  rw [Real.sqrt_sq h0, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk] at h2
  have h3 := (transform_bounds h (resR L (Tᴴ * T) τ *ᵥ x)).1
  linarith

lemma norm_resU_sub_le {L T T' : Matrix n n ℂ} {τ : ℝ} (hL : L.PosSemidef) (hτ : 0 < τ)
    (h : matOpNorm (T - 1) ≤ 1 / 4) (h' : matOpNorm (T' - 1) ≤ 1 / 4) {δ : ℝ} (hδ : matOpNorm (T - T') ≤ δ)
    {Φ : Matrix n n ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hx : ∀ x, (sform (resU L (Tᴴ * T) τ) x x).re ≤ k ^ 2 * (sform Φ x x).re)
    (hx' : ∀ x, (sform (resU L (T'ᴴ * T') τ) x x).re ≤ k ^ 2 * (sform Φ x x).re) (f w : n → ℂ) :
    ‖sform (resU L (Tᴴ * T) τ - resU L (T'ᴴ * T') τ) f w‖ ≤
      40 / 9 * δ * k ^ 2 * √(sform Φ f f).re * √(sform Φ w w).re := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have e : sform (resU L (Tᴴ * T) τ - resU L (T'ᴴ * T') τ) f w =
      sform (Tᴴ * T - T'ᴴ * T') (resR L (Tᴴ * T) τ *ᵥ f) (resR L (T'ᴴ * T') τ *ᵥ w) := by
    rw [resU_sub hL (posDef_gram h).1 hτ (posDef_gram h').1]
    unfold sform
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [e]
  refine (norm_gram_sub_le h h' hδ _ _).trans ?_
  have a := len_resR_le hL hτ h hk f (hx f)
  have b := len_resR_le hL hτ h' hk w (hx' w)
  have := mul_le_mul a b (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hk) (Real.sqrt_nonneg _))
  have := mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) hδ0)
  unfold len at this ⊢
  linarith

omit [DecidableEq n] in
lemma bound_iff (Φ Y : Matrix n n ℂ) {e : ℝ≥0∞} (f w : n → ℂ) {k : ℝ} (hk : 0 ≤ k)
    (h : ‖sform Y f w‖ ≤ k * √(sform Φ f f).re * √(sform Φ w w).re) (he : ENNReal.ofReal k ≤ e) :
    ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ ≤
      e * ENNReal.ofReal √((star f ⬝ᵥ (Φ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ *ᵥ w)).re) := by
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left he _) _)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (mul_nonneg hk (Real.sqrt_nonneg _))]
  exact ENNReal.ofReal_le_ofReal h

omit [DecidableEq n] in
/-- The triangle inequality for the relative norm with a change of reference forms. -/
lemma relNorm_triangle {Φ Φ₁ Φ₂ Y Y₁ Y₂ D : Matrix n n ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hY : Y = Y₁ - Y₂ + D)
    (h₁ : ∀ x, (sform Φ₁ x x).re ≤ a * (sform Φ x x).re) (h₂ : ∀ x, (sform Φ₂ x x).re ≤ b * (sform Φ x x).re)
    (hD : ∀ f w, ‖sform D f w‖ ≤ c * √(sform Φ f f).re * √(sform Φ w w).re) :
    relNorm Φ Y ≤ ENNReal.ofReal a * relNorm Φ₁ Y₁ + ENNReal.ofReal b * relNorm Φ₂ Y₂ + ENNReal.ofReal c := by
  have main : ∀ e₁ e₂ : ℝ≥0∞,
      (∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y₁ *ᵥ w)‖ₑ ≤
        e₁ * ENNReal.ofReal √((star f ⬝ᵥ (Φ₁ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ₁ *ᵥ w)).re)) →
      (∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y₂ *ᵥ w)‖ₑ ≤
        e₂ * ENNReal.ofReal √((star f ⬝ᵥ (Φ₂ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ₂ *ᵥ w)).re)) →
      relNorm Φ Y ≤ ENNReal.ofReal a * e₁ + ENNReal.ofReal b * e₂ + ENNReal.ofReal c := by
    intro e₁ e₂ g₁ g₂
    refine sInf_le fun f w => ?_
    set p := ENNReal.ofReal √((star f ⬝ᵥ (Φ *ᵥ f)).re) with hp
    set q := ENNReal.ofReal √((star w ⬝ᵥ (Φ *ᵥ w)).re) with hq
    have scale : ∀ (Ψ : Matrix n n ℂ) (k : ℝ), 0 < k → (∀ x, (sform Ψ x x).re ≤ k * (sform Φ x x).re) →
        ∀ e : ℝ≥0∞, e * ENNReal.ofReal √((star f ⬝ᵥ (Ψ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Ψ *ᵥ w)).re) ≤
          ENNReal.ofReal k * e * p * q := by
      intro Ψ k hk hΨ e
      have s : ∀ x, ENNReal.ofReal √((star x ⬝ᵥ (Ψ *ᵥ x)).re) ≤
          ENNReal.ofReal √k * ENNReal.ofReal √((star x ⬝ᵥ (Φ *ᵥ x)).re) := by
        intro x
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hk.le]
        exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hΨ x))
      have kk : ENNReal.ofReal √k * ENNReal.ofReal √k = ENNReal.ofReal k := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hk.le]
      refine (mul_le_mul' (mul_le_mul_right (s f) e) (s w)).trans (le_of_eq ?_)
      rw [hp, hq, ← kk]
      ring
    have hDfw : ‖star f ⬝ᵥ (D *ᵥ w)‖ₑ ≤ ENNReal.ofReal c * p * q :=
      bound_iff Φ D f w hc (hD f w) le_rfl
    have e : star f ⬝ᵥ (Y *ᵥ w) = star f ⬝ᵥ (Y₁ *ᵥ w) - star f ⬝ᵥ (Y₂ *ᵥ w) + star f ⬝ᵥ (D *ᵥ w) := by
      rw [hY, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
    rw [e, add_mul, add_mul, add_mul, add_mul]
    refine (enorm_add_le _ _).trans (add_le_add (enorm_sub_le.trans (add_le_add ?_ ?_)) hDfw)
    · exact (g₁ f w).trans (scale Φ₁ a ha h₁ e₁)
    · exact (g₂ f w).trans (scale Φ₂ b hb h₂ e₂)
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  unfold relNorm at main ⊢
  rw [sInf_eq_iInf' {C : ℝ≥0∞ | ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y₁ *ᵥ w)‖ₑ ≤
      C * ENNReal.ofReal √((star f ⬝ᵥ (Φ₁ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ₁ *ᵥ w)).re)},
    sInf_eq_iInf' {C : ℝ≥0∞ | ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y₂ *ᵥ w)‖ₑ ≤
      C * ENNReal.ofReal √((star f ⬝ᵥ (Φ₂ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ₂ *ᵥ w)).re)},
    ENNReal.mul_iInf_of_ne ha0 ENNReal.ofReal_ne_top, ENNReal.mul_iInf_of_ne hb0 ENNReal.ofReal_ne_top,
    ENNReal.iInf_add]
  simp only [ENNReal.add_iInf, ENNReal.iInf_add]
  exact le_iInf fun e₁ => le_iInf fun e₂ => main e₁.1 e₂.1 e₁.2 e₂.2

/-- The reference form of (5.35) is the minimum form, for a real invertible transform. -/
lemma refU_eq {S : Matrix n n ℝ} {T : Matrix n n ℂ} {τ : ℝ} (hL : (1 - cplx S).PosSemidef) (hτ : 0 < τ)
    (hreal : ∀ x y, (T x y).im = 0) (h : matOpNorm (T - 1) ≤ 1 / 4) :
    refU S τ T = resU (1 - cplx S) (Tᴴ * T) τ := by
  have hT : Tᵀ = Tᴴ := by
    ext x y
    exact (Complex.conj_eq_iff_im.2 (hreal y x)).symm
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 (posDef_gram h).2
  have hd' : IsUnit Tᵀ.det := by rwa [Matrix.det_transpose]
  have hinv : (T⁻¹)ᵀ = (Tᵀ)⁻¹ := Matrix.transpose_nonsing_inv _
  set L := 1 - cplx S with hLdef
  set M := L + (τ : ℂ) • (Tᵀ * T) with hM
  have hMd : IsUnit M.det := by
    rw [hM, hT]
    exact isUnit_det_normal hL (posDef_gram h).1 hτ
  have hK : (Tᵀ)⁻¹ * L * T⁻¹ + (τ : ℂ) • 1 = (Tᵀ)⁻¹ * M * T⁻¹ := by
    rw [hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul_cancel_left _ _ hd', Matrix.mul_nonsing_inv _ hd]
  have hKi : ((Tᵀ)⁻¹ * M * T⁻¹)⁻¹ = T * M⁻¹ * Tᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hd,
      Matrix.nonsing_inv_nonsing_inv _ hd', Matrix.mul_assoc]
  rw [resU_eq' hL (posDef_gram h).1 hτ, ← hT, ← hM]
  unfold refU refF refK
  rw [hinv, ← hLdef, hK, hKi]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd', Matrix.nonsing_inv_mul_cancel_left _ _ hd]

lemma energyForm_eq {S : Matrix n n ℝ} {τ : ℝ} (hL : (1 - cplx S).PosSemidef) (hτ : 0 < τ) :
    energyForm S τ 0 = resU (1 - cplx S) ((1 : Matrix n n ℂ)ᴴ * 1) τ := by
  rw [Matrix.conjTranspose_one, mul_one, resU_eq' hL Matrix.PosDef.one hτ, mul_one]
  unfold energyForm
  rw [Complex.ofReal_zero, zero_smul, add_zero, zero_add]

theorem proof : QD.FormsCompareClaim.Stmt := by
  intro cstar hc0 _
  refine ⟨40, by norm_num, fun Λ _ c hc hdeg τ hτ T T' hreal hreal' h h' => ?_⟩
  intro S U U' δ
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx S)‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S (Lib.Walk.walkMatrix_symm)
      (Lib.Walk.walkMatrix_nonneg hc' hdeg) Lib.Walk.walkMatrix_row_sum
  have hherm : (cplx S).IsHermitian := by
    ext x y
    simp [cplx, S, Lib.Walk.walkMatrix_symm y x]
  have hL : (1 - cplx S).PosSemidef := (Lib.Walk.posSemidef_one_add_sub hherm hS).2
  have hδ : matOpNorm (T - T') ≤ δ := le_rfl
  have hδ' : matOpNorm (T' - T) ≤ δ := by
    have : matOpNorm (T' - T) = matOpNorm (T - T') := by
      unfold matOpNorm
      rw [← neg_sub, map_neg, norm_neg]
    exact this.le
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hδ1 : δ ≤ 1 / 2 := by
    have : δ ≤ matOpNorm (T - 1) + matOpNorm (T' - 1) := by
      simp only [δ, matOpNorm]
      rw [← sub_sub_sub_cancel_right T T' 1, map_sub]
      exact norm_sub_le _ _
    linarith
  have hU : U = resU (1 - cplx S) (Tᴴ * T) τ := refU_eq hL hτ hreal h
  have hU' : U' = resU (1 - cplx S) (T'ᴴ * T') τ := refU_eq hL hτ hreal' h'
  have hP := (posDef_gram h).1
  have hP' := (posDef_gram h').1
  have m := gram_mono h hδ' hδ1
  have m' := gram_mono h' hδ hδ1
  have h1 : (1 : ℝ) ≤ 1 + 4 * δ := by linarith
  have h2 : 1 + 4 * δ ≤ 1 + 40 * δ := by linarith
  have base : ∀ {A : Matrix Λ Λ ℂ}, matOpNorm (A - 1) ≤ 1 / 4 → ∀ v,
      (sform (Aᴴ * A) v v).re ≤ 2 * (sform ((1 : Matrix Λ Λ ℂ)ᴴ * 1) v v).re := by
    intro A hA v
    rw [re_sform_gram, re_sform_gram]
    have := pow_le_pow_left₀ (norm_nonneg _ : 0 ≤ len A v) (show len A v ≤ 5 / 4 * len 1 v from
      (transform_bounds hA v).2) 2
    change len A v ^ 2 ≤ (5 / 4 * len 1 v) ^ 2 at this
    nlinarith [sq_nonneg (len (1 : Matrix Λ Λ ℂ) v)]
  have base' : ∀ v, (sform ((1 : Matrix Λ Λ ℂ)ᴴ * 1) v v).re ≤ 2 * (sform (T'ᴴ * T') v v).re := by
    intro v
    rw [re_sform_gram, re_sform_gram]
    have := pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg _) : 0 ≤ 3 / 4 * len 1 v)
      (transform_bounds h' v).1 2
    nlinarith [sq_nonneg (len (1 : Matrix Λ Λ ℂ) v)]
  have hI : ((1 : Matrix Λ Λ ℂ)ᴴ * 1).PosDef := by
    rw [Matrix.conjTranspose_one, mul_one]
    exact Matrix.PosDef.one
  have hE : energyForm S τ 0 = resU (1 - cplx S) ((1 : Matrix Λ Λ ℂ)ᴴ * 1) τ := energyForm_eq hL hτ
  have UE : ∀ {A : Matrix Λ Λ ℂ}, matOpNorm (A - 1) ≤ 1 / 4 → ∀ x,
      (sform (resU (1 - cplx S) (Aᴴ * A) τ) x x).re ≤ (3 / 2) ^ 2 * (sform (energyForm S τ 0) x x).re := by
    intro A hA x
    rw [hE]
    refine (resU_mono hL hI hτ (posDef_gram hA).1 one_le_two (base hA) x).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (resU_nonneg hL hI hτ x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU, hU']
    exact resU_posSemidef hL hP' hτ hP h1 h2 m'
  · rw [hU, hU']
    exact resU_posSemidef hL hP hτ hP' h1 h2 m
  · unfold relNorm
    refine sInf_le fun f w => bound_iff _ _ f w (mul_nonneg (by norm_num) hδ0) ?_ le_rfl
    rw [hU, hU']
    refine (norm_resU_sub_le hL hτ h h' hδ (by norm_num : (0 : ℝ) ≤ 3 / 2) (UE h) (UE h') f w).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  · intro X X' _ _
    have a0 : (0 : ℝ) < 1 + 40 * δ := by linarith
    have UU : ∀ x, (sform U x x).re ≤ (1 + 40 * δ) * (sform U' x x).re := by
      intro x
      rw [hU, hU']
      exact (resU_mono hL hP' hτ hP h1 m' x).trans (mul_le_mul_of_nonneg_right h2 (resU_nonneg hL hP' hτ x))
    have EU : ∀ x, (sform (energyForm S τ 0) x x).re ≤ 40 * (sform U' x x).re := by
      intro x
      rw [hE, hU']
      refine (resU_mono hL hP' hτ hI one_le_two base' x).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (resU_nonneg hL hP' hτ x)
    have D : ∀ f w, ‖sform (U - U') f w‖ ≤ 40 * δ * √(sform U' f f).re * √(sform U' w w).re := by
      intro f w
      have k2 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
      rw [hU, hU']
      refine (norm_resU_sub_le hL hτ h h' hδ (Real.sqrt_nonneg 3) (Φ := resU (1 - cplx S) (T'ᴴ * T') τ)
        (fun x => ?_) (fun x => ?_) f w).trans ?_
      · rw [k2]
        refine (resU_mono hL hP' hτ hP h1 m' x).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (resU_nonneg hL hP' hτ x)
      · rw [k2]
        exact le_mul_of_one_le_left (resU_nonneg hL hP' hτ x) (by norm_num)
      · rw [k2]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        linarith
    refine relNorm_triangle (Φ := U') (Φ₁ := U) (Φ₂ := energyForm S τ 0) (D := U - U') a0 (by norm_num)
      (mul_nonneg (by norm_num) hδ0) ?_ UU EU D
    unfold U
    abel

end QD.FormsCompareClaim
