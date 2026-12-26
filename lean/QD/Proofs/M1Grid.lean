module

public import QD.Statements.M1.M1Grid
public import QD.Statements.M1.M1Walk
public import QD.Lib.RelNormForms
public import Mathlib.Analysis.Matrix.Order
import QD.Lib.CellAverage
import QD.Lib.DirichletForms
import QD.Lib.MatrixNorms
import QD.Lib.Transforms
import QD.Lib.Walk

/-!
# Proof of Lemma 5.15, a change of the grid

The difference of the two transforms kills the constants and has range `R`, so the
Poincaré inequality ((5.13)) on enlarged cubes of side `3⌈R⌉` bounds it by `CR (1 - S)^{1/2}`. The two reference forms are
compared through their variational formula `⟨x, 𝓕_* x⟩ = min_w ‖x - Tw‖² + τ⁻¹⟨w, (1 - S) w⟩`, the dual of (5.54).
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal ComplexConjugate

open QD.Lib.RelNormForms QD.Lib.DirichletForms

namespace QD.M1Grid

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The reference form -/

/-- The quadratic form of a matrix. -/
@[expose] noncomputable def qf (A : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

/-- The squared Euclidean length. -/
@[expose] noncomputable def len2 (x : n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 x‖ ^ 2

omit [DecidableEq n] in
lemma dot_self_eq (x : n → ℂ) : star x ⬝ᵥ x = (len2 x : ℂ) := by
  have h : star x ⬝ᵥ x = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h, inner_self_eq_norm_sq_to_K, len2, Complex.ofReal_pow]
  rfl

/-- The completion of the square for `1 + τ⁻¹ K`. -/
lemma square_completion (K : Matrix n n ℂ) (hK : K.PosSemidef) {τ : ℝ} (hτ : 0 < τ) (x : n → ℂ) :
    ∃ z : n → ℂ, ∀ z' : n → ℂ, len2 (x - z') + τ⁻¹ * qf K z' =
      qf (refF τ K) x + qf (1 + ((τ⁻¹ : ℝ) : ℂ) • K) (z' - z) := by
  set A : Matrix n n ℂ := 1 + ((τ⁻¹ : ℝ) : ℂ) • K with hA
  have hAd : A.PosDef :=
    Matrix.PosDef.one.add_posSemidef (hK.smul (by exact_mod_cast (inv_pos.2 hτ).le))
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hAd.isUnit
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hsum : K + (τ : ℂ) • 1 = (τ : ℂ) • A := by
    rw [hA, smul_add, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hτ', one_smul, add_comm]
  have hKA : K = (τ : ℂ) • (A - 1) := by
    rw [hA, add_sub_cancel_left, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hτ', one_smul]
  have hF : refF τ K = 1 - A⁻¹ := by
    have hinv : ((τ : ℂ) • A)⁻¹ = (τ : ℂ)⁻¹ • A⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hτ', one_smul, Matrix.mul_nonsing_inv _ hdet]
    rw [refF, hsum, hinv]
    conv_lhs => arg 1; rw [hKA]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hτ', one_smul, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  refine ⟨A⁻¹ *ᵥ x, fun z' => ?_⟩
  set z := A⁻¹ *ᵥ x with hz
  have hAz : A *ᵥ z = x := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hherm : ∀ u v : n → ℂ, star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [Matrix.star_mulVec, hAd.1.eq, Matrix.dotProduct_mulVec]
  have hKz : star z' ⬝ᵥ (K *ᵥ z') = (τ : ℂ) * (star z' ⬝ᵥ (A *ᵥ z') - star z' ⬝ᵥ z') := by
    conv_lhs => rw [hKA]
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, smul_eq_mul]
  have key : star (x - z') ⬝ᵥ (x - z') + (τ : ℂ)⁻¹ * (star z' ⬝ᵥ (K *ᵥ z')) =
      star x ⬝ᵥ (refF τ K *ᵥ x) + star (z' - z) ⬝ᵥ (A *ᵥ (z' - z)) := by
    have h1 : star z ⬝ᵥ (A *ᵥ z') = star x ⬝ᵥ z' := by rw [hherm, hAz]
    have h2 : star z ⬝ᵥ x = star x ⬝ᵥ z := by
      conv_lhs => rw [← hAz]
      rw [hherm, hAz]
    rw [hKz, inv_mul_cancel_left₀ hτ', hF, Matrix.sub_mulVec, Matrix.one_mulVec, ← hz]
    simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hAz, h1, h2]
    ring
  have h := congrArg Complex.re key
  rw [dot_self_eq, ← Complex.ofReal_inv] at h
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, qf] using h

/-- The variational formula of the reference form of a real transform. -/
lemma refForm_variational {L T : Matrix n n ℂ} (hL : L.PosSemidef) (hT : IsUnit T) (hreal : Tᴴ = Tᵀ) {τ : ℝ}
    (hτ : 0 < τ) (x : n → ℂ) :
    (∃ w, qf (refF τ ((T⁻¹)ᵀ * L * T⁻¹)) x = len2 (x - T *ᵥ w) + τ⁻¹ * qf L w) ∧
      ∀ w, qf (refF τ ((T⁻¹)ᵀ * L * T⁻¹)) x ≤ len2 (x - T *ᵥ w) + τ⁻¹ * qf L w := by
  set K := (T⁻¹)ᵀ * L * T⁻¹ with hK
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hinv : (T⁻¹)ᵀ = (T⁻¹)ᴴ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv, hreal]
  have hKpsd : K.PosSemidef := by
    rw [hK, hinv]
    exact hL.conjTranspose_mul_mul_same _
  have hKT : ∀ w, qf K (T *ᵥ w) = qf L w := by
    intro w
    have h : star (T *ᵥ w) ⬝ᵥ (K *ᵥ (T *ᵥ w)) = star w ⬝ᵥ (L *ᵥ w) := by
      have h1 : T⁻¹ *ᵥ (T *ᵥ w) = w := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      rw [hK, hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec, h1]
    exact congrArg Complex.re h
  obtain ⟨z, hz⟩ := square_completion K hKpsd hτ x
  have hA : (1 + ((τ⁻¹ : ℝ) : ℂ) • K).PosSemidef :=
    Matrix.PosSemidef.one.add (hKpsd.smul (by exact_mod_cast (inv_pos.2 hτ).le))
  constructor
  · refine ⟨T⁻¹ *ᵥ z, ?_⟩
    have h1 : T *ᵥ (T⁻¹ *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h0 : qf (1 + ((τ⁻¹ : ℝ) : ℂ) • K) (z - z) = 0 := by simp [qf]
    rw [← hKT, h1, hz z, h0, add_zero]
  · intro w
    rw [← hKT, hz]
    exact le_add_of_nonneg_right (hA.re_dotProduct_nonneg _)

/-- The reference forms of two transforms that differ by little compared with the form `L` are comparable. -/
lemma qf_refForm_le {L T T' : Matrix n n ℂ} (hL : L.PosSemidef) (hT : IsUnit T) (hreal : Tᴴ = Tᵀ) (hT' : IsUnit T')
    (hreal' : T'ᴴ = T'ᵀ) {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 ≤ β)
    (hdiff : ∀ w, √(len2 ((T' - T) *ᵥ w)) ≤ β * √(τ⁻¹ * qf L w)) (x : n → ℂ) :
    qf (refF τ ((T'⁻¹)ᵀ * L * T'⁻¹)) x ≤ (1 + β) ^ 2 * qf (refF τ ((T⁻¹)ᵀ * L * T⁻¹)) x := by
  obtain ⟨w, hw⟩ := (refForm_variational hL hT hreal hτ x).1
  have h' := (refForm_variational hL hT' hreal' hτ x).2 w
  have hb0 : 0 ≤ τ⁻¹ * qf L w := mul_nonneg (inv_nonneg.2 hτ.le) (hL.re_dotProduct_nonneg w)
  set a := ‖WithLp.toLp 2 (x - T *ᵥ w)‖ with ha
  set b := √(τ⁻¹ * qf L w) with hb
  have hb2 : τ⁻¹ * qf L w = b ^ 2 := (Real.sq_sqrt hb0).symm
  have ha0 : 0 ≤ a := norm_nonneg _
  have hbn : 0 ≤ b := Real.sqrt_nonneg _
  have htri : ‖WithLp.toLp 2 (x - T' *ᵥ w)‖ ≤ a + β * b := by
    have e : x - T' *ᵥ w = (x - T *ᵥ w) - (T' - T) *ᵥ w := by
      rw [Matrix.sub_mulVec]
      abel
    rw [e, WithLp.toLp_sub]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    have h := hdiff w
    rwa [len2, Real.sqrt_sq (norm_nonneg _)] at h
  have hsq : len2 (x - T' *ᵥ w) ≤ (a + β * b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [hw, hb2, show len2 (x - T *ᵥ w) = a ^ 2 from rfl]
  rw [hb2] at h'
  refine h'.trans ((add_le_add hsq le_rfl).trans ?_)
  have h1 : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg a), mul_nonneg (sq_nonneg β) (sq_nonneg a),
    mul_nonneg hβ (sq_nonneg b)]

/-- The relative error of `F` with respect to two comparable forms. -/
lemma relNorm_compare {F Φ Φ' : Matrix n n ℂ} (hΦ : Φ.IsHermitian) (hΦ' : Φ'.IsHermitian) (hΦ'0 : ∀ x, 0 ≤ qf Φ' x)
    {k : ℝ} (hk : 1 ≤ k) (h1 : ∀ x, qf Φ x ≤ k * qf Φ' x) (h2 : ∀ x, qf Φ' x ≤ k * qf Φ x) {e : ℝ} (he : 0 ≤ e)
    (h : relNorm Φ (F - Φ) ≤ ENNReal.ofReal e) : relNorm Φ' (F - Φ') ≤ ENNReal.ofReal (e * k + (k - 1)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 ≤ k - 1 := by linarith
  refine relNorm_le_of_norm_form_le (add_nonneg (mul_nonneg he hk0.le) hk1) fun f w => ?_
  have hlen : ∀ u, formLen Φ u ≤ √k * formLen Φ' u := by
    intro u
    rw [formLen, formLen, ← Real.sqrt_mul hk0.le]
    exact Real.sqrt_le_sqrt (h1 u)
  have hfirst : ‖star f ⬝ᵥ ((F - Φ) *ᵥ w)‖ ≤ e * k * formLen Φ' f * formLen Φ' w := by
    refine (norm_form_le_of_relNorm_le he h f w).trans ?_
    have h3 : formLen Φ f * formLen Φ w ≤ (√k * formLen Φ' f) * (√k * formLen Φ' w) :=
      mul_le_mul (hlen f) (hlen w) (formLen_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (formLen_nonneg _ _))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h3 he).trans_eq ?_
    linear_combination e * formLen Φ' f * formLen Φ' w * Real.mul_self_sqrt hk0.le
  have hform : ∀ (c : ℝ) (A B : Matrix n n ℂ) (u : n → ℂ),
      (star u ⬝ᵥ ((c : ℂ) • A - B) *ᵥ u).re = c * qf A u - qf B u := by
    intro c A B u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul]
    rfl
  have hpsd : ∀ A : Matrix n n ℂ, A.IsHermitian → (∀ u, 0 ≤ qf A u) → A.PosSemidef := by
    intro A hA h0
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun u => ?_
    exact Complex.nonneg_iff.2 ⟨h0 u, (hA.im_star_dotProduct_mulVec_self u).symm⟩
  have hsmul : ∀ c : ℝ, ((c : ℂ) • Φ').IsHermitian := fun c =>
    IsSelfAdjoint.smul (show IsSelfAdjoint (c : ℂ) from Complex.conj_ofReal c) hΦ'
  have hsecond : ‖star f ⬝ᵥ ((Φ - Φ') *ᵥ w)‖ ≤ (k - 1) * formLen Φ' f * formLen Φ' w := by
    refine norm_form_le_of_sandwich hk1 ?_ ?_ f w
    · have e1 : ((k - 1 : ℝ) : ℂ) • Φ' - (Φ - Φ') = (k : ℂ) • Φ' - Φ := by
        rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
        abel
      rw [e1]
      refine hpsd _ ((hsmul k).sub hΦ) fun u => ?_
      change 0 ≤ (star u ⬝ᵥ ((k : ℂ) • Φ' - Φ) *ᵥ u).re
      rw [hform]
      exact sub_nonneg.2 (h1 u)
    · have e2 : ((k - 1 : ℝ) : ℂ) • Φ' + (Φ - Φ') = ((2 - k : ℝ) : ℂ) • (-Φ') - -Φ := by
        push_cast
        module
      rw [e2]
      have hH : (((2 - k : ℝ) : ℂ) • (-Φ') - -Φ).IsHermitian :=
        (IsSelfAdjoint.smul (show IsSelfAdjoint ((2 - k : ℝ) : ℂ) from Complex.conj_ofReal _) hΦ'.neg).sub hΦ.neg
      refine hpsd _ hH fun u => ?_
      change 0 ≤ (star u ⬝ᵥ (((2 - k : ℝ) : ℂ) • (-Φ') - -Φ) *ᵥ u).re
      rw [hform]
      have hneg : ∀ A : Matrix n n ℂ, qf (-A) u = -qf A u := by
        intro A
        rw [qf, qf, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
      rw [hneg, hneg]
      have h3 := h2 u
      have h4 := hΦ'0 u
      have h5 : 0 ≤ k * (qf Φ u + (k - 2) * qf Φ' u) := by
        nlinarith [mul_nonneg (sq_nonneg (k - 1)) h4]
      have h6 := nonneg_of_mul_nonneg_right h5 hk0
      linarith
  have esum : F - Φ' = (F - Φ) + (Φ - Φ') := by abel
  rw [esum, Matrix.add_mulVec, dotProduct_add]
  refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq ?_)
  ring

/-- The relative norm is unchanged by an invertible change of the test vectors. -/
lemma relNorm_conj {T : Matrix n n ℂ} (hT : IsUnit T) (Φ Y : Matrix n n ℂ) :
    relNorm (Tᴴ * Φ * T) (Tᴴ * Y * T) = relNorm Φ Y := by
  have h : ∀ (A : Matrix n n ℂ) (f w : n → ℂ),
      star f ⬝ᵥ ((Tᴴ * A * T) *ᵥ w) = star (T *ᵥ f) ⬝ᵥ (A *ᵥ (T *ᵥ w)) := by
    intro A f w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hsurj : ∀ f : n → ℂ, T *ᵥ (T⁻¹ *ᵥ f) = f := by
    intro f
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT), Matrix.one_mulVec]
  unfold relNorm
  refine congrArg sInf (Set.ext fun C => ?_)
  simp only [Set.mem_ofPred_eq, h]
  refine ⟨fun H f w => ?_, fun H f w => H _ _⟩
  have := H (T⁻¹ *ᵥ f) (T⁻¹ *ᵥ w)
  rwa [hsurj, hsurj] at this

/-! ### The estimate of the difference of two averages -/

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The Poincaré inequality (5.13) for the walk on any set of sites, on cubes of side at most `N`. -/
lemma poincare_of_walk (hwalk : QD.M1Walk.Stmt) {cstar : ℝ} (h0 : 0 < cstar) (h12 : cstar ≤ 1 / 12) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ lo hi : Fin 3 → ℤ, lo ≤ hi → box lo hi ⊆ Λ → ∀ N : ℕ, 1 ≤ N → (∀ i, boxSide lo hi i ≤ N) → ∀ w : Λ → ℂ,
        ∑ x : Λ with x.1 ∈ box lo hi, ‖w x - (∑ y : Λ with y.1 ∈ box lo hi, w y) / ((box lo hi).card : ℂ)‖ ^ 2 ≤
          CP * (N : ℝ) ^ 2 * ∑ x : Λ with x.1 ∈ box lo hi, ∑ y : Λ with y.1 ∈ box lo hi,
            walkMatrix c Λ x y * ‖w x - w y‖ ^ 2 := by
  obtain ⟨CP, _, hCP, -, _, h⟩ := hwalk cstar h0 h12 0 0 (by norm_num) le_rfl (by norm_num) 1 le_rfl 1 one_pos
  refine ⟨CP, hCP, fun Λ c hc hdeg lo hi hle hsub N hN hside w => ?_⟩
  set Q := box lo hi with hQ
  set Λ' : Finset (Fin 3 → ℤ) := box lo (fun i => lo i + N - 1) with hΛ'
  have hle' : lo ≤ fun i => lo i + N - 1 := fun i => by
    change lo i ≤ lo i + N - 1
    omega
  have hsides : ∀ i, boxSide lo (fun i => lo i + N - 1) i = N := fun i => by
    unfold boxSide
    ring
  have hQΛ' : Q ⊆ Λ' := by
    intro z hz
    rw [hQ, box, Finset.mem_Icc] at hz
    rw [hΛ', box, Finset.mem_Icc]
    refine ⟨hz.1, fun i => ?_⟩
    have h1 := hside i
    have h2 : z i ≤ hi i := hz.2 i
    unfold boxSide at h1
    change z i ≤ lo i + N - 1
    omega
  obtain ⟨-, -, hP, -, -⟩ := h Λ' lo (fun i => lo i + N - 1) N hle' hΛ' (fun i => (hsides i).le)
    (fun i => by rw [hsides i, one_mul]; exact le_of_eq (by norm_cast)) c hc hdeg
  set W : (Fin 3 → ℤ) → ℂ := fun z => if hz : z ∈ Λ then w ⟨z, hz⟩ else 0 with hW
  have hWw : ∀ x : Λ, W x.1 = w x := fun x => by simp [hW, x.2]
  have hsum : ∀ (L : Finset (Fin 3 → ℤ)), Q ⊆ L → ∀ φ : (Fin 3 → ℤ) → ℂ,
      ∑ x : L with x.1 ∈ Q, φ x.1 = ∑ z ∈ Q, φ z := by
    intro L hL φ
    have e : (Finset.univ.filter fun x : L => x.1 ∈ Q) = Q.subtype (· ∈ L) := by
      ext x
      simp
    rw [e, Finset.sum_subtype_of_mem φ fun z hz => hL hz]
  have hsumR : ∀ (L : Finset (Fin 3 → ℤ)), Q ⊆ L → ∀ φ : (Fin 3 → ℤ) → ℝ,
      ∑ x : L with x.1 ∈ Q, φ x.1 = ∑ z ∈ Q, φ z := by
    intro L hL φ
    have e : (Finset.univ.filter fun x : L => x.1 ∈ Q) = Q.subtype (· ∈ L) := by
      ext x
      simp
    rw [e, Finset.sum_subtype_of_mem φ fun z hz => hL hz]
  have hP' := hP Q lo hi hle hQ hQΛ' N (fun i => by exact_mod_cast hside i) fun x => W x.1
  dsimp only at hP'
  have hS : ∀ (L : Finset (Fin 3 → ℤ)) (x y : L),
      walkMatrix c L x y * ‖W x.1 - W y.1‖ ^ 2 = c.bond x.1 y.1 * ‖W x.1 - W y.1‖ ^ 2 := by
    intro L x y
    by_cases hxy : x = y
    · rw [hxy, sub_self, norm_zero]
      ring
    · rw [walkMatrix, ite_eq_right hxy]
  have hrhs : ∀ (L : Finset (Fin 3 → ℤ)), Q ⊆ L →
      ∑ x : L with x.1 ∈ Q, ∑ y : L with y.1 ∈ Q, walkMatrix c L x y * ‖W x.1 - W y.1‖ ^ 2 =
        ∑ a ∈ Q, ∑ b ∈ Q, c.bond a b * ‖W a - W b‖ ^ 2 := by
    intro L hL
    simp_rw [hS]
    rw [← hsumR L hL fun a => ∑ b ∈ Q, c.bond a b * ‖W a - W b‖ ^ 2]
    exact Finset.sum_congr rfl fun x _ => hsumR L hL fun b => c.bond x.1 b * ‖W x.1 - W b‖ ^ 2
  have hlhs : ∀ (L : Finset (Fin 3 → ℤ)), Q ⊆ L →
      ∑ x : L with x.1 ∈ Q, ‖W x.1 - (∑ y : L with y.1 ∈ Q, W y.1) / (Q.card : ℂ)‖ ^ 2 =
        ∑ a ∈ Q, ‖W a - (∑ b ∈ Q, W b) / (Q.card : ℂ)‖ ^ 2 := by
    intro L hL
    rw [hsum L hL W]
    exact hsumR L hL fun a => ‖W a - (∑ b ∈ Q, W b) / (Q.card : ℂ)‖ ^ 2
  rw [hlhs Λ' hQΛ', hrhs Λ' hQΛ', ← hlhs Λ hsub, ← hrhs Λ hsub] at hP'
  simpa only [hWw] using hP'

/-- A matrix of range `R` which kills the constants is bounded by `C R ‖D‖ (1 - S)^{1/2}`. -/
lemma estimate_of_poincare {CP : ℝ} (hCP : 0 < CP) {c : Cond} (hnn : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (lo hi : Fin 3 → ℤ)
    (hP : ∀ lo' hi' : Fin 3 → ℤ, lo' ≤ hi' → box lo' hi' ⊆ box lo hi → ∀ N : ℕ, 1 ≤ N →
      (∀ i, boxSide lo' hi' i ≤ N) → ∀ w : box lo hi → ℂ,
        ∑ x : box lo hi with x.1 ∈ box lo' hi',
            ‖w x - (∑ y : box lo hi with y.1 ∈ box lo' hi', w y) / ((box lo' hi').card : ℂ)‖ ^ 2 ≤
          CP * (N : ℝ) ^ 2 * ∑ x : box lo hi with x.1 ∈ box lo' hi', ∑ y : box lo hi with y.1 ∈ box lo' hi',
            walkMatrix c (box lo hi) x y * ‖w x - w y‖ ^ 2)
    {R : ℝ} (hR : 1 ≤ R) (D : Matrix (box lo hi) (box lo hi) ℂ) (hD1 : D *ᵥ (fun _ => 1) = 0)
    (hDr : SiteHasRange R D) (w : box lo hi → ℂ) :
    √(∑ x, ‖(D *ᵥ w) x‖ ^ 2) ≤
      √(1944 * CP) * R * matOpNorm D * √(qf (1 - cplx (walkMatrix c (box lo hi))) w) := by
  set S := walkMatrix c (box lo hi) with hS
  set m : ℕ := ⌈R⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
    rw [hm, Ne, Nat.ceil_eq_zero]
    linarith)
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm1
  have hRm : R ≤ m := Nat.le_ceil R
  have hm2 : (m : ℝ) ≤ 2 * R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    rw [← hm] at this
    linarith
  set key : box lo hi → Fin 3 → ℤ := fun x i => x.1 i / (m : ℤ) with hkey
  set K := Finset.univ.image key with hK
  set lo' : (Fin 3 → ℤ) → Fin 3 → ℤ := fun k i => max (lo i) (m * k i - m) with hlo'
  set hi' : (Fin 3 → ℤ) → Fin 3 → ℤ := fun k i => min (hi i) (m * k i + 2 * m - 1) with hhi'
  set F : box lo hi → ℝ := fun y => ∑ z, S y z * ‖w y - w z‖ ^ 2 with hF
  have hSnn : ∀ y z, 0 ≤ S y z := QD.Lib.Walk.walkMatrix_nonneg hnn hdeg
  have hF0 : ∀ y, 0 ≤ F y := fun y => Finset.sum_nonneg fun z _ => mul_nonneg (hSnn y z) (sq_nonneg _)
  have hdiv : ∀ x : box lo hi, ∀ i, (m : ℤ) * key x i ≤ x.1 i ∧ x.1 i < m * key x i + m := by
    intro x i
    have h1 := Int.mul_ediv_add_emod (x.1 i) m
    have h2 := Int.emod_nonneg (x.1 i) hm0.ne'
    have h3 := Int.emod_lt_of_pos (x.1 i) hm0
    simp only [hkey]
    omega
  have hmemΛ : ∀ x : box lo hi, ∀ i, lo i ≤ x.1 i ∧ x.1 i ≤ hi i := by
    intro x i
    have h := Finset.mem_Icc.1 x.2
    exact ⟨h.1 i, h.2 i⟩
  have hBsub : ∀ k, box (lo' k) (hi' k) ⊆ box lo hi := by
    intro k z hz
    rw [box, Finset.mem_Icc] at hz
    rw [box, Finset.mem_Icc]
    exact ⟨fun i => le_trans (le_max_left _ _) (hz.1 i), fun i => le_trans (hz.2 i) (min_le_left _ _)⟩
  -- the bound on one cube of the grid
  have hcube : ∀ k ∈ K, ∑ x with key x = k, ‖(D *ᵥ w) x‖ ^ 2 ≤
      matOpNorm D ^ 2 * (CP * (3 * m : ℝ) ^ 2 * ∑ y : box lo hi with y.1 ∈ box (lo' k) (hi' k), F y) := by
    intro k hk
    obtain ⟨x0, -, hx0⟩ := Finset.mem_image.1 hk
    have hmemB : ∀ x : box lo hi, key x = k → ∀ y : box lo hi, supDist x.1 y.1 ≤ m →
        y.1 ∈ box (lo' k) (hi' k) := by
      intro x hx y hxy
      rw [box, Finset.mem_Icc]
      have h : ∀ i, lo' k i ≤ y.1 i ∧ y.1 i ≤ hi' k i := by
        intro i
        have h1 := hdiv x i
        rw [hx] at h1
        have h2 := hmemΛ y i
        have h3 : (x.1 i - y.1 i).natAbs ≤ m :=
          le_trans (Finset.le_sup (f := fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)) hxy
        simp only [hlo', hhi']
        exact ⟨max_le h2.1 (by omega), le_min h2.2 (by omega)⟩
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    have hx0B : x0.1 ∈ box (lo' k) (hi' k) := by
      refine hmemB x0 hx0 x0 ?_
      have : supDist x0.1 x0.1 = 0 := by simp [supDist]
      omega
    have hle : lo' k ≤ hi' k := by
      rw [box, Finset.mem_Icc] at hx0B
      exact le_trans hx0B.1 hx0B.2
    have hside : ∀ i, boxSide (lo' k) (hi' k) i ≤ ((3 * m : ℕ) : ℤ) := by
      intro i
      have h1 : hi' k i ≤ m * k i + 2 * m - 1 := min_le_right _ _
      have h2 : m * k i - m ≤ lo' k i := le_max_right _ _
      unfold boxSide
      push_cast
      omega
    set μ : ℂ := (∑ y : box lo hi with y.1 ∈ box (lo' k) (hi' k), w y) / ((box (lo' k) (hi' k)).card : ℂ) with hμ
    set g : box lo hi → ℂ := fun y => if y.1 ∈ box (lo' k) (hi' k) then w y - μ else 0 with hg
    have hDg : ∀ x : box lo hi, key x = k → (D *ᵥ w) x = (D *ᵥ g) x := by
      intro x hx
      have hrow : ∑ y, D x y = 0 := by
        have h := congrFun hD1 x
        simpa [Matrix.mulVec, dotProduct] using h
      have h1 : (D *ᵥ w) x = ∑ y, D x y * (w y - μ) := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, zero_mul, sub_zero]
        rfl
      rw [h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y.1 ∈ box (lo' k) (hi' k)
      · simp only [hg, ite_eq_left hy]
      · have h0 : D x y = 0 := by
          refine hDr x y (lt_of_not_ge fun hle => hy (hmemB x hx y ?_))
          exact_mod_cast hle.trans hRm
        simp only [h0, zero_mul]
    have hgsum : ∑ y, ‖g y‖ ^ 2 = ∑ y : box lo hi with y.1 ∈ box (lo' k) (hi' k), ‖w y - μ‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hg]
      split_ifs <;> simp
    have hpo := hP (lo' k) (hi' k) hle (hBsub k) (3 * m) (by omega) hside w
    rw [← hμ, ← hgsum] at hpo
    have hE : ∑ x : box lo hi with x.1 ∈ box (lo' k) (hi' k), ∑ y : box lo hi with y.1 ∈ box (lo' k) (hi' k),
        S x y * ‖w x - w y‖ ^ 2 ≤ ∑ y : box lo hi with y.1 ∈ box (lo' k) (hi' k), F y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun z =>
        mul_nonneg (hSnn x z) (sq_nonneg _)
    push_cast at hpo
    calc ∑ x with key x = k, ‖(D *ᵥ w) x‖ ^ 2 = ∑ x with key x = k, ‖(D *ᵥ g) x‖ ^ 2 :=
          Finset.sum_congr rfl fun x hx => by rw [hDg x (Finset.mem_filter.1 hx).2]
      _ ≤ ∑ x, ‖(D *ᵥ g) x‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ matOpNorm D ^ 2 * ∑ y, ‖g y‖ ^ 2 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le D g
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hpo.trans (mul_le_mul_of_nonneg_left hE (by positivity))) (sq_nonneg _)
  -- the cubes have overlap at most `27`
  have hover : HasOverlapAtMost 27 fun k : K => box (lo' k.1) (hi' k.1) := by
    intro z
    set q : Fin 3 → ℤ := fun i => z i / (m : ℤ) with hq
    have hcard : (Finset.Icc (fun i => q i - 1) (fun i => q i + 1)).card = 27 := by
      rw [Pi.card_Icc]
      have h : ∀ i : Fin 3, (Finset.Icc (q i - 1) (q i + 1)).card = 3 := fun i => by
        rw [Int.card_Icc]
        omega
      simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [← hcard]
    refine Finset.card_le_card_of_injOn Subtype.val (fun k hk => ?_) Subtype.val_injective.injOn
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    have hz : z ∈ Finset.Icc (lo' k.1) (hi' k.1) := hk.2
    rw [Finset.mem_Icc] at hz
    have h : ∀ i, q i - 1 ≤ k.1 i ∧ k.1 i ≤ q i + 1 := by
      intro i
      have h1 : m * k.1 i - m ≤ z i := le_trans (le_max_right _ _) (hz.1 i)
      have h2 : z i ≤ m * k.1 i + 2 * m - 1 := le_trans (hz.2 i) (min_le_right _ _)
      have h3 := Int.mul_ediv_add_emod (z i) m
      have h4 := Int.emod_nonneg (z i) hm0.ne'
      have h5 := Int.emod_lt_of_pos (z i) hm0
      change (m : ℤ) * q i + z i % m = z i at h3
      have h6 : (m : ℤ) * (k.1 i - 1) < m * (q i + 1) := by
        rw [mul_sub, mul_add, mul_one]
        omega
      have h7 : (m : ℤ) * q i < m * (k.1 i + 2) := by
        rw [mul_add]
        omega
      have h8 := lt_of_mul_lt_mul_left h6 hm0.le
      have h9 := lt_of_mul_lt_mul_left h7 hm0.le
      omega
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  set Fz : (Fin 3 → ℤ) → ℝ := fun z => if hz : z ∈ box lo hi then F ⟨z, hz⟩ else 0 with hFz
  have hFzF : ∀ y : box lo hi, Fz y.1 = F y := fun y => by
    simp only [hFz, dite_eq_left y.2, Subtype.coe_eta]
  have hFz0 : ∀ z, 0 ≤ Fz z := fun z => by
    simp only [hFz]
    split_ifs
    · exact hF0 _
    · exact le_rfl
  have hfil : ∀ k, ∑ y : box lo hi with y.1 ∈ box (lo' k) (hi' k), F y = ∑ z ∈ box (lo' k) (hi' k), Fz z := by
    intro k
    have e : (Finset.univ.filter fun y : box lo hi => y.1 ∈ box (lo' k) (hi' k)) =
        (box (lo' k) (hi' k)).subtype (· ∈ box lo hi) := by
      ext y
      rw [Finset.mem_filter, Finset.mem_subtype]
      exact and_iff_right (Finset.mem_univ _)
    simp_rw [← hFzF]
    rw [e, Finset.sum_subtype_of_mem Fz fun z hz => hBsub k hz]
  have htot : ∑ z ∈ box lo hi, Fz z = 2 * qf (1 - cplx S) w := by
    rw [← Finset.sum_coe_sort (box lo hi) Fz]
    simp_rw [hFzF]
    exact dirichlet_eq S QD.Lib.Walk.walkMatrix_symm QD.Lib.Walk.walkMatrix_row_sum w
  have hsum : ∑ k ∈ K, ∑ y : box lo hi with y.1 ∈ box (lo' k) (hi' k), F y ≤ 54 * qf (1 - cplx S) w := by
    simp_rw [hfil]
    rw [← Finset.sum_coe_sort K]
    refine (sum_overlap (Λ := box lo hi) (fun k : K => hBsub k.1) hover Fz hFz0).trans_eq ?_
    rw [htot]
    push_cast
    ring
  have hq0 : 0 ≤ qf (1 - cplx S) w := by
    have h : 0 ≤ ∑ z ∈ box lo hi, Fz z := Finset.sum_nonneg fun z _ => hFz0 z
    rw [htot] at h
    linarith
  have hmain : ∑ x, ‖(D *ᵥ w) x‖ ^ 2 ≤ 1944 * CP * R ^ 2 * matOpNorm D ^ 2 * qf (1 - cplx S) w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := K) fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)]
    refine (Finset.sum_le_sum hcube).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (sq_nonneg _)).trans ?_
    have h1 : (m : ℝ) ^ 2 ≤ 4 * R ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm2 2
      linarith
    have h2 : 0 ≤ matOpNorm D ^ 2 * CP * qf (1 - cplx S) w := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : matOpNorm D ^ 2 * (CP * (3 * (m : ℝ)) ^ 2 * (54 * qf (1 - cplx S) w)) =
        486 * (matOpNorm D ^ 2 * CP * qf (1 - cplx S) w * (m : ℝ) ^ 2) := by ring
    rw [h4]
    linear_combination 486 * h3
  have hD0 : 0 ≤ matOpNorm D := norm_nonneg _
  refine (Real.sqrt_le_sqrt hmain).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hD0, Real.sqrt_sq (by linarith : 0 ≤ R)]

/-! ### The two transforms -/

/-- A transform of a real positive trace is real. -/
lemma conjTranspose_transformT (𝒢 : Finpartition Λ) (τ a : ℝ) (v : Λ → ℝ) :
    (transformT (cellAverage 𝒢) τ 0 (a : ℂ) (fun x => (v x : ℂ)))ᴴ =
      (transformT (cellAverage 𝒢) τ 0 (a : ℂ) (fun x => (v x : ℂ)))ᵀ := by
  ext x y
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact Complex.conj_eq_iff_im.2 (QD.Lib.Transforms.transformT_im 𝒢 τ a v y x)

/-- The difference of the two transforms kills the constants. -/
lemma transformT_sub_mulVec_one (𝒢 𝒢' : Finpartition Λ) (τ : ℝ) (Δ a : ℂ) (v : Λ → ℂ) :
    (transformT (cellAverage 𝒢') τ Δ a v - transformT (cellAverage 𝒢) τ Δ a v) *ᵥ (fun _ => 1) = 0 := by
  have h : ∀ 𝒜 : Finpartition Λ, cellAverage 𝒜 *ᵥ (fun _ => 1) = fun _ => 1 :=
    fun 𝒜 => QD.Lib.cellAverage_mulVec_one 𝒜
  rw [Matrix.sub_mulVec, sub_eq_zero]
  simp only [transformT, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h]

/-- The average of a grid with cells in boxes of side at most `R` has range `R`. -/
lemma cellAverage_eq_zero_of_lt (𝒢 : Finpartition Λ) {R : ℝ}
    (h𝒢 : ∀ Q ∈ 𝒢.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R)
    (x y : Λ) (hxy : R < supDist x.1 y.1) : cellAverage 𝒢 x y = 0 := by
  unfold cellAverage
  refine ite_eq_right fun h => ?_
  obtain ⟨lo, hi, hsub, hside⟩ := h𝒢 _ (𝒢.part_mem.2 x.2)
  have hx := hsub (𝒢.mem_part x.2)
  have hy := hsub (show y.1 ∈ 𝒢.part x.1 by rw [h]; exact 𝒢.mem_part y.2)
  rw [box, Finset.mem_Icc] at hx hy
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  obtain ⟨i, -, hi'⟩ := Finset.exists_mem_eq_sup _ hne fun i => (x.1 i - y.1 i).natAbs
  have h1 : (supDist x.1 y.1 : ℤ) ≤ boxSide lo hi i := by
    have h2 : lo i ≤ x.1 i := hx.1 i
    have h3 : x.1 i ≤ hi i := hx.2 i
    have h4 : lo i ≤ y.1 i := hy.1 i
    have h5 : y.1 i ≤ hi i := hy.2 i
    rw [supDist, hi']
    unfold boxSide
    omega
  have h6 : (supDist x.1 y.1 : ℝ) ≤ (boxSide lo hi i : ℝ) := by exact_mod_cast h1
  exact absurd (h6.trans (hside i)) (not_le.2 hxy)

lemma transformT_sub_range (𝒢 𝒢' : Finpartition Λ) (τ : ℝ) (Δ a : ℂ) (v : Λ → ℂ) {R : ℝ}
    (h𝒢 : ∀ Q ∈ 𝒢.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R)
    (h𝒢' : ∀ Q ∈ 𝒢'.parts, ∃ lo hi : Fin 3 → ℤ, Q ⊆ box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ R) :
    SiteHasRange R (transformT (cellAverage 𝒢') τ Δ a v - transformT (cellAverage 𝒢) τ Δ a v) := by
  intro x y hxy
  simp only [transformT, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    cellAverage_eq_zero_of_lt 𝒢 h𝒢 x y hxy, cellAverage_eq_zero_of_lt 𝒢' h𝒢' x y hxy, sub_self]

theorem proof : QD.M1Walk.Stmt → QD.M1Grid.Stmt := by
  intro hwalk cstar h0 h12 C₁ hC₁
  obtain ⟨CP, hCP, hP⟩ := poincare_of_walk hwalk h0 h12
  set CA : ℝ := √(1944 * CP) with hCA
  have hCA0 : 0 < CA := Real.sqrt_pos.2 (by positivity)
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨min (1 / 2) (1 / (2 * CA * C₁)), 3 * CA, lt_min (by norm_num) (by positivity), by positivity,
    fun Λ hΛ c hc hdeg => ?_⟩
  intro S
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => h0.le.trans (hc x j)
  have hL : (1 - cplx S).PosSemidef := by
    obtain ⟨_, -, -, -, -, h, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg
    exact h
  have hA : ∀ R : ℝ, 1 ≤ R → ∀ D : Matrix Λ Λ ℂ, D *ᵥ (fun _ => 1) = 0 → SiteHasRange R D → ∀ w : Λ → ℂ,
      √(∑ x, ‖(D *ᵥ w) x‖ ^ 2) ≤ CA * R * matOpNorm D * √(qf (1 - cplx S) w) := by
    obtain ⟨lo, hi, -, rfl⟩ := hΛ
    intro R hR D hD1 hDr w
    exact estimate_of_poincare hCP hnn hdeg lo hi (hP (box lo hi) c hc hdeg) hR D hD1 hDr w
  refine ⟨fun R hR D hD1 hDr w => ?_, ?_⟩
  · refine (hA R hR D hD1 hDr w).trans ?_
    have h1 : CA ≤ 3 * CA := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by linarith)) (norm_nonneg _)) (Real.sqrt_nonneg _)
  intro E _ _ s _ hs1 v X _ _ τ h vc _ _ R hR hRh 𝒢 𝒢' h𝒢 h𝒢' T T' hT hT'
  have hτ : 0 < τ := by
    change 0 < 1 - s
    linarith
  have hreal : Tᴴ = Tᵀ := conjTranspose_transformT 𝒢 τ (vStarReal E) v
  have hreal' : T'ᴴ = T'ᵀ := conjTranspose_transformT 𝒢' τ (vStarReal E) v
  have hunit : ∀ A : Matrix Λ Λ ℂ, matOpNorm (A - 1) ≤ min (1 / 2) (1 / (2 * CA * C₁)) → IsUnit A := by
    intro A hA1
    have h1 : ‖1 - A‖ ≤ 1 / 2 := by
      rw [norm_sub_rev]
      exact hA1.trans (min_le_left _ _)
    have h2 := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) h1 (by rw [norm_one]; norm_num)).1
    rwa [one_smul, sub_sub_cancel] at h2
  have hTu := hunit T hT
  have hTu' := hunit T' hT'
  set d : ℝ := matOpNorm (T - 1) + matOpNorm (T' - 1) with hd
  have hd0 : 0 ≤ d := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set β : ℝ := CA * R * √τ * d with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (mul_nonneg (mul_nonneg hCA0.le (by linarith)) (Real.sqrt_nonneg _)) hd0
  have hh : h = (√τ)⁻¹ := by
    change (τ + 0) ^ (-(1 / 2 : ℝ)) = _
    rw [add_zero, Real.rpow_neg hτ.le, Real.sqrt_eq_rpow]
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hRτ : R * √τ ≤ C₁ := by
    rw [hh, ← div_eq_mul_inv, le_div_iff₀ hsτ] at hRh
    exact hRh
  have hRh' : R / h = R * √τ := by rw [hh, div_inv_eq_mul]
  have hdiff : ∀ (A B : Matrix Λ Λ ℂ), (B - A) *ᵥ (fun _ => 1) = 0 → SiteHasRange R (B - A) → ‖B - A‖ ≤ d →
      ∀ w, √(len2 ((B - A) *ᵥ w)) ≤ β * √(τ⁻¹ * qf (1 - cplx S) w) := by
    intro A B h1 h2 h3 w
    have h4 := hA R hR (B - A) h1 h2 w
    have e : √(len2 ((B - A) *ᵥ w)) = √(∑ x, ‖((B - A) *ᵥ w) x‖ ^ 2) := by
      rw [len2, EuclideanSpace.norm_sq_eq]
    have e2 : √(qf (1 - cplx S) w) = √τ * √(τ⁻¹ * qf (1 - cplx S) w) := by
      rw [← Real.sqrt_mul hτ.le, mul_inv_cancel_left₀ hτ.ne']
    rw [e]
    refine h4.trans ?_
    rw [e2, hβ]
    have h5 : CA * R * matOpNorm (B - A) ≤ CA * R * d :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hCA0.le (by linarith))
    refine (mul_le_mul_of_nonneg_right h5 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  have hnorm : ‖T' - T‖ ≤ d ∧ ‖T - T'‖ ≤ d := by
    have h1 : ‖T' - T‖ ≤ d := by
      have e : T' - T = (T' - 1) - (T - 1) := by abel
      rw [e, hd, add_comm]
      exact norm_sub_le _ _
    exact ⟨h1, by rwa [norm_sub_rev]⟩
  have hd1 := hdiff T T' (transformT_sub_mulVec_one 𝒢 𝒢' _ _ _ _) (transformT_sub_range 𝒢 𝒢' _ _ _ _ h𝒢 h𝒢') hnorm.1
  have hd2 := hdiff T' T (transformT_sub_mulVec_one 𝒢' 𝒢 _ _ _ _) (transformT_sub_range 𝒢' 𝒢 _ _ _ _ h𝒢' h𝒢) hnorm.2
  set Φ := refF τ (refK S T) with hΦ
  set Φ' := refF τ (refK S T') with hΦ'
  set F := transfer S τ (cplx X) with hF
  have h1 : ∀ x, qf Φ x ≤ (1 + β) ^ 2 * qf Φ' x := qf_refForm_le hL hTu' hreal' hTu hreal hτ hβ0 hd2
  have h2 : ∀ x, qf Φ' x ≤ (1 + β) ^ 2 * qf Φ x := qf_refForm_le hL hTu hreal hTu' hreal' hτ hβ0 hd1
  have hrel : ∀ A : Matrix Λ Λ ℂ, IsUnit A → Aᴴ = Aᵀ →
      relError S τ A (cplx X) = relNorm (refF τ (refK S A)) (F - refF τ (refK S A)) := by
    intro A hAu hAr
    have e : comparisonC A F - refU S τ A = Aᴴ * (F - refF τ (refK S A)) * A := by
      rw [comparisonC, refU, hAr, Matrix.mul_sub, Matrix.sub_mul]
    rw [relError, ← hF, e, refU, ← hAr, relNorm_conj hAu]
  have hΦpsd : ∀ A : Matrix Λ Λ ℂ, IsUnit A → Aᴴ = Aᵀ →
      (refF τ (refK S A)).IsHermitian ∧ ∀ x, 0 ≤ qf (refF τ (refK S A)) x := by
    intro A hAu hAr
    have hK : (refK S A).PosSemidef := by
      have e : (A⁻¹)ᵀ = (A⁻¹)ᴴ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv, hAr]
      rw [refK, e]
      exact hL.conjTranspose_mul_mul_same _
    constructor
    · have hKt : (refK S A + (τ : ℂ) • 1).PosDef :=
        Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.one.smul (by exact_mod_cast hτ))
      have hcomm : Commute (refK S A) (refK S A + (τ : ℂ) • 1) :=
        (Commute.refl _).add_right ((Commute.one_right _).smul_right _)
      have hdet : IsUnit (refK S A + (τ : ℂ) • 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hKt.isUnit
      have hc : refK S A * (refK S A + (τ : ℂ) • 1)⁻¹ = (refK S A + (τ : ℂ) • 1)⁻¹ * refK S A := by
        set B := refK S A + (τ : ℂ) • 1 with hB
        calc refK S A * B⁻¹ = B⁻¹ * B * (refK S A * B⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
          _ = B⁻¹ * (refK S A * B) * B⁻¹ := by
              rw [hcomm.eq]
              simp only [Matrix.mul_assoc]
          _ = B⁻¹ * refK S A := by
              simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      rw [refF, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hKt.1.eq, hK.1.eq, ← hc]
    · intro x
      obtain ⟨w, hw⟩ := (refForm_variational hL hAu hAr hτ x).1
      change 0 ≤ qf (refF τ ((A⁻¹)ᵀ * (1 - cplx S) * A⁻¹)) x
      rw [hw]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 hτ.le) (hL.re_dotProduct_nonneg w))
  rw [hrel T hTu hreal, hrel T' hTu' hreal', ← hΦ, ← hΦ']
  by_cases htop : relNorm Φ (F - Φ) = ⊤
  · rw [htop, top_add]
    exact le_top
  obtain ⟨e, he, hee⟩ : ∃ e : ℝ, 0 ≤ e ∧ relNorm Φ (F - Φ) = ENNReal.ofReal e :=
    ⟨(relNorm Φ (F - Φ)).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  have hk : (1 : ℝ) ≤ (1 + β) ^ 2 := one_le_pow₀ (by linarith)
  have hmain := relNorm_compare (hΦpsd T hTu hreal).1 (hΦpsd T' hTu' hreal').1 (hΦpsd T' hTu' hreal').2 hk h1 h2 he
    hee.le
  have hβ1 : β ≤ 1 := by
    have h3 : d ≤ 1 / (CA * C₁) := by
      have h4 : matOpNorm (T - 1) ≤ 1 / (2 * CA * C₁) := hT.trans (min_le_right _ _)
      have h5 : matOpNorm (T' - 1) ≤ 1 / (2 * CA * C₁) := hT'.trans (min_le_right _ _)
      refine (add_le_add h4 h5).trans_eq ?_
      field_simp
      ring
    have h6 : β = CA * (R * √τ) * d := by
      rw [hβ]
      ring
    rw [h6]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hRτ hCA0.le) h3 hd0 (mul_nonneg hCA0.le hC₁0.le)).trans_eq ?_
    field_simp
  have hk3 : (1 + β) ^ 2 - 1 ≤ 3 * CA * (R / h) * d := by
    have e3 : 3 * CA * (R / h) * d = 3 * β := by
      rw [hRh', hβ]
      ring
    rw [e3]
    nlinarith [mul_le_mul_of_nonneg_left hβ1 hβ0]
  have hk4 : 0 ≤ 3 * CA * (R / h) * d := le_trans (by linarith) hk3
  refine hmain.trans ?_
  rw [hee, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he, ← ENNReal.ofReal_mul hk4,
    ← ENNReal.ofReal_add he (mul_nonneg hk4 (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 := mul_le_mul_of_nonneg_right hk3 (show 0 ≤ 1 + e by linarith)
  linear_combination h7

end QD.M1Grid
