module

public import QD.Defs.M11.Response
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proposition 16.2: the symbol `ξ^t a ξ (2π)² + ζρ` and its derivatives

The multiplier of Proposition 16.2 in the Fourier convention of Mathlib: coercivity of the quadratic form, and bounds
on the derivatives of the powers of the inverse symbol ("each differentiation of a denominator adds ...").
-/

@[expose] public section

open scoped ContDiff Matrix Nat

namespace QD.PDecay

/-- The frequency space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The bilinear form `(x, y) ↦ x^t a y`. -/
noncomputable def quadBilin (a : Matrix (Fin 3) (Fin 3) ℝ) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ E3) (Matrix.toEuclideanCLM (𝕜 := ℝ) a)

/-- The quadratic form `ξ^t a ξ`. -/
noncomputable def quad (a : Matrix (Fin 3) (Fin 3) ℝ) (ξ : E3) : ℝ :=
  quadBilin a ξ ξ

variable {a : Matrix (Fin 3) (Fin 3) ℝ}

lemma quadBilin_apply (x y : E3) : quadBilin a x y = inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) a y) := by
  simp [quadBilin]

lemma quad_eq_dotProduct (ξ : E3) : quad a ξ = ξ.ofLp ⬝ᵥ (a *ᵥ ξ.ofLp) := by
  rw [quad, quadBilin_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]
  simp

lemma quad_eq_sum (ξ : E3) : quad a ξ = ∑ i, ∑ j, a i j * ξ i * ξ j := by
  rw [quad_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_add_smul (b : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (ξ : E3) :
    quad (a + t • b) ξ = quad a ξ + t * quad b ξ := by
  simp only [quad_eq_dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]

lemma norm_quadBilin_le : ‖quadBilin a‖ ≤ matOpNorm a := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun x y => ?_
  rw [quadBilin_apply]
  calc ‖inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) a y)‖
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) a y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (matOpNorm a * ‖y‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = matOpNorm a * ‖x‖ * ‖y‖ := by ring

lemma abs_quad_le (ξ : E3) : |quad a ξ| ≤ matOpNorm a * ‖ξ‖ ^ 2 := by
  have h := (quadBilin a).le_opNorm₂ ξ ξ
  rw [Real.norm_eq_abs] at h
  calc |quad a ξ| ≤ ‖quadBilin a‖ * ‖ξ‖ * ‖ξ‖ := h
    _ ≤ matOpNorm a * ‖ξ‖ * ‖ξ‖ := by
        gcongr
        exact norm_quadBilin_le
    _ = matOpNorm a * ‖ξ‖ ^ 2 := by ring

lemma quad_nonneg (ha : a.PosDef) (ξ : E3) : 0 ≤ quad a ξ := by
  rw [quad_eq_dotProduct]
  simpa using ha.posSemidef.dotProduct_mulVec_nonneg ξ.ofLp

lemma quadBilin_comm (hs : a.IsSymm) (x y : E3) : quadBilin a x y = quadBilin a y x := by
  rw [quadBilin_apply, quadBilin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp only [star_trivial]
  rw [dotProduct_comm (a *ᵥ y.ofLp), dotProduct_comm (a *ᵥ x.ofLp), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hs.eq, dotProduct_comm]

lemma norm_sq_le_quad (hs : a.IsSymm) (ha : a.PosDef) (ξ : E3) : ‖ξ‖ ^ 2 ≤ matOpNorm a⁻¹ * quad a ξ := by
  set w : E3 := Matrix.toEuclideanCLM (𝕜 := ℝ) a⁻¹ ξ with hw
  have hAw : Matrix.toEuclideanCLM (𝕜 := ℝ) a w = ξ := by
    have h1 : a * a⁻¹ = 1 := Matrix.mul_nonsing_inv a ((Matrix.isUnit_iff_isUnit_det a).mp ha.isUnit)
    rw [hw, ← mul_apply_eq_comp, ← map_mul, h1, map_one, one_apply_eq_self]
  have hξw : quadBilin a ξ w = ‖ξ‖ ^ 2 := by
    rw [quadBilin_apply, hAw, real_inner_self_eq_norm_sq]
  have hwξ : quadBilin a w ξ = ‖ξ‖ ^ 2 := by rw [quadBilin_comm hs, hξw]
  have hww : quad a w ≤ matOpNorm a⁻¹ * ‖ξ‖ ^ 2 := by
    have h1 : quad a w = quad a⁻¹ ξ := by
      rw [quad, quadBilin_apply, hAw, quad, quadBilin_apply, real_inner_comm, hw]
    rw [h1]
    exact (le_abs_self _).trans (abs_quad_le ξ)
  have hdisc : discrim (quad a ξ) (2 * ‖ξ‖ ^ 2) (quad a w) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have h := quad_nonneg ha (t • ξ + w)
    simp only [quad, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hξw, hwξ] at h ⊢
    linarith
  rw [discrim] at hdisc
  have h0 : 0 ≤ quad a ξ := quad_nonneg ha ξ
  have hn : 0 ≤ matOpNorm a⁻¹ := norm_nonneg _
  rcases eq_or_lt_of_le (sq_nonneg ‖ξ‖) with h | h
  · rw [← h]
    exact mul_nonneg hn h0
  · refine le_of_mul_le_mul_left ?_ h
    have := mul_le_mul_of_nonneg_left hww h0
    nlinarith only [hdisc, this]

/-- The identity of `ℝ³` and all its derivatives are bounded by `1 + ‖ξ‖`. -/
lemma norm_iteratedFDeriv_id_le (n : ℕ) (ξ : E3) :
    ‖iteratedFDeriv ℝ n (fun y : E3 => y) ξ‖ ≤ 1 + ‖ξ‖ := by
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    linarith
  | n + 1 =>
    rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (fun y : E3 => y) = fun _ => ContinuousLinearMap.id ℝ E3 := by
      funext y
      exact fderiv_fun_id
    rw [h]
    match n with
    | 0 =>
      rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right (norm_nonneg _))
    | n + 1 =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp only [Pi.zero_apply, norm_zero]
      positivity

lemma contDiff_quad : ContDiff ℝ ∞ (quad a) :=
  ((quadBilin a).contDiff.comp contDiff_id).clm_apply contDiff_id

lemma norm_iteratedFDeriv_quad_le (n : ℕ) (ξ : E3) :
    ‖iteratedFDeriv ℝ n (quad a) ξ‖ ≤ 2 ^ n * matOpNorm a * (1 + ‖ξ‖) ^ 2 := by
  have h := (quadBilin a).norm_iteratedFDeriv_le_of_bilinear (N := ∞) (f := fun y : E3 => y)
    (g := fun y : E3 => y) contDiff_id contDiff_id ξ (n := n) (by exact_mod_cast le_top)
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : E3 => y) ξ‖ *
      ‖iteratedFDeriv ℝ (n - i) (fun y : E3 => y) ξ‖ ≤ 2 ^ n * (1 + ‖ξ‖) ^ 2 := by
    have h2 : (2 : ℝ) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by
      exact_mod_cast (Nat.sum_range_choose n).symm
    rw [h2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq, ← mul_assoc]
    gcongr <;> exact norm_iteratedFDeriv_id_le _ _
  have h0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun y : E3 => y) ξ‖ * ‖iteratedFDeriv ℝ (n - i) (fun y : E3 => y) ξ‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine (h.trans (mul_le_mul norm_quadBilin_le hsum h0 (norm_nonneg _))).trans_eq ?_
  ring

/-- The symbol `(2π)² ξ^t a ξ + ζρ` of `-div a∇ + ζρ`. -/
noncomputable def sym (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (ζ : ℂ) (ξ : E3) : ℂ :=
  (((2 * Real.pi) ^ 2 * quad a ξ : ℝ) : ℂ) + ζ * ρ

/-- The parameters of proposition 16.2 with their common bound `Λ`. -/
structure Bounds (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (ζ : ℂ) (Λ : ℝ) : Prop where
  symm : a.IsSymm
  posDef : a.PosDef
  rho_pos : 0 < ρ
  re_pos : 0 < ζ.re
  one_le : 1 ≤ Λ
  norm_le : matOpNorm a ≤ Λ
  inv_le : matOpNorm a⁻¹ ≤ Λ
  rho_le : ρ ≤ Λ
  rho_inv_le : ρ⁻¹ ≤ Λ
  re_inv_le : ζ.re⁻¹ ≤ Λ

variable {ρ Λ : ℝ} {ζ : ℂ}

lemma sym_re (ξ : E3) : (sym a ρ ζ ξ).re = (2 * Real.pi) ^ 2 * quad a ξ + ζ.re * ρ := by
  simp only [sym, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]

lemma contDiff_sym : ContDiff ℝ ∞ (sym a ρ ζ) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_quad)).add contDiff_const

lemma continuous_sym : Continuous (sym a ρ ζ) :=
  (contDiff_sym (a := a) (ρ := ρ) (ζ := ζ)).continuous

lemma re_mul_le_norm_sym (ha : a.PosDef) (ξ : E3) : ζ.re * ρ ≤ ‖sym a ρ ζ ξ‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [sym_re]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (quad_nonneg ha ξ))

lemma sym_ne_zero (ha : a.PosDef) (hρ : 0 < ρ) (hζ : 0 < ζ.re) (ξ : E3) : sym a ρ ζ ξ ≠ 0 :=
  norm_pos_iff.mp ((mul_pos hζ hρ).trans_le (re_mul_le_norm_sym ha ξ))

lemma Bounds.one_le_sq_mul (h : Bounds a ρ ζ Λ) (ξ : E3) : 1 ≤ Λ ^ 2 * ‖sym a ρ ζ ξ‖ := by
  have h1 : 1 ≤ Λ * ζ.re := by
    have := mul_le_mul_of_nonneg_right h.re_inv_le h.re_pos.le
    rwa [inv_mul_cancel₀ h.re_pos.ne'] at this
  have h2 : 1 ≤ Λ * ρ := by
    have := mul_le_mul_of_nonneg_right h.rho_inv_le h.rho_pos.le
    rwa [inv_mul_cancel₀ h.rho_pos.ne'] at this
  calc (1 : ℝ) ≤ (Λ * ζ.re) * (Λ * ρ) := one_le_mul_of_one_le_of_one_le h1 h2
    _ = Λ ^ 2 * (ζ.re * ρ) := by ring
    _ ≤ Λ ^ 2 * ‖sym a ρ ζ ξ‖ := by
        gcongr
        exact re_mul_le_norm_sym h.posDef ξ

lemma Bounds.weight_le (h : Bounds a ρ ζ Λ) (ξ : E3) :
    (2 * Real.pi) ^ 2 * (1 + ‖ξ‖) ^ 2 ≤ 130 * Λ ^ 2 * ‖sym a ρ ζ ξ‖ := by
  have hpi : (2 * Real.pi) ^ 2 ≤ 64 := by
    nlinarith only [Real.pi_pos, Real.pi_lt_four]
  have h1 := h.one_le_sq_mul ξ
  have h2 : (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 ≤ Λ * ‖sym a ρ ζ ξ‖ := by
    have hq := (norm_sq_le_quad h.symm h.posDef ξ).trans
      (mul_le_mul_of_nonneg_right h.inv_le (quad_nonneg h.posDef ξ))
    have hre : (2 * Real.pi) ^ 2 * quad a ξ ≤ ‖sym a ρ ζ ξ‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [sym_re]
      exact le_add_of_nonneg_right (mul_nonneg h.re_pos.le h.rho_pos.le)
    calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (Λ * quad a ξ) := by gcongr
      _ = Λ * ((2 * Real.pi) ^ 2 * quad a ξ) := by ring
      _ ≤ Λ * ‖sym a ρ ζ ξ‖ := by
          gcongr
          linarith only [h.one_le]
  have h3 : Λ * ‖sym a ρ ζ ξ‖ ≤ Λ ^ 2 * ‖sym a ρ ζ ξ‖ := by
    gcongr
    exact le_self_pow₀ h.one_le two_ne_zero
  have h4 : (1 + ‖ξ‖) ^ 2 ≤ 2 + 2 * ‖ξ‖ ^ 2 := by nlinarith only [sq_nonneg (‖ξ‖ - 1)]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (2 * Real.pi))
  nlinarith only [h1, h2, h3, h5, hpi]

lemma Bounds.norm_iteratedFDeriv_sym_le (h : Bounds a ρ ζ Λ) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 10) (ξ : E3) :
    ‖iteratedFDeriv ℝ i (sym a ρ ζ) ξ‖ ≤ (2 ^ 20 * Λ ^ 3) ^ i * ‖sym a ρ ζ ξ‖ := by
  have hΛ := h.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hcd : ContDiff ℝ ∞ (fun y => (2 * Real.pi) ^ 2 * quad a y) := contDiff_const.mul contDiff_quad
  have h1 : iteratedFDeriv ℝ i (sym a ρ ζ) ξ =
      iteratedFDeriv ℝ i (fun y => Complex.ofRealLI ((2 * Real.pi) ^ 2 * quad a y)) ξ := by
    have hs : sym a ρ ζ = (fun y => Complex.ofRealLI ((2 * Real.pi) ^ 2 * quad a y)) + fun _ => ζ * ρ := rfl
    have hc : ContDiff ℝ ∞ (fun y => Complex.ofRealLI ((2 * Real.pi) ^ 2 * quad a y)) :=
      Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hcd
    rw [hs, iteratedFDeriv_add_apply (hc.of_le (by exact_mod_cast le_top)).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  have h2 : ‖iteratedFDeriv ℝ i (sym a ρ ζ) ξ‖ =
      (2 * Real.pi) ^ 2 * ‖iteratedFDeriv ℝ i (quad a) ξ‖ := by
    rw [h1]
    have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (x := ξ) (n := ∞) hcd.contDiffAt
      (i := i) (by exact_mod_cast le_top)
    rw [Function.comp_def] at this
    have h3 : (fun y => (2 * Real.pi) ^ 2 * quad a y) = fun y => (2 * Real.pi) ^ 2 • quad a y := rfl
    rw [this, h3, iteratedFDeriv_const_smul_apply' (contDiff_quad.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have h4 : (2 : ℝ) ^ i ≤ 2 ^ 10 := pow_le_pow_right₀ one_le_two hi'
  calc ‖iteratedFDeriv ℝ i (sym a ρ ζ) ξ‖
      ≤ (2 * Real.pi) ^ 2 * (2 ^ 10 * Λ * (1 + ‖ξ‖) ^ 2) := by
        rw [h2]
        refine mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_quad_le i ξ).trans ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h4 h.norm_le (norm_nonneg _) (by positivity))
          (sq_nonneg _)
    _ = 2 ^ 10 * Λ * ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖) ^ 2) := by ring
    _ ≤ 2 ^ 10 * Λ * (130 * Λ ^ 2 * ‖sym a ρ ζ ξ‖) :=
        mul_le_mul_of_nonneg_left (h.weight_le ξ) (by positivity)
    _ = (2 ^ 10 * 130) * Λ ^ 3 * ‖sym a ρ ζ ξ‖ := by ring
    _ ≤ (2 ^ 20 * Λ ^ 3) * ‖sym a ρ ζ ξ‖ := by
        gcongr
        norm_num
    _ ≤ (2 ^ 20 * Λ ^ 3) ^ i * ‖sym a ρ ζ ξ‖ := by
        gcongr
        refine le_self_pow₀ ?_ (by omega)
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hΛ)

/-- The derivatives through order ten of the `n`-th power of the inverse symbol are polynomially bounded. -/
lemma exists_norm_iteratedFDeriv_inv_sym_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (ζ : ℂ) (Λ : ℝ), Bounds a ρ ζ Λ →
      ∀ i ≤ 10, ∀ ξ : E3, ‖iteratedFDeriv ℝ i (fun y => (sym a ρ ζ y ^ n)⁻¹) ξ‖ ≤ C * Λ ^ (2 * n + 30) := by
  set g : ℂ → ℂ := fun z => (z ^ n)⁻¹ with hg
  set C0 : ℝ := ∑ j ∈ Finset.range 11, ‖iteratedFDeriv ℝ j g 1‖ with hC0
  have hC0n : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(10 ! : ℝ) * C0 * (2 ^ 20) ^ 10, by positivity, fun a ρ ζ Λ h i hi ξ => ?_⟩
  have hΛ := h.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  set D0 := sym a ρ ζ ξ with hD0
  have hD0ne : D0 ≠ 0 := sym_ne_zero h.posDef h.rho_pos h.re_pos ξ
  set w : E3 → ℂ := fun y => D0⁻¹ • sym a ρ ζ y with hw
  have hwcd : ContDiff ℝ ∞ w := contDiff_sym.const_smul D0⁻¹
  have hwne : ∀ y, w y ≠ 0 := fun y =>
    smul_ne_zero (inv_ne_zero hD0ne) (sym_ne_zero h.posDef h.rho_pos h.re_pos y)
  have hw1 : w ξ = 1 := by simp [hw, ← hD0, hD0ne]
  have hgcd : ContDiffOn ℝ ∞ g {0}ᶜ :=
    (contDiff_id.pow n).contDiffOn.inv fun z hz => pow_ne_zero _ hz
  have hcomp : ContDiff ℝ ∞ (g ∘ w) := (hwcd.pow n).inv fun y => pow_ne_zero _ (hwne y)
  have hfun : (fun y => (sym a ρ ζ y ^ n)⁻¹) = fun y => (D0 ^ n)⁻¹ • (g ∘ w) y := by
    funext y
    simp only [hg, hw, Function.comp_apply, smul_eq_mul, mul_pow, inv_pow, mul_inv, inv_inv]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hD0ne), one_mul]
  have hB : 1 ≤ 2 ^ 20 * Λ ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hΛ)
  have hbound : ‖iteratedFDeriv ℝ i (g ∘ w) ξ‖ ≤ i ! * C0 * (2 ^ 20 * Λ ^ 3) ^ i := by
    have := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := w) (n := i) (s := Set.univ)
      (t := {0}ᶜ) (x := ξ) (N := ∞) hgcd hwcd.contDiffOn (by exact_mod_cast le_top) isOpen_compl_singleton.uniqueDiffOn
      uniqueDiffOn_univ (fun y _ => hwne y) (Set.mem_univ _) (C := C0) (D := 2 ^ 20 * Λ ^ 3) ?_ ?_
    · rwa [iteratedFDerivWithin_univ] at this
    · intro j hj
      rw [hw1, iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton (by simp)]
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j g 1‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (by omega))
    · intro j hj hji
      rw [iteratedFDerivWithin_univ, hw, iteratedFDeriv_const_smul_apply'
        (contDiff_sym.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hD0ne), mul_comm]
      exact h.norm_iteratedFDeriv_sym_le hj (hji.trans hi) ξ
  have hinv : ‖(D0 ^ n)⁻¹‖ ≤ Λ ^ (2 * n) := by
    rw [norm_inv, norm_pow, pow_mul, ← inv_pow]
    gcongr
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hD0ne)]
    exact h.one_le_sq_mul ξ
  rw [hfun, iteratedFDeriv_const_smul_apply' (hcomp.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul]
  calc ‖(D0 ^ n)⁻¹‖ * ‖iteratedFDeriv ℝ i (g ∘ w) ξ‖
      ≤ Λ ^ (2 * n) * (i ! * C0 * (2 ^ 20 * Λ ^ 3) ^ i) := by gcongr
    _ ≤ Λ ^ (2 * n) * (10 ! * C0 * (2 ^ 20 * Λ ^ 3) ^ 10) := by gcongr
    _ = (10 ! : ℝ) * C0 * (2 ^ 20) ^ 10 * Λ ^ (2 * n + 30) := by
        rw [mul_pow, ← pow_mul Λ, pow_add]
        ring

end QD.PDecay
