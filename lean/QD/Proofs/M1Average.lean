module

public import QD.Statements.M1.M1Average
public import QD.Statements.M1.M1Grid
public import QD.Statements.M1.M1Walk
import QD.Lib.DirichletForms
import QD.Lib.RelNormForms
import QD.Lib.Walk
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Lemma 5.16

The bound on `(T' - T) f` splits `f` by the spectrum of `1 - S` at `r⁻²`: on the low part
the estimate of Lemma 5.15, on the rest the operator norm. The relative-norm bound uses
`Vᵗ Y V - Y = (V - 1)ᵗ Y V + Y (V - 1)` and that `ℰ` is real.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace QD.M1Average

open QD.Lib.RelNormForms

variable {n : Type*} [Fintype n] [DecidableEq n] {L ℰ D : Matrix n n ℂ}

omit [DecidableEq n] in
/-- The quadratic form is monotone in the matrix. -/
private lemma re_form_mono {A B : Matrix n n ℂ} (h : A ≤ B) (f : n → ℂ) :
    (star f ⬝ᵥ (A *ᵥ f)).re ≤ (star f ⬝ᵥ (B *ᵥ f)).re := by
  have h1 := (Matrix.le_iff.1 h).re_dotProduct_nonneg f
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h1
  exact h1

omit [DecidableEq n] in
/-- The form at the image of a Hermitian matrix. -/
private lemma form_mulVec_of_isHermitian {P : Matrix n n ℂ} (hP : P.IsHermitian) (A : Matrix n n ℂ) (f : n → ℂ) :
    star (P *ᵥ f) ⬝ᵥ (A *ᵥ (P *ᵥ f)) = star f ⬝ᵥ ((P * A * P) *ᵥ f) := by
  rw [Matrix.star_mulVec, hP.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- The squared Euclidean norm is the form of the identity. -/
private lemma re_form_one (f : n → ℂ) : (star f ⬝ᵥ ((1 : Matrix n n ℂ) *ᵥ f)).re = ‖WithLp.toLp 2 f‖ ^ 2 := by
  rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The splitting of a vector at the spectral value `r⁻²` of `L ⪰ 0`: the low part has small `L`-form, the rest small
norm, both controlled by the form of `min 1 (r² L)`. -/
private lemma spectral_split (hL : L.PosSemidef) {r : ℝ} (hr : 0 < r) (f : n → ℂ) :
    ∃ g : n → ℂ,
      formLen L g ≤ √(star f ⬝ᵥ (cfc (fun u : ℝ => min 1 (r ^ 2 * u)) L *ᵥ f)).re / r ∧
      ‖WithLp.toLp 2 (f - g)‖ ≤ √(star f ⬝ᵥ (cfc (fun u : ℝ => min 1 (r ^ 2 * u)) L *ᵥ f)).re := by
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have hspec : ∀ x ∈ spectrum ℝ L, 0 ≤ x := fun x hx =>
    spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set χ : ℝ → ℝ := fun u => if r ^ 2 * u ≤ 1 then 1 else 0 with hχ
  have hP : ∀ a : ℝ → ℝ, (cfc a L).IsHermitian := fun a => cfc_predicate a L
  have h1 : cfc (fun u => 1 - χ u) L = 1 - cfc χ L := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) χ L (hc _) (hc _), cfc_const_one ℝ L hsa]
  have hlow : cfc χ L * L * cfc χ L = cfc (fun u => χ u * u * χ u) L := by
    rw [cfc_mul (fun u => χ u * u) χ L (hc _) (hc _), cfc_mul χ (fun u => u) L (hc _) (hc _), cfc_id' ℝ L hsa]
  refine ⟨cfc χ L *ᵥ f, ?_, ?_⟩
  · rw [le_div_iff₀ hr]
    refine Real.le_sqrt_of_sq_le ?_
    change (√(star (cfc χ L *ᵥ f) ⬝ᵥ (L *ᵥ (cfc χ L *ᵥ f))).re * r) ^ 2 ≤ _
    rw [form_mulVec_of_isHermitian (hP χ), hlow]
    have h2 : cfc (fun u => r ^ 2 * (χ u * u * χ u)) L ≤ cfc (fun u : ℝ => min 1 (r ^ 2 * u)) L := by
      refine cfc_mono (fun x hx => ?_) (hc _) (hc _)
      have hx0 := hspec x hx
      simp only [hχ]
      split_ifs with h
      · rw [one_mul, mul_one, min_eq_right h]
      · rw [zero_mul, zero_mul, mul_zero]
        exact le_min zero_le_one (mul_nonneg hr2.le hx0)
    have h3 := re_form_mono h2 f
    rw [cfc_const_mul (r ^ 2) (fun u => χ u * u * χ u) L (hc _), Matrix.smul_mulVec, dotProduct_smul,
      Complex.smul_re, smul_eq_mul] at h3
    have h4 : 0 ≤ (star f ⬝ᵥ (cfc (fun u => χ u * u * χ u) L *ᵥ f)).re := by
      have h5 : 0 ≤ cfc (fun u => χ u * u * χ u) L := by
        refine cfc_nonneg fun x hx => ?_
        have hx0 := hspec x hx
        simp only [hχ]
        split_ifs <;> simp [hx0]
      exact (Matrix.nonneg_iff_posSemidef.1 h5).re_dotProduct_nonneg f
    rwa [mul_pow, Real.sq_sqrt h4, mul_comm]
  · have h2 : (1 - cfc χ L) *ᵥ f = f - cfc χ L *ᵥ f := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← re_form_one, ← h2, ← h1, form_mulVec_of_isHermitian (hP _), Matrix.mul_one,
      ← cfc_mul (fun u => 1 - χ u) (fun u => 1 - χ u) L (hc _) (hc _)]
    refine re_form_mono (cfc_mono (fun x hx => ?_) (hc _) (hc _)) f
    have hx0 := hspec x hx
    simp only [hχ]
    split_ifs with h
    · rw [sub_self, zero_mul]
      exact le_min zero_le_one (mul_nonneg hr2.le hx0)
    · rw [sub_zero, one_mul, min_eq_left (not_le.1 h).le]

/-- The first bound of (5.55) for any `D` which is bounded by `K` on the form of `L` and by `δ` in norm. -/
private lemma norm_mulVec_le_of_floor (hL : L.PosSemidef) {r c₁ K δ : ℝ} (hr : 0 < r) (hc₁ : 0 < c₁) (hK : 0 ≤ K)
    (hfl : (ℰ - (c₁ : ℂ) • cfc (fun u : ℝ => min 1 (r ^ 2 * u)) L).PosSemidef)
    (hform : ∀ w : n → ℂ, ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ K * formLen L w)
    (hop : ∀ w : n → ℂ, ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ δ * ‖WithLp.toLp 2 w‖) (hδ : 0 ≤ δ) (f : n → ℂ) :
    ‖WithLp.toLp 2 (D *ᵥ f)‖ ≤ (K / r + δ) / √c₁ * formLen ℰ f := by
  obtain ⟨g, hlow, hhigh⟩ := spectral_split hL hr f
  set Q := (star f ⬝ᵥ (cfc (fun u : ℝ => min 1 (r ^ 2 * u)) L *ᵥ f)).re with hQ
  have hQℰ : √Q ≤ formLen ℰ f / √c₁ := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hc₁), mul_comm, ← Real.sqrt_mul hc₁.le]
    refine Real.sqrt_le_sqrt ?_
    have h := re_form_mono (Matrix.le_iff.2 hfl) f
    rwa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  have hsplit : WithLp.toLp 2 (D *ᵥ f) = WithLp.toLp 2 (D *ᵥ g) + WithLp.toLp 2 (D *ᵥ (f - g)) := by
    rw [← WithLp.toLp_add, ← Matrix.mulVec_add, add_sub_cancel]
  calc ‖WithLp.toLp 2 (D *ᵥ f)‖
      ≤ K * formLen L g + δ * ‖WithLp.toLp 2 (f - g)‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add (hform _) (hop _))
    _ ≤ K * (√Q / r) + δ * √Q := by gcongr
    _ = (K / r + δ) * √Q := by ring
    _ ≤ (K / r + δ) * (formLen ℰ f / √c₁) := by gcongr
    _ = (K / r + δ) / √c₁ * formLen ℰ f := by ring

/-- The triangle inequality for a positive semidefinite form. -/
private lemma formLen_add_le (hℰ : ℰ.PosSemidef) (u v : n → ℂ) : formLen ℰ (u + v) ≤ formLen ℰ u + formLen ℰ v := by
  have hsq : ∀ w : n → ℂ, formLen ℰ w ^ 2 = (star w ⬝ᵥ (ℰ *ᵥ w)).re := fun w =>
    Real.sq_sqrt (hℰ.re_dotProduct_nonneg w)
  have hcross : ∀ a b : n → ℂ, (star a ⬝ᵥ (ℰ *ᵥ b)).re ≤ formLen ℰ a * formLen ℰ b := fun a b =>
    (Complex.re_le_norm _).trans (QD.Lib.DirichletForms.norm_form_le_of_posSemidef hℰ a b)
  have hnn : 0 ≤ formLen ℰ u + formLen ℰ v := add_nonneg (formLen_nonneg _ _) (formLen_nonneg _ _)
  refine (sq_le_sq₀ (formLen_nonneg _ _) hnn).1 ?_
  rw [hsq, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [Complex.add_re]
  rw [← hsq u, ← hsq v]
  nlinarith [hcross u v, hcross v u]

/-- A form below the identity is below the Euclidean norm. -/
private lemma formLen_le_norm (h1 : (1 - ℰ).PosSemidef) (f : n → ℂ) : formLen ℰ f ≤ ‖WithLp.toLp 2 f‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [← re_form_one]
  exact re_form_mono (Matrix.le_iff.2 h1) f

/-- A function of a real matrix is real. -/
private lemma map_star_cfc_cplx (S : Matrix n n ℝ) (hS : (1 - cplx S).IsHermitian) (φ : ℝ → ℝ) :
    (cfc φ (1 - cplx S)).map star = cfc φ (1 - cplx S) := by
  let Φ : StarAlgHom ℝ (Matrix n n ℂ) (Matrix n n ℂ) :=
    { (Complex.conjAe.toAlgHom.mapMatrix : AlgHom ℝ (Matrix n n ℂ) (Matrix n n ℂ)) with
      map_star' := fun A => by
        ext i j
        simp [Matrix.star_eq_conjTranspose] }
  have hΦ : ∀ A : Matrix n n ℂ, Φ A = A.map star := fun A => rfl
  have hfix : Φ (1 - cplx S) = 1 - cplx S := by
    rw [hΦ]
    ext i j
    rcases eq_or_ne i j with h | h <;> simp [cplx, h]
  have hsa : IsSelfAdjoint (1 - cplx S) := hS
  have hcont : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ.toAlgHom.toLinearMap
  have h := StarAlgHomClass.map_cfc Φ φ (1 - cplx S)
    ((Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn φ) hcont hsa (by rwa [hfix])
  rwa [hfix, hΦ] at h

omit [DecidableEq n] in
/-- The form of a real matrix is unchanged by conjugating the vector. -/
private lemma formLen_star (hreal : ℰ.map star = ℰ) (f : n → ℂ) : formLen ℰ (star f) = formLen ℰ f := by
  have h : ℰ *ᵥ star f = star (ℰ *ᵥ f) := by
    funext x
    conv_lhs => rw [← hreal]
    simp [Matrix.mulVec, dotProduct]
  have h' : star (star f) ⬝ᵥ star (ℰ *ᵥ f) = star (star f ⬝ᵥ (ℰ *ᵥ f)) := by simp [dotProduct]
  change √(star (star f) ⬝ᵥ (ℰ *ᵥ star f)).re = √(star f ⬝ᵥ (ℰ *ᵥ f)).re
  rw [h, h', RCLike.star_def, Complex.conj_re]

/-- The second bound of (5.55): if `V - 1` is bounded by `a` in the form `ℰ`, then `Vᵗ Y V - Y` is small. -/
private lemma relNorm_congr_sub_le (hℰ : ℰ.PosSemidef) (hreal : ℰ.map star = ℰ) {V : Matrix n n ℂ} {a : ℝ}
    (ha : 0 ≤ a) (hV : ∀ f : n → ℂ, formLen ℰ ((V - 1) *ᵥ f) ≤ a * formLen ℰ f) (Y : Matrix n n ℂ) {k : ℝ}
    (hk : 0 ≤ k) (hY : relNorm ℰ Y ≤ ENNReal.ofReal k) :
    relNorm ℰ (Vᵀ * Y * V - Y) ≤ ENNReal.ofReal (a * (2 + a) * k) := by
  refine relNorm_le_of_norm_form_le (by positivity) fun f w => ?_
  set M := V - 1 with hM
  set f' := star (M *ᵥ star f) with hf'
  have hVM : V = 1 + M := by rw [hM, add_sub_cancel]
  have hsplit : Vᵀ * Y * V - Y = Mᵀ * (Y * V) + Y * M := by
    rw [hVM]
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  have h1 : star f ⬝ᵥ ((Mᵀ * (Y * V)) *ᵥ w) = star f' ⬝ᵥ (Y *ᵥ (V *ᵥ w)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hf', star_star,
      Matrix.mulVec_mulVec]
  have h2 : star f ⬝ᵥ ((Y * M) *ᵥ w) = star f ⬝ᵥ (Y *ᵥ (M *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
  have hf'le : formLen ℰ f' ≤ a * formLen ℰ f := by
    rw [hf', formLen_star hreal]
    exact (hV _).trans_eq (by rw [formLen_star hreal])
  have hVw : formLen ℰ (V *ᵥ w) ≤ (1 + a) * formLen ℰ w := by
    have h : V *ᵥ w = w + M *ᵥ w := by rw [hVM, Matrix.add_mulVec, Matrix.one_mulVec]
    rw [h, add_mul, one_mul]
    exact (formLen_add_le hℰ _ _).trans (add_le_add le_rfl (hV w))
  have hf0 := formLen_nonneg ℰ f
  have hw0 := formLen_nonneg ℰ w
  have hb1 : ‖star f' ⬝ᵥ (Y *ᵥ (V *ᵥ w))‖ ≤ k * (a * formLen ℰ f) * ((1 + a) * formLen ℰ w) :=
    (norm_form_le_of_relNorm_le hk hY _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hf'le hk) hVw (formLen_nonneg _ _) (by positivity))
  have hb2 : ‖star f ⬝ᵥ (Y *ᵥ (M *ᵥ w))‖ ≤ k * formLen ℰ f * (a * formLen ℰ w) :=
    (norm_form_le_of_relNorm_le hk hY _ _).trans (mul_le_mul_of_nonneg_left (hV w) (by positivity))
  rw [hsplit, Matrix.add_mulVec, dotProduct_add, h1, h2]
  refine (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  ring

/-- **Lemma 5.16**. -/
theorem proof : QD.M1Grid.Stmt → QD.M1Walk.Stmt → QD.M1Average.Stmt := by
  intro hgrid _ cstar hcs hcs' c₁ hc₁
  obtain ⟨c₀, Cg, _, hCg, hG⟩ := hgrid cstar hcs hcs' 1 le_rfl
  set C₀ := (Cg + 1) / √c₁ with hC₀
  have hC₀0 : 0 < C₀ := div_pos (by linarith) (Real.sqrt_pos.2 hc₁)
  set B := 2 * C₀ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * (2 + B), by positivity, ?_⟩
  intro Λ hΛ c hc hdeg R hR 𝒬 𝒬' _ _ hQr hQr' hQ1 hQ1' τ Δ vs v _
  dsimp only
  intro hT hT' r ℰ hr hfloor hℰ1
  set S := walkMatrix c Λ with hS
  set T := transformT 𝒬 τ Δ vs v with hTdef
  set T' := transformT 𝒬' τ Δ vs v with hT'def
  set V := T⁻¹ * T' with hVdef
  set δ := matOpNorm (T - 1) + matOpNorm (T' - 1) with hδ
  set θ := max 1 (R / r) * δ with hθ
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hnn hdeg
  have hmat : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun A => (Matrix.cstar_norm_def A).symm
  -- `T` is invertible with `‖T⁻¹‖ ≤ 2`
  have h1T : ‖1 - T‖ ≤ 1 / 2 := by
    rw [norm_sub_rev, ← hmat]
    exact hT
  obtain ⟨hu, hinv⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) h1T (by rw [norm_one]; norm_num)
  rw [one_smul, sub_sub_cancel] at hu hinv
  have hinv2 : ‖T⁻¹‖ ≤ 2 := hinv.trans_eq (by norm_num)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hTV : T * V = T' := by rw [hVdef, Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
  -- the difference of the two transforms
  set D := T' - T with hD
  have hDeq : D = ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (fun x => v x - vs) * (𝒬' - 𝒬)) := by
    rw [hD, hT'def, hTdef, transformT, transformT, Matrix.mul_sub, smul_sub]
    abel
  have hD1 : D *ᵥ (fun _ => 1) = 0 := by
    rw [hDeq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hQ1, hQ1', sub_self,
      Matrix.mulVec_zero, smul_zero]
  have hDr : SiteHasRange R D := fun x y h => by
    rw [hDeq, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.sub_apply, hQr x y h, hQr' x y h, sub_self, mul_zero,
      smul_zero]
  have hDn : matOpNorm D ≤ δ := by
    rw [hmat, hδ, hmat, hmat, hD, ← sub_sub_sub_cancel_right T' T 1, add_comm]
    exact norm_sub_le _ _
  have hδ0 : 0 ≤ δ := by
    rw [hδ, hmat, hmat]
    positivity
  have hθ0 : 0 ≤ θ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hδ0
  -- the first bound
  have hfirst : ∀ f : Λ → ℂ, ‖WithLp.toLp 2 (D *ᵥ f)‖ ≤ C₀ * θ * formLen ℰ f := by
    intro f
    have hform : ∀ w : Λ → ℂ, ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ Cg * R * δ * formLen (1 - cplx S) w := by
      intro w
      rw [EuclideanSpace.norm_eq]
      refine ((hG Λ hΛ c hc hdeg).1 R hR D hD1 hDr w).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDn (by positivity)) (formLen_nonneg _ _)
    have hop : ∀ w : Λ → ℂ, ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ δ * ‖WithLp.toLp 2 w‖ := fun w =>
      (Matrix.l2_opNorm_mulVec D (WithLp.toLp 2 w)).trans
        (mul_le_mul_of_nonneg_right ((hmat D).symm.trans_le hDn) (norm_nonneg _))
    refine (norm_mulVec_le_of_floor hL hr hc₁ (by positivity) hfloor.2.2 hform hop hδ0 f).trans
      (mul_le_mul_of_nonneg_right ?_ (formLen_nonneg _ _))
    rw [hC₀, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h1 : Cg * R * δ / r = Cg * (R / r * δ) := by ring
    rw [h1, add_mul, one_mul, hθ]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0) hCg.le)
      (le_mul_of_one_le_left hδ0 (le_max_left _ _))
  -- the bound for `V - 1` in the form `ℰ`
  have hVsub : V - 1 = T⁻¹ * D := by
    rw [hD, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, hVdef]
  have hsecond : ∀ f : Λ → ℂ, formLen ℰ ((V - 1) *ᵥ f) ≤ B * θ * formLen ℰ f := by
    intro f
    rw [hVsub, ← Matrix.mulVec_mulVec]
    refine (formLen_le_norm hℰ1 _).trans ?_
    refine (Matrix.l2_opNorm_mulVec T⁻¹ (WithLp.toLp 2 (D *ᵥ f))).trans ?_
    refine (mul_le_mul hinv2 (hfirst f) (norm_nonneg _) zero_le_two).trans_eq ?_
    rw [hB]
    ring
  have hfloor0 : (0 : Matrix Λ Λ ℂ) ≤ (c₁ : ℂ) • cfc (fun u : ℝ => min 1 (r ^ 2 * u)) (1 - cplx S) := by
    rw [Complex.coe_smul]
    refine smul_nonneg hc₁.le (cfc_nonneg fun x hx => le_min zero_le_one (mul_nonneg (sq_nonneg r) ?_))
    exact spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
  have hℰ0 : ℰ.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (hfloor0.trans (Matrix.le_iff.2 hfloor.2.2))
  have hreal : ℰ.map star = ℰ := by
    obtain ⟨φ, hφ⟩ := hfloor.2.1
    rw [hφ]
    exact map_star_cfc_cplx S hL.isHermitian φ
  refine ⟨hu, fun X _ => ?_, fun f => ?_, fun Y => ?_⟩
  · rw [comparisonC, comparisonC, ← hTV, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · have h := hfirst f
    rw [EuclideanSpace.norm_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hθ0) (formLen_nonneg _ _))
    nlinarith
  · rcases hθ0.eq_or_lt with h0 | hpos
    · have hV1 : V = 1 := by
        refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
        have hδz : δ = 0 :=
          (mul_eq_zero.1 h0.symm).resolve_left (zero_lt_one.trans_le (le_max_left _ _)).ne'
        have hDz : D = 0 := norm_le_zero_iff.1 (((hmat D).symm.trans_le hDn).trans_eq hδz)
        rw [hVsub, hDz, Matrix.mul_zero, norm_zero]
      rw [hV1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
      refine (relNorm_le_of_norm_form_le le_rfl fun f w => ?_).trans ?_
      · simp
      · rw [ENNReal.ofReal_zero]
        exact zero_le
    · by_cases htop : relNorm ℰ Y = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
        exact le_top
      refine (relNorm_congr_sub_le hℰ0 hreal (mul_nonneg hB0.le hθ0) hsecond Y ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal htop).ge).trans ?_
      conv_rhs => rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
      have h : 2 + B * θ ≤ (2 + B) * (1 + θ) := by nlinarith
      calc B * θ * (2 + B * θ) ≤ B * θ * ((2 + B) * (1 + θ)) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = B * (2 + B) * θ * (1 + θ) := by ring

end QD.M1Average
