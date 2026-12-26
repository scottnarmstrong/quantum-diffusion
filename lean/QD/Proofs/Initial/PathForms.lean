module

public import QD.Proofs.Initial.PathKill
public import QD.Lib.EnergyForm
public import QD.Lib.CellAverage
public import QD.Lib.Walk

/-!
# Proposition 10.3: the singular forms at a real energy (for the continuity argument at `η = 0`)

The form `Φ = L(L + τ)⁻¹` of the distance (`L = 1 - S`) and the reference form `𝒰 = Tᵗ𝒦(𝒦 + τ)⁻¹T` of the relative error
(`𝒦 = T⁻ᵗLT⁻¹`, `T` real and invertible) annihilate the constant vector on both sides, and adding the projection on the
constants makes them positive definite: `y^*K(K + τ)⁻¹y = ‖Kw‖² + τw^*Kw` with `w = (K + τ)⁻¹y`, and the kernel of `L` is
the constants (`QD.Lib.EnergyForm.walk_ker_iff`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QD.Initial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `y^*K(K + τ)⁻¹y` has nonnegative real part, and vanishing real part forces `Ky = 0`. -/
lemma re_form_frac {K : Matrix n n ℂ} (hK : K.PosSemidef) {τ : ℝ} (hτ : 0 < τ) (y : n → ℂ) :
    0 ≤ (star y ⬝ᵥ ((K * (K + (τ : ℂ) • 1)⁻¹) *ᵥ y)).re ∧
      ((star y ⬝ᵥ ((K * (K + (τ : ℂ) • 1)⁻¹) *ᵥ y)).re = 0 → K *ᵥ y = 0) := by
  have hu := (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hK 0 hτ).1
  have hud := (Matrix.isUnit_iff_isUnit_det _).1 hu
  set w := (K + (τ : ℂ) • 1)⁻¹ *ᵥ y with hw
  have hy : y = (K + (τ : ℂ) • 1) *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hud, Matrix.one_mulVec]
  have hH : Kᴴ = K := hK.isHermitian.eq
  have hs : ∀ (A : Matrix n n ℂ) (u v : n → ℂ), star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := fun A u v => by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have e : star y ⬝ᵥ ((K * (K + (τ : ℂ) • 1)⁻¹) *ᵥ y) =
      star (K *ᵥ w) ⬝ᵥ (K *ᵥ w) + (τ : ℂ) * (star w ⬝ᵥ (K *ᵥ w)) := by
    have h1 : (K * (K + (τ : ℂ) • 1)⁻¹) *ᵥ y = K *ᵥ w := by rw [← Matrix.mulVec_mulVec]
    rw [h1]
    conv_lhs => rw [hy]
    rw [hs, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← hH, ← hs, hH]
  have h1 : 0 ≤ (star (K *ᵥ w) ⬝ᵥ (K *ᵥ w)).re := by
    have := dotProduct_star_self_nonneg (K *ᵥ w)
    exact (Complex.nonneg_iff.1 this).1
  have h2 : 0 ≤ (star w ⬝ᵥ (K *ᵥ w)).re := hK.re_dotProduct_nonneg w
  have hre : (star y ⬝ᵥ ((K * (K + (τ : ℂ) • 1)⁻¹) *ᵥ y)).re =
      (star (K *ᵥ w) ⬝ᵥ (K *ᵥ w)).re + τ * (star w ⬝ᵥ (K *ᵥ w)).re := by
    rw [e, Complex.add_re, Complex.re_ofReal_mul]
  refine ⟨by rw [hre]; positivity, fun h0 => ?_⟩
  have hKw : (star (K *ᵥ w) ⬝ᵥ (K *ᵥ w)).re = 0 := by nlinarith
  have hKw0 : K *ᵥ w = 0 := by
    have h3 : star (K *ᵥ w) ⬝ᵥ (K *ᵥ w) = 0 := by
      have := dotProduct_star_self_nonneg (K *ᵥ w)
      exact Complex.ext hKw (Complex.nonneg_iff.1 this).2.symm
    exact dotProduct_star_self_eq_zero.1 h3
  have hyw : y = (τ : ℂ) • w := by
    rw [hy, Matrix.add_mulVec, hKw0, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hyw, Matrix.mulVec_smul, hKw0, smul_zero]

/-- A form whose real part is nonnegative and vanishes only on the kernel of `1 - S` becomes positive definite when the
projection on the constants is added (walk of a box with positive conductances). -/
lemma posDef_add_proj {cstar : ℝ} (hc0 : 0 < cstar) {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsBox Λ) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {Φ : Matrix Λ Λ ℂ}
    (hΦ : ∀ f : Λ → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re ∧
      ((star f ⬝ᵥ (Φ *ᵥ f)).re = 0 → (1 - cplx (walkMatrix c Λ)) *ᵥ f = 0))
    (f : Λ → ℂ) (hf : f ≠ 0) :
    0 < (star f ⬝ᵥ ((Φ + Matrix.vecMulVec (fun _ => (1 : ℂ)) (star fun _ => (1 : ℂ))) *ᵥ f)).re := by
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, re_form_proj]
  obtain ⟨h0, hker⟩ := hΦ f
  by_contra hle
  push Not at hle
  have hz : (star f ⬝ᵥ (Φ *ᵥ f)).re = 0 := by nlinarith [sq_nonneg ‖star (fun _ : Λ => (1 : ℂ)) ⬝ᵥ f‖]
  have hs : ‖star (fun _ : Λ => (1 : ℂ)) ⬝ᵥ f‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖star (fun _ : Λ => (1 : ℂ)) ⬝ᵥ f‖]
  obtain ⟨z, rfl⟩ := (QD.Lib.EnergyForm.walk_ker_iff hc0 hΛ hc hdeg f).1 (hker hz)
  have hs' : star (fun _ : Λ => (1 : ℂ)) ⬝ᵥ (z • fun _ : Λ => (1 : ℂ)) = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs
    exact norm_eq_zero.1 this
  have hne : Nonempty Λ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hf (funext fun x => h.elim x)
  have hcard : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : star (fun _ : Λ => (1 : ℂ)) ⬝ᵥ (z • fun _ : Λ => (1 : ℂ)) = z * Fintype.card Λ := by
    simp [dotProduct, mul_comm]
  rw [e] at hs'
  have : z = 0 := (mul_eq_zero.1 hs').resolve_right hcard
  exact hf (by rw [this, zero_smul])

/-- The form `L(L + τ)⁻¹` of the distance at a real energy (`energyForm S τ 0`). -/
lemma energyForm_zero_eq (S : Matrix n n ℝ) (τ : ℝ) :
    energyForm S τ 0 = (1 - cplx S) * ((1 - cplx S) + (τ : ℂ) • 1)⁻¹ := by
  rw [energyForm, Complex.ofReal_zero, zero_smul, add_zero, zero_add]

/-- The positivity property of the distance form at a real energy. -/
lemma energyForm_zero_pos {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ : ℝ} (hτ : 0 < τ) (f : n → ℂ) :
    0 ≤ (star f ⬝ᵥ (energyForm S τ 0 *ᵥ f)).re ∧
      ((star f ⬝ᵥ (energyForm S τ 0 *ᵥ f)).re = 0 → (1 - cplx S) *ᵥ f = 0) := by
  rw [energyForm_zero_eq]
  exact re_form_frac hL hτ f

/-- The positivity property of the reference form `𝒰 = Tᵗ𝒦(𝒦 + τ)⁻¹T` for a real invertible `T`. -/
lemma refU_pos {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ : ℝ} (hτ : 0 < τ) {T : Matrix n n ℂ}
    (hT : IsUnit T) (hreal : Tᴴ = Tᵀ) (f : n → ℂ) :
    0 ≤ (star f ⬝ᵥ (refU S τ T *ᵥ f)).re ∧
      ((star f ⬝ᵥ (refU S τ T *ᵥ f)).re = 0 → (1 - cplx S) *ᵥ f = 0) := by
  have hTd := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hinvH : (T⁻¹)ᴴ = (T⁻¹)ᵀ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv, hreal]
  set K := refK S T with hK
  have hKe : K = (T⁻¹)ᴴ * (1 - cplx S) * T⁻¹ := by rw [hK, refK, hinvH]
  have hKp : K.PosSemidef := by rw [hKe]; exact hL.conjTranspose_mul_mul_same _
  have hs : ∀ (A : Matrix n n ℂ) (u v : n → ℂ), star u ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := fun A u v => by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have e : star f ⬝ᵥ (refU S τ T *ᵥ f) = star (T *ᵥ f) ⬝ᵥ ((K * (K + (τ : ℂ) • 1)⁻¹) *ᵥ (T *ᵥ f)) := by
    rw [refU, refF, ← hK, ← hreal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hs]
  obtain ⟨h0, h1⟩ := re_form_frac hKp hτ (T *ᵥ f)
  rw [e]
  refine ⟨h0, fun hz => ?_⟩
  have h2 := h1 hz
  have hTT : T⁻¹ *ᵥ (T *ᵥ f) = f := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTd, Matrix.one_mulVec]
  rw [hKe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTT] at h2
  have hu : IsUnit (T⁻¹)ᴴ := by
    rw [Matrix.isUnit_conjTranspose]; exact (Matrix.isUnit_nonsing_inv_iff).2 hT
  exact (Matrix.mulVec_injective_iff_isUnit.2 hu) (by rw [h2, Matrix.mulVec_zero])

/-! ### The constant vector is annihilated on both sides -/

omit [Fintype n] [DecidableEq n] in
lemma star_one_fun : star (fun _ : n => (1 : ℂ)) = fun _ => 1 := by
  funext x; simp

lemma frac_mulVec_of_ker {K : Matrix n n ℂ} {τ : ℝ} (hτ : τ ≠ 0) (hu : IsUnit (K + (τ : ℂ) • 1)) {y : n → ℂ}
    (hy : K *ᵥ y = 0) : (K * (K + (τ : ℂ) • 1)⁻¹) *ᵥ y = 0 := by
  have hud := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have h1 : (K + (τ : ℂ) • 1) *ᵥ y = (τ : ℂ) • y := by
    rw [Matrix.add_mulVec, hy, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : (K + (τ : ℂ) • 1)⁻¹ *ᵥ y = ((τ : ℂ)⁻¹) • y := by
    have h3 : (K + (τ : ℂ) • 1)⁻¹ *ᵥ ((τ : ℂ) • y) = y := by
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hud, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at h3
    calc (K + (τ : ℂ) • 1)⁻¹ *ᵥ y = ((τ : ℂ)⁻¹) • ((τ : ℂ) • ((K + (τ : ℂ) • 1)⁻¹ *ᵥ y)) := by
          rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hτ), one_smul]
      _ = ((τ : ℂ)⁻¹) • y := by rw [h3]
  rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, hy, smul_zero]

lemma vecMul_frac_of_ker {K : Matrix n n ℂ} {τ : ℝ} {y : n → ℂ} (hy : y ᵥ* K = 0) :
    y ᵥ* (K * (K + (τ : ℂ) • 1)⁻¹) = 0 := by
  rw [← Matrix.vecMul_vecMul, hy, Matrix.zero_vecMul]

variable {S : Matrix n n ℝ}

lemma lap_mulVec_one (hone : cplx S *ᵥ (fun _ => 1) = fun _ => 1) : (1 - cplx S) *ᵥ (fun _ => (1 : ℂ)) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hone, sub_self]

lemma one_vecMul_lap (hsymm : (cplx S)ᵀ = cplx S) (hone : cplx S *ᵥ (fun _ => 1) = fun _ => 1) :
    (fun _ => (1 : ℂ)) ᵥ* (1 - cplx S) = 0 := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_one, hsymm, lap_mulVec_one hone]

/-- The distance form at a real energy annihilates the constants on both sides. -/
lemma energyForm_zero_kill (hsymm : (cplx S)ᵀ = cplx S) (hone : cplx S *ᵥ (fun _ => 1) = fun _ => 1)
    (hL : (1 - cplx S).PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    energyForm S τ 0 *ᵥ (fun _ => 1) = 0 ∧ (fun _ => (1 : ℂ)) ᵥ* energyForm S τ 0 = 0 := by
  rw [energyForm_zero_eq]
  exact ⟨frac_mulVec_of_ker hτ.ne' (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 hτ).1 (lap_mulVec_one hone),
    vecMul_frac_of_ker (one_vecMul_lap hsymm hone)⟩

/-- The reference form annihilates the constants on both sides (`T` real and invertible). -/
lemma refU_kill (hsymm : (cplx S)ᵀ = cplx S) (hone : cplx S *ᵥ (fun _ => 1) = fun _ => 1)
    (hL : (1 - cplx S).PosSemidef) {τ : ℝ} (hτ : 0 < τ) {T : Matrix n n ℂ} (hT : IsUnit T) (hreal : Tᴴ = Tᵀ) :
    refU S τ T *ᵥ (fun _ => 1) = 0 ∧ (fun _ => (1 : ℂ)) ᵥ* refU S τ T = 0 := by
  have hTd := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hinvH : (T⁻¹)ᴴ = (T⁻¹)ᵀ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv, hreal]
  set K := refK S T with hK
  have hKe : K = (T⁻¹)ᴴ * (1 - cplx S) * T⁻¹ := by rw [hK, refK, hinvH]
  have hKp : K.PosSemidef := by rw [hKe]; exact hL.conjTranspose_mul_mul_same _
  have hu := (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hKp 0 hτ).1
  have hTT : T⁻¹ *ᵥ (T *ᵥ (fun _ => (1 : ℂ))) = fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTd, Matrix.one_mulVec]
  have h1 : K *ᵥ (T *ᵥ (fun _ => (1 : ℂ))) = 0 := by
    rw [hK, refK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTT, lap_mulVec_one hone, Matrix.mulVec_zero]
  have h2 : (T *ᵥ (fun _ => (1 : ℂ))) ᵥ* K = 0 := by
    have h3 : (T *ᵥ (fun _ => (1 : ℂ))) ᵥ* (T⁻¹)ᵀ = fun _ => 1 := by rw [Matrix.vecMul_transpose, hTT]
    rw [hK, refK, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h3, one_vecMul_lap hsymm hone, Matrix.zero_vecMul]
  constructor
  · rw [refU, refF, ← hK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, frac_mulVec_of_ker hτ.ne' hu h1,
      Matrix.mulVec_zero]
  · rw [refU, refF, ← hK, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
      vecMul_frac_of_ker h2, Matrix.zero_vecMul]

omit [DecidableEq n] in
/-- The comparison matrix `TᵗFT` annihilates the constants on both sides when `T𝟙 ∝ v` and `Fv = Fᵗv = 0`. -/
lemma comparisonC_kill {T F : Matrix n n ℂ} {v : n → ℂ} {c : ℂ} (hT1 : T *ᵥ (fun _ => 1) = c • v)
    (hF1 : F *ᵥ v = 0) (hF2 : Fᵀ *ᵥ v = 0) :
    comparisonC T F *ᵥ (fun _ => 1) = 0 ∧ (fun _ => (1 : ℂ)) ᵥ* comparisonC T F = 0 := by
  have e1 : comparisonC T F *ᵥ (fun _ => 1) = Tᵀ *ᵥ (F *ᵥ (T *ᵥ fun _ => 1)) := by
    rw [comparisonC, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have e2 : (fun _ => (1 : ℂ)) ᵥ* comparisonC T F = (((fun _ => 1) ᵥ* Tᵀ) ᵥ* F) ᵥ* T := by
    rw [comparisonC, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  constructor
  · rw [e1, hT1, Matrix.mulVec_smul, hF1, smul_zero, Matrix.mulVec_zero]
  · have hvF : v ᵥ* F = 0 := (Matrix.mulVec_transpose F v).symm.trans hF2
    rw [e2, Matrix.vecMul_transpose T, hT1, Matrix.smul_vecMul, hvF, smul_zero, Matrix.zero_vecMul]

/-- `C_τ = 𝒮ᵗ(1 - τXS)T` annihilates the constants on both sides under the two Ward identities at `Δ = 0`. -/
lemma centredC_kill (hsymm : (cplx S)ᵀ = cplx S) (hone : cplx S *ᵥ (fun _ => 1) = fun _ => 1) {τ : ℝ}
    {X T : Matrix n n ℂ} {v : n → ℂ} {c : ℂ} (hT1 : T *ᵥ (fun _ => 1) = c • v)
    (hW1 : X *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v) (hW2 : Xᵀ *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v) :
    centredC S τ X T *ᵥ (fun _ => 1) = 0 ∧ (fun _ => (1 : ℂ)) ᵥ* centredC S τ X T = 0 := by
  have hA : (1 - (τ : ℂ) • (X * cplx S)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, hW1,
      sub_self]
  have hS1 : transformS S T *ᵥ (fun _ => 1) = c • (cplx S *ᵥ v) := by
    rw [transformS, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hT1,
      Matrix.one_mulVec, Matrix.mulVec_sub, hone, Matrix.mulVec_smul]
    abel
  have hB : (cplx S *ᵥ v) ᵥ* (1 - (τ : ℂ) • (X * cplx S)) = 0 := by
    have h1 : (τ : ℂ) • ((cplx S *ᵥ v) ᵥ* X) = v := by
      rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_smul, hW2]
    have h2 : (cplx S *ᵥ v) ᵥ* ((τ : ℂ) • (X * cplx S)) = cplx S *ᵥ v := by
      rw [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, ← Matrix.smul_vecMul, h1, ← Matrix.mulVec_transpose, hsymm]
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, h2, sub_self]
  constructor
  · have e1 : centredC S τ X T *ᵥ (fun _ => 1) =
        (transformS S T)ᵀ *ᵥ ((1 - (τ : ℂ) • (X * cplx S)) *ᵥ (T *ᵥ fun _ => 1)) := by
      rw [centredC, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e1, hT1, Matrix.mulVec_smul, hA, smul_zero, Matrix.mulVec_zero]
  · have e2 : (fun _ => (1 : ℂ)) ᵥ* centredC S τ X T =
        (((fun _ => 1) ᵥ* (transformS S T)ᵀ) ᵥ* (1 - (τ : ℂ) • (X * cplx S))) ᵥ* T := by
      rw [centredC, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [e2, Matrix.vecMul_transpose (transformS S T), hS1, Matrix.smul_vecMul, hB, smul_zero, Matrix.zero_vecMul]

/-- The reference `1 - τKS` annihilates the constants on both sides when `K𝟙 = 𝟙ᵗK = τ⁻¹𝟙`. -/
lemma centredC_ref_kill (hsymm : (cplx S)ᵀ = cplx S) (hone : cplx S *ᵥ (fun _ => 1) = fun _ => 1) {τ : ℝ}
    (hτ : τ ≠ 0) {K : Matrix n n ℂ} (hK1 : K *ᵥ (fun _ => 1) = ((τ : ℂ)⁻¹) • fun _ => 1)
    (hK2 : (fun _ => 1) ᵥ* K = ((τ : ℂ)⁻¹) • fun _ => 1) :
    centredC S τ K 1 *ᵥ (fun _ => 1) = 0 ∧ (fun _ => (1 : ℂ)) ᵥ* centredC S τ K 1 = 0 := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  have hS : transformS S 1 = 1 := by rw [transformS, sub_self, Matrix.mul_zero, add_zero]
  rw [centredC, hS, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  constructor
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hone, hK1, smul_smul,
      mul_inv_cancel₀ hτ', one_smul, sub_self]
  · rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hK2, Matrix.smul_vecMul,
      ← Matrix.mulVec_transpose, hsymm, hone, smul_smul, mul_inv_cancel₀ hτ', one_smul, sub_self]

end QD.Initial
