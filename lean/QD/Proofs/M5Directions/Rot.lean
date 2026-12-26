module

public import QD.Proofs.M5Directions.Gauss
public import QD.Proofs.M5Directions.Setup
public import QD.Lib.GaussMatrix

/-!
# Invariance of the block law under separate unitary changes of basis at the sites

§9: "The law is invariant under separate unitary changes of basis at the sites". For block-constant
standard deviations the law of `H'` is invariant under `H' ↦ Vᴴ H' V` with `V` block diagonal and unitary: both are linear
images of the noise with the same quadratic form `T ↦ ¼ ∑_{ab} sd_{ab}² |(T + Tᴴ)_{ab}|²`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace QD.M5Directions

open QD.Lib.GaussMatrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The block-diagonal matrix with the blocks `U x` at the sites. -/
def blockDiag (U : σ → Matrix (Fin M) (Fin M) ℂ) : Matrix (σ × Fin M) (σ × Fin M) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then U a.1 a.2 b.2 else 0

omit [Fintype σ] in
lemma blockDiag_conjTranspose (U : σ → Matrix (Fin M) (Fin M) ℂ) :
    (blockDiag U)ᴴ = blockDiag fun x => (U x)ᴴ := by
  ext ⟨x, o⟩ ⟨y, o'⟩
  simp only [blockDiag, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

lemma blockDiag_mul (U V : σ → Matrix (Fin M) (Fin M) ℂ) :
    blockDiag U * blockDiag V = blockDiag fun x => U x * V x := by
  ext ⟨x, o⟩ ⟨y, o'⟩
  simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite,
    mul_zero]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

omit [Fintype σ] in
lemma blockDiag_one : blockDiag (fun _ : σ => (1 : Matrix (Fin M) (Fin M) ℂ)) = 1 := by
  ext ⟨x, o⟩ ⟨y, o'⟩
  simp only [blockDiag, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : x = y <;> simp [h]

/-- An entry of `V S Vᴴ` is an entry of `U_x S_{xy} U_yᴴ`. -/
lemma blockDiag_conj_apply (U : σ → Matrix (Fin M) (Fin M) ℂ) (S : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ)
    (o o' : Fin M) :
    (blockDiag U * S * (blockDiag U)ᴴ) (x, o) (y, o') = (U x * block S x y * (U y)ᴴ) o o' := by
  rw [blockDiag_conjTranspose]
  simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite,
    mul_zero, block, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- `∑ |X_{ij}|² = Re tr(Xᴴ X)`. -/
lemma sum_norm_sq_eq_re_trace {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    ∑ i, ∑ j, ‖X i j‖ ^ 2 = ((Xᴴ * X).trace).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

lemma sum_norm_sq_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] {A C : Matrix n n ℂ} (hA : Aᴴ * A = 1)
    (hC : Cᴴ * C = 1) (B : Matrix n n ℂ) :
    ∑ i, ∑ j, ‖(A * B * Cᴴ) i j‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_trace, sum_norm_sq_eq_re_trace]
  congr 1
  have : (A * B * Cᴴ)ᴴ * (A * B * Cᴴ) = C * (Bᴴ * B) * Cᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul]
  rw [this, Matrix.trace_mul_cycle, hC, Matrix.one_mul]

/-- The weighted Hilbert–Schmidt sum with site weights is invariant under block-diagonal unitary conjugation. -/
lemma weighted_sum_conj (w : σ → σ → ℝ) (U : σ → Matrix (Fin M) (Fin M) ℂ) (hU : ∀ x, (U x)ᴴ * U x = 1)
    (S : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    ∑ a, ∑ b, w a.1 b.1 * ‖(blockDiag U * S * (blockDiag U)ᴴ) a b‖ ^ 2 = ∑ a, ∑ b, w a.1 b.1 * ‖S a b‖ ^ 2 := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← Finset.mul_sum, blockDiag_conj_apply]
  congr 1
  exact sum_norm_sq_unitary_conj (hU x) (hU y) (block S x y)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma gauss_add (sd : ι → ι → ℝ) (g h : ι × ι → ℝ) :
    gaussMatOfNoise sd (g + h) = gaussMatOfNoise sd g + gaussMatOfNoise sd h := by
  ext a b
  simp only [gaussMatOfNoise, Pi.add_apply, Matrix.add_apply]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma gauss_smul (sd : ι → ι → ℝ) (r : ℝ) (g : ι × ι → ℝ) :
    gaussMatOfNoise sd (r • g) = r • gaussMatOfNoise sd g := by
  ext a b
  simp only [gaussMatOfNoise, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- The entries of `Vᴴ H(g) V`, as a real-linear function of the noise. -/
noncomputable def conjLin (sd : ι → ι → ℝ) (V : Matrix ι ι ℂ) : (ι × ι → ℝ) →ₗ[ℝ] (ι × ι → ℂ) where
  toFun g p := (Vᴴ * gaussMatOfNoise sd g * V) p.1 p.2
  map_add' g h := by
    funext p
    simp only [gauss_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' r g := by
    funext p
    simp only [gauss_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply, Pi.smul_apply]

omit [DecidableEq ι] in
/-- `Re ∑ conj(w_{ab}) H(g)_{ab} = ∑_{(a,b)} g_{ab} c_{ab}` with `c_{ab} = (sd_{ab}/2)(Re S_{ab} + Im S_{ab})`, `S = W + Wᴴ`. -/
lemma re_pair_gauss (sd : ι → ι → ℝ) (hsd : ∀ a b, sd a b = sd b a) (w : ι × ι → ℂ) (g : ι × ι → ℝ) :
    (star w ⬝ᵥ fun p => gaussMatOfNoise sd g p.1 p.2).re =
      ∑ p : ι × ι, g p * (sd p.1 p.2 / 2 * ((w p + star (w (p.2, p.1))).re + (w p + star (w (p.2, p.1))).im)) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, gaussMatOfNoise]
  have e : ∀ p : ι × ι, (star (w p) * (((sd p.1 p.2 / 2 : ℝ) : ℂ) * (((g (p.1, p.2) + g (p.2, p.1) : ℝ) : ℂ) +
      Complex.I * ((g (p.1, p.2) - g (p.2, p.1) : ℝ) : ℂ)))).re =
      g p * (sd p.1 p.2 / 2 * ((w p).re + (w p).im)) + g (p.2, p.1) * (sd p.1 p.2 / 2 * ((w p).re - (w p).im)) := by
    intro p
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Prod.mk.eta]
    ring
  have h2 : ∑ p : ι × ι, g (p.2, p.1) * (sd p.1 p.2 / 2 * ((w p).re - (w p).im)) =
      ∑ p : ι × ι, g p * (sd p.2 p.1 / 2 * ((w (p.2, p.1)).re - (w (p.2, p.1)).im)) :=
    Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun _ => rfl
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hsd p.2 p.1, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The quadratic form of the noise image: `∑_k (Re ⟨w, H(e_k)⟩)² = ¼ ∑ sd² |(W + Wᴴ)_{ab}|²`. -/
lemma sum_sq_pair_gauss (sd : ι → ι → ℝ) (hsd : ∀ a b, sd a b = sd b a) (w : ι × ι → ℂ) :
    ∑ k : ι × ι, (star w ⬝ᵥ fun p => gaussMatOfNoise sd (fun j => if k = j then 1 else 0) p.1 p.2).re ^ 2 =
      ∑ p : ι × ι, sd p.1 p.2 ^ 2 / 4 * ‖w p + star (w (p.2, p.1))‖ ^ 2 := by
  simp only [re_pair_gauss sd hsd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  set R : ι × ι → ℝ := fun p => (w p + star (w (p.2, p.1))).re with hR
  set J : ι × ι → ℝ := fun p => (w p + star (w (p.2, p.1))).im with hJ
  have hcross : ∑ p : ι × ι, sd p.1 p.2 ^ 2 * (R p * J p) = 0 := by
    have h : ∑ p : ι × ι, sd p.1 p.2 ^ 2 * (R p * J p) = ∑ p : ι × ι, sd p.2 p.1 ^ 2 * (R (p.2, p.1) * J (p.2, p.1)) :=
      Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun _ => rfl
    have h' : ∑ p : ι × ι, sd p.2 p.1 ^ 2 * (R (p.2, p.1) * J (p.2, p.1)) =
        -∑ p : ι × ι, sd p.1 p.2 ^ 2 * (R p * J p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hR, hJ, hsd p.2 p.1, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Prod.mk.eta]
      ring
    linarith
  have hn : ∀ p, ‖w p + star (w (p.2, p.1))‖ ^ 2 = R p ^ 2 + J p ^ 2 := fun p => by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [hR, hJ]; ring
  simp only [hn]
  have : ∀ p : ι × ι, (sd p.1 p.2 / 2 * (R p + J p)) ^ 2 =
      sd p.1 p.2 ^ 2 / 4 * (R p ^ 2 + J p ^ 2) + sd p.1 p.2 ^ 2 * (R p * J p) / 2 := fun p => by ring
  rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_add_distrib, ← Finset.sum_div, hcross, zero_div, add_zero]

/-- The entries of `H(g)`, as a real-linear function of the noise. -/
noncomputable def gaussLin (sd : ι → ι → ℝ) : (ι × ι → ℝ) →ₗ[ℝ] (ι × ι → ℂ) where
  toFun g p := gaussMatOfNoise sd g p.1 p.2
  map_add' g h := by
    funext p
    simp only [gauss_add, Matrix.add_apply, Pi.add_apply]
  map_smul' r g := by
    funext p
    simp only [gauss_smul, Matrix.smul_apply, RingHom.id_apply, Pi.smul_apply]

/-- The matrix with given real coordinates of its entries. -/
noncomputable def unflat (t : EuclideanSpace ℝ ((ι × ι) × Bool)) : Matrix ι ι ℂ :=
  Matrix.of fun a b => (t ((a, b), false) : ℂ) + (t ((a, b), true) : ℂ) * Complex.I

omit [DecidableEq ι] in
lemma unflat_reIm (H : Matrix ι ι ℂ) : unflat (reIm (ι × ι) fun p => H p.1 p.2) = H := by
  ext a b
  simp only [unflat, reIm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  exact Complex.re_add_im _

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_unflat : Continuous (unflat (ι := ι)) := by
  unfold unflat
  fun_prop

omit [DecidableEq ι] in
/-- `∑_p conj(X_p) Y_p = tr(Xᴴ Y)`. -/
lemma dot_flat (X Y : Matrix ι ι ℂ) :
    (star (fun p : ι × ι => X p.1 p.2) ⬝ᵥ fun p => Y p.1 p.2) = (Xᴴ * Y).trace := by
  simp only [dotProduct, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- The pairing with `Vᴴ G V` is the pairing of `V W Vᴴ` with `G`. -/
lemma dot_conj (V G W : Matrix ι ι ℂ) :
    (star (fun p : ι × ι => W p.1 p.2) ⬝ᵥ fun p => (Vᴴ * G * V) p.1 p.2) =
      star (fun p : ι × ι => (V * W * Vᴴ) p.1 p.2) ⬝ᵥ fun p => G p.1 p.2 := by
  rw [dot_flat, dot_flat]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc]

/-- **Invariance of the block law** under `H' ↦ Vᴴ H' V` for `V` block diagonal and unitary (§9). -/
theorem map_conj_gaussMatLaw (s : σ → σ → ℝ) (hs : ∀ x y, s x y = s y x) (U : σ → Matrix (Fin M) (Fin M) ℂ)
    (hU : ∀ x, (U x)ᴴ * U x = 1) :
    (gaussMatLaw fun a b : σ × Fin M => s a.1 b.1).map (fun H => (blockDiag U)ᴴ * H * blockDiag U) =
      gaussMatLaw fun a b : σ × Fin M => s a.1 b.1 := by
  set sd : σ × Fin M → σ × Fin M → ℝ := fun a b => s a.1 b.1 with hsd
  have hsds : ∀ a b, sd a b = sd b a := fun a b => hs _ _
  set V := blockDiag U with hV
  set F₁ := (reIm ((σ × Fin M) × (σ × Fin M))).comp (conjLin sd V) with hF₁
  set F₂ := (reIm ((σ × Fin M) × (σ × Fin M))).comp (gaussLin sd) with hF₂
  have hF₁c : Continuous F₁ := LinearMap.continuous_of_finiteDimensional _
  have hF₂c : Continuous F₂ := LinearMap.continuous_of_finiteDimensional _
  have key : (noiseLaw _).map F₁ = (noiseLaw _).map F₂ := by
    have e : ∀ F : ((σ × Fin M) × (σ × Fin M) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (((σ × Fin M) × (σ × Fin M)) × Bool),
        (F : _ → _) = fun g => ∑ k, g k • F fun j => if k = j then 1 else 0 :=
      fun F => funext fun g => LinearMap.pi_apply_eq_sum_univ F g
    rw [e F₁, e F₂]
    refine noise_map_eq _ _ fun t => ?_
    obtain ⟨w, rfl⟩ := reIm_surjective t
    simp only [hF₁, hF₂, LinearMap.comp_apply, inner_reIm]
    set W : Matrix (σ × Fin M) (σ × Fin M) ℂ := Matrix.of fun a b => w (a, b) with hW
    have hw : w = fun p => W p.1 p.2 := rfl
    have h1 : ∀ k, (star w ⬝ᵥ conjLin sd V fun j => if k = j then 1 else 0) =
        star (fun p : (σ × Fin M) × (σ × Fin M) => (V * W * Vᴴ) p.1 p.2) ⬝ᵥ
          gaussLin sd fun j => if k = j then 1 else 0 := fun k => by
      rw [hw]
      exact dot_conj V _ W
    simp only [h1]
    simp only [gaussLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_sq_pair_gauss sd hsds, sum_sq_pair_gauss sd hsds]
    set S := W + Wᴴ with hS
    have hS1 : ∀ p : (σ × Fin M) × (σ × Fin M), W p.1 p.2 + star (W p.2 p.1) = S p.1 p.2 := fun p => by
      simp [hS, Matrix.add_apply, Matrix.conjTranspose_apply]
    have hS2 : ∀ p : (σ × Fin M) × (σ × Fin M),
        (V * W * Vᴴ) p.1 p.2 + star ((V * W * Vᴴ) p.2 p.1) = (V * S * Vᴴ) p.1 p.2 := fun p => by
      have : V * S * Vᴴ = V * W * Vᴴ + (V * W * Vᴴ)ᴴ := by
        simp only [hS, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [this, Matrix.add_apply, Matrix.conjTranspose_apply]
    simp only [hw, hS1, hS2]
    calc _ = ∑ a, ∑ b, sd a b ^ 2 / 4 * ‖(V * S * Vᴴ) a b‖ ^ 2 :=
          Fintype.sum_prod_type' (f := fun a b => sd a b ^ 2 / 4 * ‖(V * S * Vᴴ) a b‖ ^ 2)
      _ = ∑ a, ∑ b, sd a b ^ 2 / 4 * ‖S a b‖ ^ 2 := weighted_sum_conj (fun x y => s x y ^ 2 / 4) U hU S
      _ = _ := (Fintype.sum_prod_type' (f := fun a b => sd a b ^ 2 / 4 * ‖S a b‖ ^ 2)).symm
  have hconj : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => Vᴴ * H * V := by fun_prop
  have hg := continuous_gauss sd
  have hc1 : (fun H => Vᴴ * H * V) ∘ gaussMatOfNoise sd = unflat ∘ F₁ := funext fun g => by
    simp only [Function.comp_apply, hF₁, LinearMap.comp_apply, conjLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [unflat_reIm]
  have hc2 : gaussMatOfNoise sd = unflat ∘ F₂ := funext fun g => by
    simp only [Function.comp_apply, hF₂, LinearMap.comp_apply, gaussLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [unflat_reIm]
  change ((noiseLaw _).map (gaussMatOfNoise sd)).map _ = (noiseLaw _).map (gaussMatOfNoise sd)
  rw [Measure.map_map hconj.measurable hg.measurable, hc1,
    ← Measure.map_map continuous_unflat.measurable hF₁c.measurable, key,
    Measure.map_map continuous_unflat.measurable hF₂c.measurable, ← hc2]

end QD.M5Directions
