module

public import QD.Proofs.M5Directions.Eig
public import QD.Proofs.M5Directions.Decouple
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Linear algebra of a tested direction

proof of Proposition 9.2. The squared distance from `y` to the span of `v`; Bessel's inequality for orthonormal vectors
orthogonal to `v`; and, from a count `λ_q((Im 𝒴°)_{𝓐𝓐}) ≥ t`, `q - 1` orthonormal directions orthogonal to a given vector, inside
the image of `𝒴°` on `𝓐`, on which the covariance `(Im 𝒴°)^{1/2} P_𝓐 (Im 𝒴°)^{1/2}` of the paper is at least `t` (here written
through `𝒴°^* P_𝓐 𝒴°`, since `Im 𝒴° = Im z 𝒴°^* 𝒴°`).
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace QD.M5Directions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖y‖²`. -/
noncomputable def nsq (y : ι → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2

/-- The squared distance from `y` to the span of `v`. -/
noncomputable def distSq (y v : ι → ℂ) : ℝ := nsq y - ‖star v ⬝ᵥ y‖ ^ 2 / nsq v

omit [DecidableEq ι] in
lemma nsq_eq_re (y : ι → ℂ) : nsq y = (star y ⬝ᵥ y).re := by
  rw [QD.Lib.MatrixBasics.star_dotProduct_self, Complex.ofReal_re, nsq]

omit [DecidableEq ι] in
lemma nsq_nonneg (y : ι → ℂ) : 0 ≤ nsq y := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma nsq_eq_zero {y : ι → ℂ} (h : nsq y = 0) : y = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖y j‖).1 h i (Finset.mem_univ _)
  simpa using this

omit [DecidableEq ι] in
lemma nsq_toLp (y : ι → ℂ) : ‖WithLp.toLp 2 y‖ ^ 2 = nsq y := by
  rw [EuclideanSpace.norm_sq_eq, nsq]

omit [DecidableEq ι] in
/-- Pythagoras along `v`. -/
lemma nsq_add_smul_of_orth {e v : ι → ℂ} (h : star v ⬝ᵥ e = 0) (μ : ℂ) :
    nsq (e + μ • v) = nsq e + ‖μ‖ ^ 2 * nsq v := by
  have h' : star e ⬝ᵥ v = 0 := by
    have : star e ⬝ᵥ v = star (star v ⬝ᵥ e) := by
      simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, h, star_zero]
  rw [nsq_eq_re, nsq_eq_re, nsq_eq_re, star_add, add_dotProduct, dotProduct_add, dotProduct_add, star_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h, h']
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, Complex.add_re]
  rw [← mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) μ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

omit [DecidableEq ι] in
lemma exists_nsq_sub_eq_distSq (y v : ι → ℂ) :
    ∃ α : ℂ, star v ⬝ᵥ (y - α • v) = 0 ∧ nsq (y - α • v) = distSq y v := by
  by_cases hv : nsq v = 0
  · have hv0 := nsq_eq_zero hv
    refine ⟨0, by simp [hv0], by simp [distSq, hv]⟩
  set p := star v ⬝ᵥ y with hp
  set α : ℂ := p / (nsq v : ℂ) with hα
  have hN : star v ⬝ᵥ v = (nsq v : ℂ) := by rw [QD.Lib.MatrixBasics.star_dotProduct_self]; rfl
  have horth : star v ⬝ᵥ (y - α • v) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hN, smul_eq_mul, hα, div_mul_cancel₀ _ (by exact_mod_cast hv), ← hp, sub_self]
  refine ⟨α, horth, ?_⟩
  have h := nsq_add_smul_of_orth horth α
  rw [sub_add_cancel] at h
  rw [distSq, h, ← hp, hα, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg v)]
  field_simp
  ring

omit [DecidableEq ι] in
/-- The distance to the span is the least distance to the points of the line. -/
lemma distSq_le (y v : ι → ℂ) (μ : ℂ) : distSq y v ≤ nsq (y + μ • v) := by
  obtain ⟨α, horth, heq⟩ := exists_nsq_sub_eq_distSq y v
  have h := nsq_add_smul_of_orth horth (α + μ)
  rw [show y - α • v + (α + μ) • v = y + μ • v by rw [add_smul]; abel] at h
  rw [h, heq]
  have := nsq_nonneg v
  nlinarith [sq_nonneg ‖α + μ‖]

omit [DecidableEq ι] in
lemma nsq_smul (α : ℂ) (y : ι → ℂ) : nsq (α • y) = ‖α‖ ^ 2 * nsq y := by
  simp only [nsq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

omit [DecidableEq ι] in
lemma nsq_mulVec_of_isometry {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix ι m ℂ} (hV : Vᴴ * V = 1) (w : m → ℂ) :
    nsq (V *ᵥ w) = nsq w := by
  rw [nsq_eq_re, nsq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV,
    Matrix.one_mulVec]

omit [DecidableEq ι] in
/-- Bessel's inequality for orthonormal vectors orthogonal to `v`: the squared coefficients of `y` are at most its squared
distance to the span of `v`. -/
lemma sum_inner_sq_le_distSq {d : ℕ} {b : Fin d → EuclideanSpace ℂ ι} (hb : Orthonormal ℂ b) {v : ι → ℂ}
    (hbv : ∀ j, ⟪b j, WithLp.toLp 2 v⟫_ℂ = 0) (y : ι → ℂ) :
    ∑ j, ‖⟪b j, WithLp.toLp 2 y⟫_ℂ‖ ^ 2 ≤ distSq y v := by
  obtain ⟨α, -, heq⟩ := exists_nsq_sub_eq_distSq y v
  have h : ∀ j, ⟪b j, WithLp.toLp 2 y⟫_ℂ = ⟪b j, WithLp.toLp 2 (y - α • v)⟫_ℂ := fun j => by
    rw [WithLp.toLp_sub, WithLp.toLp_smul, inner_sub_right, inner_smul_right, hbv j, mul_zero, sub_zero]
  simp_rw [h]
  rw [← heq, ← nsq_toLp]
  exact Orthonormal.sum_inner_products_le _ hb

open QD.Lib.ImaginaryTools in
/-- From `λ_q((Im 𝒴°)_{𝓐𝓐}) ≥ t`: `q - 1` orthonormal vectors orthogonal to `v`, in the image of `𝒴°` on `𝓐`, on whose span
the form `‖(𝒴°^* ·)|_𝓐‖²` is at least `t / Im z` (proof of Proposition 9.2, with `Im 𝒴° = Im z 𝒴°^*𝒴°`). -/
lemma exists_orth_frame {G : Matrix ι ι ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀) (hIm : matImPart G = (s₀ : ℂ) • (Gᴴ * G))
    {A : Finset ι} {t : ℝ} (ht : 0 < t) {q : ℕ} (hq : q ≤ eigCountAtLeast (compress (matImPart G) A) t)
    (v : ι → ℂ) :
    ∃ d : ℕ, q ≤ d + 1 ∧ ∃ b : Fin d → EuclideanSpace ℂ ι, Orthonormal ℂ b ∧ (∀ j, ⟪b j, WithLp.toLp 2 v⟫_ℂ = 0) ∧
      ∀ x : Fin d → ℂ, t / s₀ * ∑ j, ‖x j‖ ^ 2 ≤
        ∑ a ∈ A, ‖(Gᴴ *ᵥ WithLp.ofLp (∑ j, x j • b j)) a‖ ^ 2 := by
  classical
  have hC : (compress (matImPart G) A).IsHermitian := (isHermitian_matImPart G).submatrix _
  obtain ⟨V, hV, lam, hlam, hCV⟩ := exists_frame_of_count hC hq
  set J := incl A with hJ
  set Z : Matrix ι (Fin q) ℂ := G * J * V with hZ
  have hlam0 : ∀ i, 0 < lam i := fun i => ht.trans_le (hlam i)
  -- `Jᴴ Gᴴ Z = s₀⁻¹ V diag(λ)`
  have hGZ : Jᴴ * Gᴴ * Z = (s₀⁻¹ : ℂ) • (V * Matrix.diagonal fun i => (lam i : ℂ)) := by
    have h1 : Gᴴ * G = (s₀⁻¹ : ℂ) • matImPart G := by
      rw [hIm, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hs₀.ne'), one_smul]
    rw [← hCV, compress_eq, hZ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gᴴ G, h1]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rfl
  have hZZ : Zᴴ * Z = (s₀⁻¹ : ℂ) • Matrix.diagonal fun i => (lam i : ℂ) := by
    have : Zᴴ * Z = Vᴴ * (Jᴴ * Gᴴ * Z) := by
      rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [this, hGZ, Matrix.mul_smul, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  -- the two quadratic quantities in terms of `c`
  have hnZ : ∀ c, nsq (Z *ᵥ c) = s₀⁻¹ * ∑ i, lam i * ‖c i‖ ^ 2 := by
    intro c
    rw [nsq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hZZ, Matrix.smul_mulVec,
      dotProduct_smul]
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, smul_eq_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (s₀⁻¹ : ℂ) * (star (c i) * ((lam i : ℂ) * c i)) = ((s₀⁻¹ * (lam i * ‖c i‖ ^ 2) : ℝ) : ℂ) by
      rw [Complex.star_def, mul_left_comm (starRingEnd ℂ (c i)), mul_comm (starRingEnd ℂ (c i)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring, Complex.ofReal_re]
  have hsubA : ∀ y : ι → ℂ, ∑ a ∈ A, ‖y a‖ ^ 2 = nsq (Jᴴ *ᵥ y) := by
    intro y
    rw [nsq, ← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    simp [hJ, incl, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hnG : ∀ c, ∑ a ∈ A, ‖(Gᴴ *ᵥ (Z *ᵥ c)) a‖ ^ 2 = s₀⁻¹ ^ 2 * ∑ i, lam i ^ 2 * ‖c i‖ ^ 2 := by
    intro c
    rw [hsubA, show Jᴴ *ᵥ (Gᴴ *ᵥ (Z *ᵥ c)) = (Jᴴ * Gᴴ * Z) *ᵥ c by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc], hGZ, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
    rw [nsq_smul, nsq_mulVec_of_isometry hV, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀,
      inv_pow, nsq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  -- the frame map is injective
  set Zl := Matrix.toEuclideanLin Z with hZl
  have hZl_apply : ∀ c, Zl c = WithLp.toLp 2 (Z *ᵥ WithLp.ofLp c) := fun c => rfl
  have hZinj : Function.Injective Zl := by
    intro c₁ c₂ h
    rw [hZl_apply, hZl_apply] at h
    have h0 : Z *ᵥ (WithLp.ofLp c₁ - WithLp.ofLp c₂) = 0 := by
      rw [Matrix.mulVec_sub, ← WithLp.toLp_injective 2 |>.eq_iff.mp h |> fun e => e, sub_self]
    have h1 := congrArg (fun w => Zᴴ *ᵥ w) h0
    simp only [Matrix.mulVec_mulVec, hZZ, Matrix.mulVec_zero, Matrix.smul_mulVec] at h1
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    have := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero,
      hs₀.ne', (hlam0 i).ne', false_or, Pi.sub_apply, sub_eq_zero, Matrix.mulVec_diagonal] at this
    exact this
  set K := LinearMap.range Zl with hK
  set W := K ⊓ (ℂ ∙ WithLp.toLp 2 v)ᗮ with hW
  have hdim : q ≤ Module.finrank ℂ W + 1 := by
    set L : Submodule ℂ (EuclideanSpace ℂ ι) := (ℂ ∙ WithLp.toLp 2 v) with hL
    have h1 : Module.finrank ℂ ↥(K ⊔ Lᗮ) + Module.finrank ℂ ↥(K ⊓ Lᗮ) =
        Module.finrank ℂ K + Module.finrank ℂ Lᗮ := Submodule.finrank_sup_add_finrank_inf_eq K Lᗮ
    have h2 : Module.finrank ℂ L + Module.finrank ℂ Lᗮ = Module.finrank ℂ (EuclideanSpace ℂ ι) :=
      Submodule.finrank_add_finrank_orthogonal L
    have h3 : Module.finrank ℂ L ≤ 1 := by
      simpa using finrank_span_le_card (R := ℂ) ({WithLp.toLp 2 v} : Set (EuclideanSpace ℂ ι))
    have h4 : Module.finrank ℂ ↥(K ⊔ Lᗮ) ≤ Module.finrank ℂ (EuclideanSpace ℂ ι) := Submodule.finrank_le _
    have h5 : Module.finrank ℂ K = q := by
      rw [hK, LinearMap.finrank_range_of_inj hZinj, finrank_euclideanSpace_fin]
    have h6 : Module.finrank ℂ W = Module.finrank ℂ ↥(K ⊓ Lᗮ) := rfl
    omega
  set ob := stdOrthonormalBasis ℂ W
  refine ⟨Module.finrank ℂ W, hdim, fun j => (ob j : EuclideanSpace ℂ ι),
    ob.orthonormal.comp_linearIsometry W.subtypeₗᵢ, fun j =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (Submodule.mem_inf.1 (ob j).2).2,
    fun x => ?_⟩
  set y : EuclideanSpace ℂ ι := ∑ j, x j • (ob j : EuclideanSpace ℂ ι) with hy
  have hyW : y ∈ W := W.sum_mem fun j _ => W.smul_mem _ (ob j).2
  obtain ⟨c', hc'⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 hyW).1
  set c := WithLp.ofLp c'
  have hyZ : WithLp.ofLp y = Z *ᵥ c := by rw [← hc', hZl_apply]
  have hnorm : ∑ j, ‖x j‖ ^ 2 = nsq (WithLp.ofLp y) := by
    rw [← nsq_toLp]
    have h0 := (ob.orthonormal.comp_linearIsometry W.subtypeₗᵢ).inner_sum x x Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at h0
    have h : ((‖y‖ : ℝ) : ℂ) ^ 2 = ∑ i, (starRingEnd ℂ) (x i) * x i := h0
    have h' : ((‖y‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.conj_mul]
      rfl
    exact_mod_cast h'.symm
  rw [hnorm, hyZ, hnZ, hnG]
  have hs : 0 < s₀⁻¹ := inv_pos.2 hs₀
  calc t / s₀ * (s₀⁻¹ * ∑ i, lam i * ‖c i‖ ^ 2) = s₀⁻¹ ^ 2 * ∑ i, t * (lam i * ‖c i‖ ^ 2) := by
        rw [← Finset.mul_sum]; field_simp
    _ ≤ s₀⁻¹ ^ 2 * ∑ i, lam i ^ 2 * ‖c i‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        rw [← mul_assoc, sq (lam i)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlam i) (hlam0 i).le) (sq_nonneg _)

end QD.M5Directions
