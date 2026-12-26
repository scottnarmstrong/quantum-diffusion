module

public import QD.Lib.ResolventDrift
public import QD.Defs.M2.Displacement
public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Library: unit vectors on one fibre, fibre norms of images, column weights, integrability of `h²`

The norms of a vector supported on one fibre (proof of Lemma 8.17, §8.5), the bound for one fibre of an image from the
columns of the adjoint, `Z^{(0)} = Z`, the sign of the column weights, and the integrability of the damping rate.
-/

public section

open scoped Matrix

namespace QD.Lib

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] in
lemma nsq_embed (x y : σ) (ψ : Fin M → ℂ) : nsq x (embed y ψ) = if x = y then M3.euclidNormSq ψ else 0 := by
  by_cases h : x = y <;> simp [nsq, embed, h, M3.euclidNormSq]

lemma sum_norm_sq_embed (y : σ) (ψ : Fin M → ℂ) : ∑ j, ‖embed y ψ j‖ ^ 2 = M3.euclidNormSq ψ := by
  rw [← sum_nsq]
  simp [nsq_embed]

/-- Every nonzero vector is a positive multiple of a unit vector. -/
lemma exists_unit (w : Fin M → ℂ) (hw : M3.euclidNormSq w ≠ 0) :
    ∃ φ : Fin M → ℂ, M3.IsUnitVec φ ∧ w = ((√(M3.euclidNormSq w) : ℝ) : ℂ) • φ := by
  have h0 : 0 ≤ M3.euclidNormSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < √(M3.euclidNormSq w) := Real.sqrt_pos.2 (lt_of_le_of_ne h0 (Ne.symm hw))
  refine ⟨((√(M3.euclidNormSq w) : ℝ) : ℂ)⁻¹ • w, ?_, ?_⟩
  · have h1 : M3.euclidNormSq (((√(M3.euclidNormSq w) : ℝ) : ℂ)⁻¹ • w) =
        (√(M3.euclidNormSq w) ^ 2)⁻¹ * M3.euclidNormSq w := by
      unfold M3.euclidNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow]
    rw [M3.IsUnitVec, h1, Real.sq_sqrt h0, inv_mul_cancel₀ hw]
  · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne'), one_smul]

/-- The fibre of the image of a vector supported on one fibre, from a bound for unit vectors. -/
lemma nsq_mulVec_embed (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (y : σ) (F : ((σ × Fin M) → ℂ) → ℝ)
    (hF : ∀ (c : ℝ) v, F ((c : ℂ) • v) = c ^ 2 * F v) (B : ℝ)
    (h : ∀ φ : Fin M → ℂ, M3.IsUnitVec φ → F (G *ᵥ embed y φ) ≤ B) (w : Fin M → ℂ) :
    F (G *ᵥ embed y w) ≤ M3.euclidNormSq w * B := by
  by_cases hw : M3.euclidNormSq w = 0
  · have h0 : w = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hw a (Finset.mem_univ _)
      exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero this)
    have h1 : G *ᵥ embed y w = 0 := by
      have : embed y w = 0 := by
        funext j
        simp [embed, h0]
      rw [this, Matrix.mulVec_zero]
    have h2 := hF 0 (0 : σ × Fin M → ℂ)
    rw [smul_zero] at h2
    rw [h1, hw, h2]
    simp
  obtain ⟨φ, hφ, hwφ⟩ := exists_unit w hw
  have h0 : 0 ≤ M3.euclidNormSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : embed y w = ((√(M3.euclidNormSq w) : ℝ) : ℂ) • embed y φ := by
    funext j
    have h2 : w j.2 = ((√(M3.euclidNormSq w) : ℝ) : ℂ) * φ j.2 := congrFun hwφ j.2
    simp only [embed, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, ← h2]
  rw [h1, Matrix.mulVec_smul, hF, Real.sq_sqrt h0]
  exact mul_le_mul_of_nonneg_left (h φ hφ) h0

/-- `‖Pₓ G t‖² ≤ m ‖t‖²` when every column of `G^*` through the site `x` has squared norm at most `m`. -/
lemma nsq_mulVec_le (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) (m : ℝ)
    (h : ∀ φ : Fin M → ℂ, M3.IsUnitVec φ → ∑ y, nsq y (Gᴴ *ᵥ embed x φ) ≤ m) (t : σ × Fin M → ℂ) :
    nsq x (G *ᵥ t) ≤ m * ∑ j, ‖t j‖ ^ 2 := by
  set w : Fin M → ℂ := fun a => (G *ᵥ t) (x, a) with hw
  have hnw : nsq x (G *ᵥ t) = M3.euclidNormSq w := rfl
  set z : σ × Fin M → ℂ := Gᴴ *ᵥ embed x w with hz
  have hzn : ∑ j, ‖z j‖ ^ 2 ≤ M3.euclidNormSq w * m := by
    refine nsq_mulVec_embed Gᴴ x (fun v => ∑ j, ‖v j‖ ^ 2) (fun c v => ?_) m (fun φ hφ => ?_) w
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    · rw [← sum_nsq]
      exact h φ hφ
  have hpair : star z ⬝ᵥ t = ((M3.euclidNormSq w : ℝ) : ℂ) := by
    have h1 : star z = star (embed x w) ᵥ* G := by
      rw [hz, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [h1, ← Matrix.dotProduct_mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [M3.euclidNormSq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : (star (embed x w)) (x, a) = star (w a) := by simp [embed]
      rw [h2, Complex.ofReal_pow]
      exact Complex.conj_mul' (w a)
    · intro y _ hy
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [embed, hy]
    · simp
  have hcs : M3.euclidNormSq w ^ 2 ≤ (∑ j, ‖z j‖ ^ 2) * ∑ j, ‖t j‖ ^ 2 := by
    have h0 : 0 ≤ M3.euclidNormSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : M3.euclidNormSq w ≤ ∑ j, ‖z j‖ * ‖t j‖ := by
      have h2 := congrArg norm hpair
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at h2
      rw [← h2]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Pi.star_apply, norm_star]
    exact (pow_le_pow_left₀ h0 h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h0 : 0 ≤ M3.euclidNormSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ∑ j, ‖t j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : M3.euclidNormSq w ^ 2 ≤ M3.euclidNormSq w * (m * ∑ j, ‖t j‖ ^ 2) :=
    (hcs.trans (mul_le_mul_of_nonneg_right hzn ht)).trans_eq (by ring)
  rw [hnw]
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1]
    by_cases hx : ∃ φ : Fin M → ℂ, M3.IsUnitVec φ
    · obtain ⟨φ, hφ⟩ := hx
      exact mul_nonneg ((Finset.sum_nonneg fun y _ => nsq_nonneg y _).trans (h φ hφ)) ht
    · have htz : t = 0 := by
        funext j
        refine absurd ⟨Pi.single j.2 1, ?_⟩ hx
        rw [M3.IsUnitVec, M3.euclidNormSq, Finset.sum_eq_single j.2]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      simp [htz]
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact hm) h1

section Lattice

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Column weights are nonnegative. -/
lemma columnWeight_nonneg (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) (x : Λ) :
    0 ≤ M3.columnWeight G x₀ ψ x := by
  rw [M3.columnWeight, M3.euclidNormSq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma displace_zero (γ : ℕ → ℝ) (hγ : γ 0 = 1) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ 0 Z = Z := by
  have h0 : multiIndexAbs 0 = 0 := by simp [multiIndexAbs]
  have h1 : orbDisplace 0 Z = Z := by
    funext p q
    simp [orbDisplace, displacementMonomial]
  rw [orbDisplaceNorm, h0, hγ, h1]
  simp

end Lattice

/-- `t ↦ 3/8 (1 - t + η)^{2e}` is integrable away from the zero of the base. -/
lemma height_integrable (η : ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (hpos : ∀ t ∈ Set.Icc t₁ t₂, 0 < 1 - t + η) :
    IntervalIntegrable (fun t => 3 / 8 * heightLength (1 - t) η ^ 2) MeasureTheory.volume t₁ t₂ := by
  refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.pow ?_ 2))
  rw [Set.uIcc_of_le h12]
  refine ContinuousOn.rpow_const (((continuousOn_const.sub continuousOn_id).add continuousOn_const)) fun t ht => ?_
  exact Or.inl (hpos t ht).ne'

end QD.Lib
