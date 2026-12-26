module

public import QD.Proofs.M14Hopping.Column
public import QD.Defs.M1.Matrices
public import QD.Defs.M9.Scalar
public import QD.Defs.M14.Exterior
public import QD.Lib.GaussMatrix
public import QD.Lib.ImaginaryTools
public import QD.Lib.BlockEvent

/-!
# Lemma 19.7: the block norms, the time change, the exterior resolvent

Source: ("The Gaussian block bound of Proposition 15.1, scaled by `√s_J`, gives the asserted norm
bounds"), §19.2 (`z_*`, `G^e`) and (the form of the second estimate of (19.4)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal
open QD.Lib.BlockEvent
open QD.Lib.ComplexQuadForm

namespace QD.M14Hopping

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

lemma matOpNorm_le_of_sq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : n → ℂ, ∑ p, ‖(A *ᵥ u) p‖ ^ 2 ≤ c ^ 2 * ∑ p, ‖u p‖ ^ 2) : matOpNorm A ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h v.ofLp

/-- Scaling the standard deviations down does not increase the probability that some block is large. -/
lemma gaussMatLaw_blocks_le {σ : Type*} [Fintype σ] [DecidableEq σ] (sd : σ × Fin M → σ × Fin M → ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (β : ℝ) :
    gaussMatLaw (fun p q => r * sd p q) {A | ¬ ∀ x y : σ, matOpNorm (block A x y) ≤ β} ≤
      gaussMatLaw sd {A | ¬ ∀ x y : σ, matOpNorm (block A x y) ≤ β} := by
  have hg : ∀ s : σ × Fin M → σ × Fin M → ℝ, Measurable (gaussMatOfNoise s) := fun s =>
    (QD.Lib.GaussMatrix.continuous_gauss s).measurable
  rw [gaussMatLaw, gaussMatLaw, Measure.map_apply (hg _) (measurableSet_blocks β),
    Measure.map_apply (hg _) (measurableSet_blocks β)]
  refine measure_mono fun g hg' hall => hg' fun x y => ?_
  have e : block (gaussMatOfNoise (fun p q => r * sd p q) g) x y = (r : ℂ) • block (gaussMatOfNoise sd g) x y := by
    ext i j
    simp only [block, gaussMatOfNoise, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h1 : matOpNorm ((r : ℂ) • block (gaussMatOfNoise sd g) x y) =
      r * matOpNorm (block (gaussMatOfNoise sd g) x y) := by
    rw [matOpNorm, matOpNorm, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
  rw [e, h1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans (hall x y)

/-- The exterior form of a Hermitian matrix is positive semidefinite. -/
lemma posSemidef_extForm {T : Type*} {z : ℂ} (hz : 0 < z.im) (𝓑 : Finset ι) (e : T → (𝓑ᶜ : Finset ι))
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (extForm z 𝓑 e H).PosSemidef := by
  have h1 : (compress H 𝓑ᶜ).IsHermitian := hH.submatrix _
  change ((matImPart (deletedResolvent H z 𝓑)).submatrix e e).PosSemidef
  refine Matrix.PosSemidef.submatrix ?_ e
  rw [deletedResolvent, matResolvent, (QD.Lib.ImaginaryTools.matImPart_resolvent h1 hz).1]
  refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.2 hz.le)
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The extension by zero `G^e` of a matrix on the coordinates outside `𝓑`, compressed to sites outside the deleted
ones, is a submatrix. -/
lemma matCompress_extension {Λ : Finset Site} (𝓑 : Finset (Λ × Fin M)) (D : Matrix (𝓑ᶜ : Finset (Λ × Fin M)) (𝓑ᶜ : Finset (Λ × Fin M)) ℂ)
    (G : Mat M) (hG : G = fun a b => ∑ a' : (𝓑ᶜ : Finset (Λ × Fin M)), ∑ b' : (𝓑ᶜ : Finset (Λ × Fin M)),
      if a'.1.1.1 = a.1 ∧ a'.1.2 = a.2 ∧ b'.1.1.1 = b.1 ∧ b'.1.2 = b.2 then D a' b' else 0)
    {U : Finset Site} (e : U × Fin M → (𝓑ᶜ : Finset (Λ × Fin M))) (he : ∀ q, (e q).1.1.1 = q.1.1 ∧ (e q).1.2 = q.2) :
    matCompress G U U = D.submatrix e e := by
  have key : ∀ (c : (𝓑ᶜ : Finset (Λ × Fin M))) (q : U × Fin M), c.1.1.1 = q.1.1 → c.1.2 = q.2 → c = e q :=
    fun c q h1 h2 => Subtype.ext (Prod.ext (Subtype.ext (h1.trans (he q).1.symm)) (h2.trans (he q).2.symm))
  ext p q
  rw [matCompress, hG, Matrix.submatrix_apply]
  dsimp only
  rw [Finset.sum_eq_single (e p), Finset.sum_eq_single (e q)]
  · rw [ite_eq_left ⟨(he p).1, (he p).2, (he q).1, (he q).2⟩]
  · intro c _ hc
    exact ite_eq_right fun h => hc (key c q h.2.2.1 h.2.2.2)
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro c _ hc
    exact Finset.sum_eq_zero fun d _ => ite_eq_right fun h => hc (key c p h.1 h.2.1)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The quadratic-form lower bound on the unit sphere gives the positive semidefiniteness of `W^* C W - c`. -/
lemma posSemidef_of_unit {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m] {C : Matrix n n ℂ}
    (hC : C.PosSemidef) (W : Matrix n m ℂ) (c : ℝ)
    (h : ∀ u : m → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 → c ≤ qf C (W *ᵥ u)) :
    (Wᴴ * C * W - (c : ℂ) • 1).PosSemidef := by
  have hH : (Wᴴ * C * W - (c : ℂ) • 1).IsHermitian := by
    refine (hC.conjTranspose_mul_mul_same W).isHermitian.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  refine Complex.nonneg_iff.2 ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
  have e : (star x ⬝ᵥ ((Wᴴ * C * W - (c : ℂ) • 1) *ᵥ x)).re = qf C (W *ᵥ x) - c * ∑ p, ‖x p‖ ^ 2 := by
    have e1 : star x ⬝ᵥ ((Wᴴ * C * W) *ᵥ x) = star (W *ᵥ x) ⬝ᵥ (C *ᵥ (W *ᵥ x)) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      QD.Lib.MatrixBasics.star_dotProduct_self, e1, Complex.sub_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  rw [e]
  refine sub_nonneg.2 ?_
  set N : ℝ := √(∑ p, ‖x p‖ ^ 2) with hN
  have hN2 : N ^ 2 = ∑ p, ‖x p‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ p, ‖x p‖ ^ 2)) with h0 | h0
  · rw [← hN2, hN, ← h0]
    simpa using qf_nonneg hC (W *ᵥ x)
  · rw [← hN] at h0
    set u : m → ℂ := ((N⁻¹ : ℝ) : ℂ) • x with hu
    have hu1 : ∑ p, ‖u p‖ ^ 2 = 1 := by
      simp only [hu, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.2 h0.le), mul_pow]
      rw [← Finset.mul_sum, ← hN2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0.ne')]
    have h1 := h u hu1
    rw [hu, Matrix.mulVec_smul, qf_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_pow] at h1
    rw [← hN2]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg N)
    rwa [mul_comm ((N ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h0.ne'), mul_one] at h2

end QD.M14Hopping
