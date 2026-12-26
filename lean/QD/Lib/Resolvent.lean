module

public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Order

/-!
# Library: the shifted resolvent (§§5-6)

Lemmas on `QD.shiftedResolvent` used in the proof of Proposition 5.1 and later: invertibility of `H' - z - τ diag(S g)` when
`Im z + τ S Im g > 0`, the Hilbert–Schmidt bound for `𝒳(G, G')`, the resolvent identity in trace form, the weighted contraction,
the derivative of the trace of the inverse in the trial trace, and the implicit function theorem for the trace equation.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Topology
open Filter

namespace QD.Lib.Resolvent

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The matrix to be inverted, with the parameter `p = (z, τ)` complex. -/
def arg (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (p : ℂ × ℂ) (g : σ → ℂ) :
    Matrix (σ × Fin M) (σ × Fin M) ℂ :=
  H' - p.1 • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) - p.2 • orbDiag (cplx S *ᵥ g)

/-- The trace of the inverse, as a function of the trial trace. -/
noncomputable def traceMap (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (p : ℂ × ℂ) (g : σ → ℂ) : σ → ℂ :=
  fun x => siteTrace (arg H' S p g)⁻¹ x

section Analytic

open scoped Matrix.Norms.L2Operator

variable (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ)

/-- The trial trace to diagonal map, as a linear map. -/
noncomputable def diagLin : (σ → ℂ) →ₗ[ℂ] Matrix (σ × Fin M) (σ × Fin M) ℂ where
  toFun g := orbDiag (cplx S *ᵥ g)
  map_add' a b := by
    simp only [orbDiag, Matrix.mulVec_add, Matrix.diagonal_add]
    rfl
  map_smul' c a := by
    simp only [orbDiag, Matrix.mulVec_smul, RingHom.id_apply, ← Matrix.diagonal_smul]
    rfl

/-- The matrix `arg` depends smoothly on the trial trace and the parameters. -/
lemma contDiff_arg : ContDiff ℂ 1 fun q : (σ → ℂ) × (ℂ × ℂ) => arg H' S q.2 q.1 := by
  have h : ContDiff ℂ 1 fun q : (σ → ℂ) × (ℂ × ℂ) => (diagLin (M := M) S).toContinuousLinearMap q.1 :=
    (diagLin (M := M) S).toContinuousLinearMap.contDiff.comp contDiff_fst
  exact (contDiff_const.sub ((contDiff_fst.comp contDiff_snd).smul contDiff_const)).sub
    ((contDiff_snd.comp contDiff_snd).smul h)

/-- The trace of the inverse is smooth where the matrix is invertible. -/
lemma contDiffAt_traceMap (q : (σ → ℂ) × (ℂ × ℂ)) (h : IsUnit (arg H' S q.2 q.1)) :
    ContDiffAt ℂ 1 (fun q : (σ → ℂ) × (ℂ × ℂ) => traceMap H' S q.2 q.1) q := by
  have hinv : ContDiffAt ℂ 1 (fun q : (σ → ℂ) × (ℂ × ℂ) => (arg H' S q.2 q.1)⁻¹) q := by
    have h1 : ContDiffAt ℂ 1 Ring.inverse (arg H' S q.2 q.1) := by
      obtain ⟨u, hu⟩ := h
      rw [← hu]
      exact contDiffAt_ringInverse ℂ u
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact h1.comp q (contDiff_arg H' S).contDiffAt
  refine contDiffAt_pi.2 fun x => ?_
  refine contDiffAt_const.mul (ContDiffAt.sum fun a _ => ?_)
  exact ((Matrix.entryLinearMap ℂ ℂ ((x, a) : σ × Fin M) (x, a)).toContinuousLinearMap.contDiff.contDiffAt).comp q hinv

/-- The derivative of the trace of the inverse along a line is `τ X S v`. -/
lemma hasDerivAt_traceMap (p : ℂ × ℂ) (g v : σ → ℂ) (h : IsUnit (arg H' S p g)) :
    HasDerivAt (fun r : ℂ => traceMap H' S p (g + r • v))
      ((p.2 • (twoRes (arg H' S p g)⁻¹ (arg H' S p g)⁻¹ * cplx S)) *ᵥ v) 0 := by
  set G := (arg H' S p g)⁻¹ with hG
  set D : Matrix (σ × Fin M) (σ × Fin M) ℂ := orbDiag (cplx S *ᵥ v) with hD
  have harg : ∀ r : ℂ, arg H' S p (g + r • v) = arg H' S p g - r • (p.2 • D) := by
    intro r
    have : (orbDiag (cplx S *ᵥ (g + r • v)) : Matrix (σ × Fin M) (σ × Fin M) ℂ) =
        orbDiag (cplx S *ᵥ g) + r • D := by
      change diagLin S (g + r • v) = diagLin S g + r • diagLin S v
      rw [map_add, map_smul]
    simp only [arg, this]
    module
  have hA : HasDerivAt (fun r : ℂ => arg H' S p (g + r • v)) (-(p.2 • D)) 0 := by
    simp only [harg]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (p.2 • D)).const_sub (arg H' S p g)
  have hinv : HasDerivAt (fun r : ℂ => (arg H' S p (g + r • v))⁻¹) (G * (p.2 • D) * G) 0 := by
    obtain ⟨u, hu⟩ := h
    have h0 : arg H' S p (g + (0 : ℂ) • v) = ↑u := by rw [zero_smul, add_zero, hu]
    have hf := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    rw [← h0] at hf
    have := hf.comp_hasDerivAt (0 : ℂ) hA
    have hGu : (↑u⁻¹ : Matrix (σ × Fin M) (σ × Fin M) ℂ) = G := by
      rw [hG, ← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    refine this.congr_deriv ?_
    simp [hGu]
  refine hasDerivAt_pi.2 fun x => ?_
  have hent : ∀ a : Fin M, HasDerivAt (fun r : ℂ => (arg H' S p (g + r • v))⁻¹ (x, a) (x, a))
      ((G * (p.2 • D) * G) (x, a) (x, a)) 0 := fun a =>
    ((Matrix.entryLinearMap ℂ ℂ ((x, a) : σ × Fin M) (x, a)).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hinv
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hent a).const_mul ((M : ℂ)⁻¹)
  refine hsum.congr_deriv ?_
  have hentry : ∀ a, (G * (p.2 • D) * G) (x, a) (x, a) =
      ∑ y, p.2 * (∑ b, G (x, a) (y, b) * G (y, b) (x, a)) * (cplx S *ᵥ v) y := by
    intro a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hD, orbDiag, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [hentry, Matrix.mulVec, dotProduct, twoRes]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The implicit function theorem for the trace equation at a solution with invertible Jacobian. -/
lemma exists_branch (p₀ : ℂ × ℂ) (g₀ : σ → ℂ) (hA : IsUnit (arg H' S p₀ g₀)) (hsol : g₀ = traceMap H' S p₀ g₀)
    (hJ : IsUnit (1 - p₀.2 • (twoRes (arg H' S p₀ g₀)⁻¹ (arg H' S p₀ g₀)⁻¹ * cplx S))) :
    ∃ ψ : ℂ × ℂ → (σ → ℂ), ψ p₀ = g₀ ∧ ContinuousAt ψ p₀ ∧
      ∀ᶠ p in 𝓝 p₀, IsUnit (arg H' S p (ψ p)) ∧ ψ p = traceMap H' S p (ψ p) := by
  set Ψ : (σ → ℂ) × (ℂ × ℂ) → (σ → ℂ) × (ℂ × ℂ) := fun q => (q.1 - traceMap H' S q.2 q.1, q.2) with hΨ
  set q₀ : (σ → ℂ) × (ℂ × ℂ) := (g₀, p₀) with hq₀
  have hΨ0 : Ψ q₀ = (0, p₀) := by
    simp only [hΨ, hq₀, Prod.mk.injEq, and_true]
    exact sub_eq_zero.2 hsol
  have hcd : ContDiffAt ℂ 1 Ψ q₀ :=
    (contDiffAt_fst.sub (contDiffAt_traceMap H' S q₀ hA)).prodMk contDiffAt_snd
  have hd := (hcd.differentiableAt one_ne_zero).hasFDerivAt
  set L := fderiv ℂ Ψ q₀ with hL
  have hsnd : ∀ w, (L w).2 = w.2 := by
    intro w
    have h1 : HasFDerivAt (fun q => (Ψ q).2) ((ContinuousLinearMap.snd ℂ (σ → ℂ) (ℂ × ℂ)).comp L) q₀ := hd.snd
    have h2 : HasFDerivAt (fun q => (Ψ q).2) (ContinuousLinearMap.snd ℂ (σ → ℂ) (ℂ × ℂ)) q₀ := hasFDerivAt_snd
    exact congrArg (fun T : (σ → ℂ) × (ℂ × ℂ) →L[ℂ] ℂ × ℂ => T w) (h1.unique h2)
  have hfst : ∀ v : σ → ℂ, (L (v, 0)).1 =
      (1 - p₀.2 • (twoRes (arg H' S p₀ g₀)⁻¹ (arg H' S p₀ g₀)⁻¹ * cplx S)) *ᵥ v := by
    intro v
    have hline : HasDerivAt (fun r : ℂ => q₀ + r • ((v, 0) : (σ → ℂ) × (ℂ × ℂ))) (v, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ((v, 0) : (σ → ℂ) × (ℂ × ℂ))).const_add q₀
    have hd' : HasFDerivAt Ψ L (q₀ + (0 : ℂ) • ((v, 0) : (σ → ℂ) × (ℂ × ℂ))) := by
      rw [zero_smul, add_zero]
      exact hd
    have h1 := (ContinuousLinearMap.fst ℂ (σ → ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hd'.comp_hasDerivAt (0 : ℂ) hline)
    have h2 : HasDerivAt (fun r : ℂ => g₀ + r • v - traceMap H' S p₀ (g₀ + r • v))
        (v - (p₀.2 • (twoRes (arg H' S p₀ g₀)⁻¹ (arg H' S p₀ g₀)⁻¹ * cplx S)) *ᵥ v) 0 := by
      refine HasDerivAt.sub ?_ (hasDerivAt_traceMap H' S p₀ g₀ v hA)
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add g₀
    have h3 : (fun r : ℂ => g₀ + r • v - traceMap H' S p₀ (g₀ + r • v)) =
        (ContinuousLinearMap.fst ℂ (σ → ℂ) (ℂ × ℂ)) ∘ (Ψ ∘ fun r : ℂ => q₀ + r • ((v, 0) : (σ → ℂ) × (ℂ × ℂ))) := by
      funext r
      simp [hΨ, hq₀]
    rw [h3] at h2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact h1.unique h2
  have hinj : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw' : L w = 0 := hw
    have h2 : w.2 = 0 := by rw [← hsnd w, hw']; rfl
    have h1 : w.1 = 0 := by
      have hw1 : w = (w.1, 0) := Prod.ext rfl h2
      have := hfst w.1
      rw [← hw1, hw'] at this
      refine Matrix.mulVec_injective_iff_isUnit.2 hJ ?_
      rw [Matrix.mulVec_zero]
      exact this.symm
    exact Prod.ext h1 h2
  set e := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv with he
  have hstrict : HasStrictFDerivAt Ψ (e : (σ → ℂ) × (ℂ × ℂ) →L[ℂ] (σ → ℂ) × (ℂ × ℂ)) q₀ :=
    hcd.hasStrictFDerivAt' hd one_ne_zero
  set inv := hstrict.localInverse Ψ e q₀ with hinv
  have h0 : inv (0, p₀) = q₀ := by rw [← hΨ0]; exact hstrict.localInverse_apply_image
  have hcont : ContinuousAt inv (0, p₀) := by rw [← hΨ0]; exact hstrict.localInverse_continuousAt
  have hright : ∀ᶠ y in 𝓝 ((0, p₀) : (σ → ℂ) × (ℂ × ℂ)), Ψ (inv y) = y := by
    rw [← hΨ0]; exact hstrict.eventually_right_inverse
  have hpair : ContinuousAt (fun p : ℂ × ℂ => ((0, p) : (σ → ℂ) × (ℂ × ℂ))) p₀ := by fun_prop
  have hq : ContinuousAt (fun p : ℂ × ℂ => inv (0, p)) p₀ := ContinuousAt.comp (g := inv) hcont hpair
  refine ⟨fun p => (inv (0, p)).1, by simp only [h0, hq₀], hq.fst, ?_⟩
  have hunit : ∀ᶠ q in 𝓝 q₀, IsUnit (arg H' S q.2 q.1) := by
    have hopen : IsOpen {x : Matrix (σ × Fin M) (σ × Fin M) ℂ | IsUnit x} := Units.isOpen
    exact (contDiff_arg H' S).continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by exact hA))
  have hunit' : ∀ᶠ p in 𝓝 p₀, IsUnit (arg H' S (inv (0, p)).2 (inv (0, p)).1) := by
    have : Tendsto (fun p : ℂ × ℂ => inv (0, p)) (𝓝 p₀) (𝓝 q₀) := h0 ▸ hq.tendsto
    exact this.eventually hunit
  filter_upwards [hunit', hpair.tendsto.eventually hright] with p hp hr
  have h2 : (inv (0, p)).2 = p := congrArg Prod.snd hr
  have h1 : (inv (0, p)).1 - traceMap H' S (inv (0, p)).2 (inv (0, p)).1 = 0 := congrArg Prod.fst hr
  rw [h2] at h1 hp
  exact ⟨hp, sub_eq_zero.1 h1⟩

end Analytic

/-- The matrix `arg` depends continuously on the trial trace and the parameters. -/
lemma continuous_arg (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) :
    Continuous fun q : (σ → ℂ) × (ℂ × ℂ) => arg H' S q.2 q.1 := by
  have h : Continuous fun q : (σ → ℂ) × (ℂ × ℂ) => (orbDiag (cplx S *ᵥ q.1) : Matrix (σ × Fin M) (σ × Fin M) ℂ) := by
    unfold orbDiag
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact (continuous_const.sub ((continuous_fst.comp continuous_snd).smul continuous_const)).sub
    ((continuous_snd.comp continuous_snd).smul h)

section Bounds

variable {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {S : Matrix σ σ ℝ}

/-- The matrix is invertible when `Im z + τ S Im g > 0`. -/
lemma isUnit_arg (hH : H'.IsHermitian) (s : ℝ) (z : ℂ) (g : σ → ℂ)
    (hw : ∀ x, 0 < z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) : IsUnit (shiftedArg H' S s z g) := by
  refine Matrix.mulVec_injective_iff_isUnit.1 ?_
  have key : ∀ v, shiftedArg H' S s z g *ᵥ v = 0 → v = 0 := by
    intro v hv
    set d : σ → ℂ := fun x => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x with hd
    have hA : shiftedArg H' S s z g = H' - Matrix.diagonal fun p => d p.1 := by
      have : (Matrix.diagonal fun p : σ × Fin M => d p.1) =
          z • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) + ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ g) := by
        ext p q
        rcases eq_or_ne p q with rfl | h
        · simp [hd, orbDiag]
        · simp [orbDiag, h]
      rw [this, shiftedArg, sub_sub]
    have hdim : ∀ x, (d x).im = z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
      intro x
      have : ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
        simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
      simp only [hd, Complex.add_im, Complex.im_ofReal_mul, this]
    have h0 : (star v ⬝ᵥ (shiftedArg H' S s z g *ᵥ v)).im = 0 := by rw [hv, dotProduct_zero, Complex.zero_im]
    have hH0 : (star v ⬝ᵥ (H' *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
    have hD : (star v ⬝ᵥ ((Matrix.diagonal fun p : σ × Fin M => d p.1) *ᵥ v)).im =
        ∑ p, (d p.1).im * Complex.normSq (v p) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Complex.im_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
      ring
    rw [hA, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, hH0, hD, zero_sub, neg_eq_zero] at h0
    have hnn : ∀ p ∈ Finset.univ, 0 ≤ (d p.1).im * Complex.normSq (v p) := fun p _ =>
      mul_nonneg (hdim p.1 ▸ (hw p.1).le) (Complex.normSq_nonneg _)
    funext p
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 p (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (hdim p.1 ▸ h) (hw p.1).ne'
    · exact Complex.normSq_eq_zero.1 h
  intro a b hab
  exact sub_eq_zero.1 (key (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self]))

omit [Fintype σ] [DecidableEq σ] in
/-- The entries of `𝒳(G, G^*)` are normalized squared Hilbert–Schmidt norms of blocks. -/
lemma twoRes_conjTranspose (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    twoRes G Gᴴ x y = (((M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ a b, G (x, a) (y, b) * Gᴴ (y, b) (x, a) = ((‖G (x, a) (y, b)‖ ^ 2 : ℝ) : ℂ) := by
    intro a b
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  simp only [twoRes, h]
  push_cast
  rfl

/-- The normalized squared Hilbert–Schmidt norm of the block `(x, y)`. -/
noncomputable def blockSq (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2

/-- `blockSq` is nonnegative. -/
lemma blockSq_nonneg {σ : Type*} (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : 0 ≤ blockSq G x y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype σ] [DecidableEq σ] in
/-- The Hilbert–Schmidt inequality for `𝒳(G, G')`. -/
lemma norm_twoRes_le (G G' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖twoRes G G' x y‖ ≤ √(blockSq G x y) * √(blockSq G' y x) := by
  have hM : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h1 : ‖∑ a, ∑ b, G (x, a) (y, b) * G' (y, b) (x, a)‖ ≤
      √(∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2) * √(∑ b, ∑ a, ‖G' (y, b) (x, a)‖ ^ 2) := by
    rw [Finset.sum_comm (f := fun b a => ‖G' (y, b) (x, a)‖ ^ 2), ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h2 : ‖twoRes G G' x y‖ = (M : ℝ)⁻¹ * ‖∑ a, ∑ b, G (x, a) (y, b) * G' (y, b) (x, a)‖ := by
    rw [twoRes, norm_mul, norm_inv, Complex.norm_natCast]
  have h3 : √(blockSq G x y) * √(blockSq G' y x) =
      (M : ℝ)⁻¹ * (√(∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2) * √(∑ b, ∑ a, ‖G' (y, b) (x, a)‖ ^ 2)) := by
    rw [blockSq, blockSq, Real.sqrt_mul hM, Real.sqrt_mul hM, mul_mul_mul_comm, Real.mul_self_sqrt hM]
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left h1 hM

omit [DecidableEq σ] in
/-- The weighted contraction: `u = τ Y S u` forces `u = 0` when `τ ∑_y |Y_xy| (S f)_y < f_x`. -/
lemma eq_zero_of_contraction {τ : ℝ} (hτ : 0 ≤ τ) (hS : ∀ x y, 0 ≤ S x y) (Y : Matrix σ σ ℂ) (f : σ → ℝ)
    (hf : ∀ x, 0 < f x) (hlt : ∀ x, τ * ∑ y, ‖Y x y‖ * (S *ᵥ f) y < f x) (u : σ → ℂ)
    (hu : u = (τ : ℂ) • ((Y * cplx S) *ᵥ u)) : u = 0 := by
  rcases isEmpty_or_nonempty σ with h | h
  · exact Subsingleton.elim _ _
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun x => ‖u x‖ / f x) Finset.univ_nonempty
  set c := ‖u x‖ / f x with hc
  have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) (hf x).le
  have hle : ∀ y, ‖u y‖ ≤ c * f y := fun y => (div_le_iff₀ (hf y)).1 (hx y (Finset.mem_univ _))
  have hSu : ∀ y, ‖(cplx S *ᵥ u) y‖ ≤ c * (S *ᵥ f) y := by
    intro y
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [norm_mul, mul_left_comm]
    simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hS y w)]
    exact mul_le_mul_of_nonneg_left (hle w) (hS y w)
  have h1 : ‖u x‖ ≤ c * (τ * ∑ y, ‖Y x y‖ * (S *ᵥ f) y) := by
    conv_lhs => rw [hu]
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ, ← Matrix.mulVec_mulVec, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hτ
    rw [Finset.mul_sum]
    change ‖∑ y, Y x y * (cplx S *ᵥ u) y‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hSu y) (norm_nonneg _)
  have hux : ‖u x‖ = c * f x := by rw [hc, div_mul_cancel₀ _ (hf x).ne']
  have hc' : c = 0 := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (hlt x) (lt_of_le_of_ne hc0 (Ne.symm hne))
    exact absurd (hux ▸ h1) (not_le.2 this)
  funext y
  have := hle y
  rw [hc', zero_mul] at this
  exact norm_le_zero_iff.1 this

end Bounds

section Identity

variable {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {S : Matrix σ σ ℝ}

/-- The resolvent identity in trace form: `g - g' = τ Y S (g - g')`. -/
lemma sub_eq_twoRes (s : ℝ) (z : ℂ) {g g' : σ → ℂ} (h : SolvesShifted H' S s z g) (h' : SolvesShifted H' S s z g') :
    g - g' = ((1 - s : ℝ) : ℂ) •
      ((twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g') * cplx S) *ᵥ (g - g')) := by
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  set G := shiftedResolvent H' S s z g with hG
  set G' := shiftedResolvent H' S s z g' with hG'
  have hdiff : G - G' = G * (τ • orbDiag (cplx S *ᵥ (g - g'))) * G' := by
    have h1 : G * shiftedArg H' S s z g = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h.1)
    have h2 : shiftedArg H' S s z g' * G' = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h'.1)
    have h3 : τ • (orbDiag (cplx S *ᵥ (g - g')) : Matrix (σ × Fin M) (σ × Fin M) ℂ) =
        shiftedArg H' S s z g' - shiftedArg H' S s z g := by
      have : (orbDiag (cplx S *ᵥ (g - g')) : Matrix (σ × Fin M) (σ × Fin M) ℂ) =
          orbDiag (cplx S *ᵥ g) - orbDiag (cplx S *ᵥ g') := by
        change diagLin S (g - g') = diagLin S g - diagLin S g'
        rw [map_sub]
      rw [this, shiftedArg, shiftedArg, ← hτ]
      module
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, h1, Matrix.mul_one, Matrix.one_mul]
  funext x
  have hentry : ∀ a, G (x, a) (x, a) - G' (x, a) (x, a) =
      ∑ y, τ * (∑ b, G (x, a) (y, b) * G' (y, b) (x, a)) * (cplx S *ᵥ (g - g')) y := by
    intro a
    rw [← Matrix.sub_apply, hdiff, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [orbDiag, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  rw [Pi.sub_apply, h.2 x, h'.2 x, ← hG, ← hG', siteTrace, siteTrace, ← mul_sub, ← Finset.sum_sub_distrib,
    Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
  simp only [hentry, Matrix.mulVec, dotProduct, twoRes]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Identity

end QD.Lib.Resolvent
